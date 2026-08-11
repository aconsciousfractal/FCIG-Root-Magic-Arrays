#!/usr/bin/env python3
"""Structurally independent exact verifier for P46-E05.

This checker imports neither the producer nor the data-only source package.  It
uses frozenset blocks rather than bitmasks, a first-uncovered-root exact-cover
search rather than the producer's minimum-option search, and reconstructs the
1152 root actions from images of a D4 simple-root basis with the same Gram
matrix rather than from signed matrices and a half-Hadamard generator.

It independently rebuilds the complete 110,592-square labelled universe,
checks every square by zero-relation membership, and compares the full counts,
spectra, profiles, and canonical square-set digest with the primary receipt.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import itertools
import json
import platform
import sys
import time
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from typing import Iterable, Iterator, Sequence


PROJECT = Path(__file__).resolve().parents[1]
PRIMARY = PROJECT / "reports" / "P46_E05_D4_COMPLETE_ENUMERATION.json"
PRODUCER = PROJECT / "scripts" / "p46_e05_d4_complete.py"
VERIFY_RECEIPT = PROJECT / "reports" / "P46_E05_D4_INDEPENDENT_VERIFY.json"
ZERO = (0, 0, 0, 0)
CENTER = 24
NONCENTRAL_POSITIONS = (0, 1, 3, 4)
EXPECTED_COUNTS = [24, 138, 384, 1152, 171216, 165, 777, 110592]

Vector = tuple[int, int, int, int]
Block = frozenset[int]
Action = tuple[int, ...]
Resolution = tuple[Block, tuple[Block, Block, Block, Block]]


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_hash(value: object) -> str:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def square_set_hash(squares: Iterable[bytes]) -> str:
    digest = hashlib.sha256()
    for square in sorted(squares):
        digest.update(square)
    return digest.hexdigest()


def dot(left: Vector, right: Vector) -> int:
    return sum(a * b for a, b in zip(left, right))


def add_roots(indices: Iterable[int], roots: Sequence[Vector]) -> Vector:
    return tuple(
        sum(roots[index][coordinate] for index in indices)
        for coordinate in range(4)
    )  # type: ignore[return-value]


def construct_roots() -> tuple[Vector, ...]:
    roots = []
    for first in range(4):
        for second in range(first + 1, 4):
            for first_sign in (-1, 1):
                for second_sign in (-1, 1):
                    vector = [0, 0, 0, 0]
                    vector[first] = first_sign
                    vector[second] = second_sign
                    roots.append(tuple(vector))
    return tuple(sorted(roots))


ROOTS = construct_roots()
ROOT_INDEX = {root: index for index, root in enumerate(ROOTS)}
UNIVERSE = frozenset(range(24))


def blocks_of_size(size: int) -> tuple[Block, ...]:
    return tuple(
        frozenset(indices)
        for indices in itertools.combinations(range(24), size)
        if add_roots(indices, ROOTS) == ZERO
    )


def block_key(block: Block) -> tuple[int, ...]:
    return tuple(sorted(block))


def resolution_key(resolution: Resolution) -> tuple[tuple[int, ...], tuple[tuple[int, ...], ...]]:
    central, fives = resolution
    return block_key(central), tuple(block_key(block) for block in fives)


def canonical_resolution(central: Block, fives: Iterable[Block]) -> Resolution:
    return central, tuple(sorted(fives, key=block_key))  # type: ignore[return-value]


def same_gram(left: Sequence[Vector], right: Sequence[Vector]) -> bool:
    return all(
        dot(left[i], left[j]) == dot(right[i], right[j])
        for i in range(4)
        for j in range(4)
    )


def aut_d4_from_simple_basis_images() -> tuple[Action, ...]:
    """Reconstruct every root isometry from a simple-basis image."""
    simple = (
        (1, -1, 0, 0),
        (0, 1, -1, 0),
        (0, 0, 1, -1),
        (0, 0, 1, 1),
    )
    source_signatures = tuple(
        tuple(dot(root, basis_root) for basis_root in simple)
        for root in ROOTS
    )
    actions: set[Action] = set()
    for central_image in ROOTS:
        neighbours = tuple(root for root in ROOTS if dot(root, central_image) == -1)
        for leaf1, leaf3, leaf4 in itertools.permutations(neighbours, 3):
            image_basis = (leaf1, central_image, leaf3, leaf4)
            if not same_gram(simple, image_basis):
                continue
            target_by_signature: dict[tuple[int, ...], int] = {}
            for index, root in enumerate(ROOTS):
                signature = tuple(dot(root, basis_root) for basis_root in image_basis)
                if signature in target_by_signature:
                    raise AssertionError("image basis did not separate the D4 roots")
                target_by_signature[signature] = index
            action = tuple(target_by_signature[signature] for signature in source_signatures)
            actions.add(action)
    return tuple(sorted(actions))


def validate_action(action: Sequence[int]) -> bool:
    return (
        len(action) == 24
        and set(action) == set(range(24))
        and all(
            dot(ROOTS[action[i]], ROOTS[action[j]]) == dot(ROOTS[i], ROOTS[j])
            for i in range(24)
            for j in range(24)
        )
    )


def act_block(block: Block, action: Sequence[int]) -> Block:
    return frozenset(action[index] for index in block)


def act_resolution(resolution: Resolution, action: Sequence[int]) -> Resolution:
    central, fives = resolution
    return canonical_resolution(
        act_block(central, action),
        (act_block(block, action) for block in fives),
    )


def enumerate_resolutions(z4: Sequence[Block], z5: Sequence[Block]) -> tuple[Resolution, ...]:
    by_root: list[list[Block]] = [[] for _ in range(24)]
    for block in z5:
        for root_index in block:
            by_root[root_index].append(block)

    resolutions: set[Resolution] = set()

    def cover(remaining: Block, selected: tuple[Block, ...]) -> Iterator[tuple[Block, ...]]:
        if not remaining:
            if len(selected) == 4:
                yield tuple(sorted(selected, key=block_key))
            return
        if len(selected) >= 4:
            return
        root_index = min(remaining)
        for block in by_root[root_index]:
            if block <= remaining:
                yield from cover(remaining - block, selected + (block,))

    for central in z4:
        for fives in cover(UNIVERSE - central, ()):
            resolutions.add((central, fives))  # type: ignore[arg-type]
    return tuple(sorted(resolutions, key=resolution_key))


def resolution_orbits(
    resolutions: Sequence[Resolution], actions: Sequence[Action]
) -> tuple[tuple[Resolution, int], ...]:
    universe = set(resolutions)
    unseen = set(resolutions)
    records = []
    while unseen:
        representative = min(unseen, key=resolution_key)
        orbit = {act_resolution(representative, action) for action in actions}
        if not orbit <= universe:
            raise AssertionError("simple-basis actions failed to preserve resolutions")
        unseen -= orbit
        records.append((representative, len(orbit)))
    return tuple(records)


def primitive_from_relations(block: Block, proper_zero_relations: Sequence[Block]) -> bool:
    return not any(relation < block for relation in proper_zero_relations)


def orthogonal_columns(
    row_resolution: Resolution,
    z4: Sequence[Block],
    z5: Sequence[Block],
) -> tuple[Resolution, ...]:
    row_central, row_fives = row_resolution
    central_candidates = tuple(
        block
        for block in z4
        if not (block & row_central)
        and all(len(block & row_block) == 1 for row_block in row_fives)
    )
    transversal_fives = tuple(
        block
        for block in z5
        if len(block & row_central) == 1
        and all(len(block & row_block) == 1 for row_block in row_fives)
    )
    by_root: list[list[Block]] = [[] for _ in range(24)]
    for block in transversal_fives:
        for root_index in block:
            by_root[root_index].append(block)

    output: set[Resolution] = set()

    def cover(remaining: Block, selected: tuple[Block, ...]) -> Iterator[tuple[Block, ...]]:
        if not remaining:
            if len(selected) == 4:
                yield tuple(sorted(selected, key=block_key))
            return
        if len(selected) >= 4:
            return
        root_index = min(remaining)
        for block in by_root[root_index]:
            if block <= remaining:
                yield from cover(remaining - block, selected + (block,))

    for central in central_candidates:
        for fives in cover(UNIVERSE - central, ()):
            output.add((central, fives))  # type: ignore[arg-type]
    return tuple(sorted(output, key=resolution_key))


def positioned_blocks(resolution: Resolution, ordering: Sequence[Block]) -> tuple[Block, ...]:
    blocks: list[Block | None] = [None] * 5
    blocks[2] = resolution[0]
    for position, block in zip(NONCENTRAL_POSITIONS, ordering):
        blocks[position] = block
    if any(block is None for block in blocks):
        raise AssertionError("incomplete block positioning")
    return tuple(block for block in blocks if block is not None)


def intersection_grid(row_blocks: Sequence[Block], column_blocks: Sequence[Block]) -> bytes:
    cells = []
    for row in range(5):
        for column in range(5):
            intersection = row_blocks[row] & column_blocks[column]
            if row == column == 2:
                if intersection:
                    raise AssertionError("central blocks intersect")
                cells.append(CENTER)
            else:
                if len(intersection) != 1:
                    raise AssertionError("non-singleton block intersection")
                cells.append(next(iter(intersection)))
    return bytes(cells)


ROWS = tuple(tuple(5 * row + column for column in range(5)) for row in range(5))
COLUMNS = tuple(tuple(5 * row + column for row in range(5)) for column in range(5))
DIAGONALS = (
    tuple(6 * index for index in range(5)),
    tuple(5 * index + 4 - index for index in range(5)),
)
LINES = ROWS + COLUMNS + DIAGONALS


def support(square: bytes, positions: Sequence[int]) -> Block:
    return frozenset(square[position] for position in positions if square[position] != CENTER)


def relation_profile(
    square: bytes,
    primitive4: set[Block],
    primitive5: set[Block],
) -> tuple[int, int, int]:
    flags = []
    for positions in LINES:
        block = support(square, positions)
        flags.append(block in (primitive4 if len(block) == 4 else primitive5))
    return sum(flags[:5]), sum(flags[5:10]), sum(flags[10:])


def relation_valid_square(square: bytes, z4: set[Block], z5: set[Block]) -> bool:
    if len(square) != 25 or square[12] != CENTER:
        return False
    values = [value for value in square if value != CENTER]
    if len(values) != 24 or set(values) != set(range(24)):
        return False
    return all(
        support(square, positions) in (z4 if CENTER in (square[p] for p in positions) else z5)
        for positions in LINES
    )


def act_square(square: bytes, action: Sequence[int]) -> bytes:
    return bytes(CENTER if value == CENTER else action[value] for value in square)


def encode_profile_histogram(counter: Counter[tuple[int, int, int]]) -> list[dict[str, object]]:
    return [
        {"profile": list(profile), "count": counter[profile]}
        for profile in sorted(counter)
    ]


def producer_comparison(
    primary: dict[str, object],
    counts: list[int],
    action_digest: str,
    square_digest: str,
    primitive_counts: Counter[int],
    primitive_profiles: Counter[tuple[int, int, int]],
    representative_square_count: int,
    viable_signature: list[tuple[int, int, int]],
    ordered_orthogonal_pairs: int,
) -> dict[str, bool]:
    results = primary["results"]  # type: ignore[index]
    assert isinstance(results, dict)
    primary_viable = results["viable_row_orbits"]
    assert isinstance(primary_viable, list)
    primary_signature = sorted(
        (
            int(record["row_orbit_size"]),
            int(record["representative_root_magic_squares"]),
            int(record["weighted_labelled_squares"]),
        )
        for record in primary_viable
    )
    return {
        "primary_passes": primary.get("pass") is True,
        "reconciliation_counts_equal": results["reconciliation_counts_in_required_order"] == counts,
        "representative_square_count_equal": results["representative_root_magic_squares"]
        == representative_square_count,
        "viable_orbit_signature_equal": primary_signature == sorted(viable_signature),
        "ordered_orthogonal_pair_count_equal": results[
            "ordered_orthogonal_row_column_resolution_pairs"
        ]
        == ordered_orthogonal_pairs,
        "primitive_spectrum_equal": results["primitive_line_count_histogram"]
        == {str(score): count for score, count in sorted(primitive_counts.items())},
        "primitive_profiles_equal": results["primitive_profile_histogram"]
        == encode_profile_histogram(primitive_profiles),
        "action_set_digest_equal": results["aut_d4_action_set_sha256"] == action_digest,
        "square_set_digest_equal": results["labelled_square_set_sha256"] == square_digest,
        "primary_declares_no_early_exit": results["early_exit"]["used"] is False,
    }


def run_verification() -> dict[str, object]:
    if not PRIMARY.exists():
        raise FileNotFoundError(f"primary receipt missing: {PRIMARY}")
    started_at = utc_now()
    start = time.perf_counter()

    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    relations2 = blocks_of_size(2)
    relations3 = blocks_of_size(3)
    blocks4 = blocks_of_size(4)
    blocks5 = blocks_of_size(5)
    proper_relations = relations2 + relations3 + blocks4
    primitive4 = {
        block for block in blocks4 if primitive_from_relations(block, relations2 + relations3)
    }
    primitive5 = {
        block for block in blocks5 if primitive_from_relations(block, proper_relations)
    }
    z4, z5 = set(blocks4), set(blocks5)

    actions = aut_d4_from_simple_basis_images()
    resolutions = enumerate_resolutions(blocks4, blocks5)
    orbits = resolution_orbits(resolutions, actions)

    representative_squares: list[bytes] = []
    orthogonal_representative_pairs = 0
    ordered_orthogonal_pairs = 0
    block_order_pairs = 0
    viable_signature: list[tuple[int, int, int]] = []
    for row_resolution, orbit_size in orbits:
        columns = orthogonal_columns(row_resolution, blocks4, blocks5)
        orthogonal_representative_pairs += len(columns)
        ordered_orthogonal_pairs += orbit_size * len(columns)
        local_squares: set[bytes] = set()
        for column_resolution in columns:
            for row_order in itertools.permutations(row_resolution[1]):
                row_blocks = positioned_blocks(row_resolution, row_order)
                for column_order in itertools.permutations(column_resolution[1]):
                    block_order_pairs += 1
                    column_blocks = positioned_blocks(column_resolution, column_order)
                    square = intersection_grid(row_blocks, column_blocks)
                    if support(square, DIAGONALS[0]) not in z4:
                        continue
                    if support(square, DIAGONALS[1]) not in z4:
                        continue
                    local_squares.add(square)
        representative_squares.extend(sorted(local_squares))
        if local_squares:
            viable_signature.append(
                (orbit_size, len(local_squares), orbit_size * len(local_squares))
            )

    squares = {
        act_square(square, action)
        for square in representative_squares
        for action in actions
    }
    primitive_counts: Counter[int] = Counter()
    primitive_profiles: Counter[tuple[int, int, int]] = Counter()
    invalid_squares = 0
    for square in sorted(squares):
        if not relation_valid_square(square, z4, z5):
            invalid_squares += 1
            continue
        profile = relation_profile(square, primitive4, primitive5)
        primitive_profiles[profile] += 1
        primitive_counts[sum(profile)] += 1

    counts = [
        len(ROOTS),
        len(blocks4),
        len(blocks5),
        len(actions),
        len(resolutions),
        len(orbits),
        orthogonal_representative_pairs,
        len(squares),
    ]
    action_digest = canonical_hash([list(action) for action in actions])
    square_digest = square_set_hash(squares)
    comparisons = producer_comparison(
        primary,
        counts,
        action_digest,
        square_digest,
        primitive_counts,
        primitive_profiles,
        len(representative_squares),
        viable_signature,
        ordered_orthogonal_pairs,
    )

    tampered_count = copy.deepcopy(primary)
    tampered_count["results"]["reconciliation_counts_in_required_order"][-1] += 1
    tampered_digest = copy.deepcopy(primary)
    tampered_digest["results"]["labelled_square_set_sha256"] = "0" * 64
    tampered_action_digest = copy.deepcopy(primary)
    tampered_action_digest["results"]["aut_d4_action_set_sha256"] = "0" * 64
    tampered_spectrum = copy.deepcopy(primary)
    tampered_spectrum["results"]["primitive_line_count_histogram"] = {"2": 1, "3": 110591}
    tampered_early_exit = copy.deepcopy(primary)
    tampered_early_exit["results"]["early_exit"]["used"] = True

    def all_comparisons(payload: dict[str, object]) -> bool:
        return all(
            producer_comparison(
                payload,
                counts,
                action_digest,
                square_digest,
                primitive_counts,
                primitive_profiles,
                len(representative_squares),
                viable_signature,
                ordered_orthogonal_pairs,
            ).values()
        )

    duplicate_square = bytearray(next(iter(squares)))
    duplicate_square[0] = duplicate_square[1]
    mutation_checks = {
        "tampered_total_count_rejected": not all_comparisons(tampered_count),
        "tampered_square_digest_rejected": not all_comparisons(tampered_digest),
        "tampered_action_digest_rejected": not all_comparisons(
            tampered_action_digest
        ),
        "tampered_primitive_spectrum_rejected": not all_comparisons(tampered_spectrum),
        "tampered_early_exit_flag_rejected": not all_comparisons(tampered_early_exit),
        "duplicate_root_square_rejected": not relation_valid_square(
            bytes(duplicate_square), z4, z5
        ),
    }
    checks = {
        "independent_reconciliation_counts": counts == EXPECTED_COUNTS,
        "independent_simple_basis_action_order_1152": len(actions) == 1152,
        "all_independent_actions_are_root_isometries": all(validate_action(action) for action in actions),
        "independent_primitive_splits": len(primitive4) == 72 and len(primitive5) == 96,
        "all_row_orbits_processed": len(orbits) == 165,
        "all_representative_orthogonal_pairs_processed": orthogonal_representative_pairs == 777,
        "all_block_order_pairs_processed": block_order_pairs == 777 * 24 * 24,
        "representative_square_count_160": len(representative_squares) == 160,
        "four_viable_row_orbits": len(viable_signature) == 4,
        "all_110592_distinct_squares_scanned": sum(primitive_counts.values()) == 110592,
        "no_invalid_expanded_square": invalid_squares == 0,
        "primitive_spectrum_constant_three": primitive_counts == Counter({3: 110592}),
        "all_primary_comparisons": all(comparisons.values()),
        "mutation_controls": all(mutation_checks.values()),
    }
    completed_at = utc_now()
    elapsed_ms = round((time.perf_counter() - start) * 1000)
    return {
        "schema": "p46.e05.d4_independent_verify.v1",
        "experiment_id": "P46-E05-VERIFY",
        "status": "PASS" if all(checks.values()) else "FAIL",
        "evidence_class": "independent exact finite verification; no claim promotion authority",
        "scope": "Independent reconstruction and full scan of the normalized 110592-square D4 root-magic universe, including all reconciliation counts and primitive-line profiles.",
        "non_claims": [
            "No novelty, priority or firstness decision.",
            "No affine extremal Z result for D4.",
            "No identification of distinct order-1152 actions by cardinality alone.",
            "No source-package code or hidden verifier is imported.",
        ],
        "command": "python -X utf8 -B scripts/p46_e05_d4_verify.py --write-receipt",
        "started_at_utc": started_at,
        "completed_at_utc": completed_at,
        "elapsed_ms": elapsed_ms,
        "environment": {
            "python": sys.version,
            "platform": platform.platform(),
            "random_seed": None,
            "third_party_packages": [],
        },
        "implementation_boundary": {
            "producer_imported": False,
            "source_package_imports": [],
            "source_package_files_read_at_runtime": [],
            "block_representation": "frozensets of root indices",
            "resolution_backend": "first-uncovered-root exact cover",
            "aut_d4_generation": "all simple-root basis images with identical Gram matrix; root signatures determine actions",
            "zero_and_primitive_test": "membership in independently enumerated zero-relation families and proper-relation containment",
            "checker_sha256": sha256_file(Path(__file__)),
            "producer_sha256": sha256_file(PRODUCER),
            "primary_receipt_sha256": sha256_file(PRIMARY),
        },
        "results": {
            "reconciliation_counts_in_required_order": counts,
            "zero_sum_relation_counts_sizes_2_to_5": {
                "2": len(relations2),
                "3": len(relations3),
                "4": len(blocks4),
                "5": len(blocks5),
            },
            "ordered_orthogonal_row_column_resolution_pairs": ordered_orthogonal_pairs,
            "representative_block_order_pairs_tested": block_order_pairs,
            "representative_root_magic_squares": len(representative_squares),
            "viable_orbit_signature_orbit_size_rep_squares_weight": [
                list(record) for record in sorted(viable_signature)
            ],
            "distinct_labelled_squares_scanned": sum(primitive_counts.values()),
            "primitive_line_count_histogram": {
                str(score): count for score, count in sorted(primitive_counts.items())
            },
            "primitive_profile_histogram": encode_profile_histogram(primitive_profiles),
            "labelled_square_set_sha256": square_digest,
            "aut_d4_action_set_sha256": action_digest,
            "early_exit_used": False,
        },
        "primary_comparisons": comparisons,
        "mutation_checks": mutation_checks,
        "checks": checks,
        "pass": all(checks.values()),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    payload = run_verification()
    if args.write_receipt:
        VERIFY_RECEIPT.parent.mkdir(parents=True, exist_ok=True)
        VERIFY_RECEIPT.write_text(
            json.dumps(payload, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
    print(
        json.dumps(
            {
                "experiment_id": payload["experiment_id"],
                "pass": payload["pass"],
                "elapsed_ms": payload["elapsed_ms"],
                "counts": payload["results"]["reconciliation_counts_in_required_order"],
                "primitive_spectrum": payload["results"]["primitive_line_count_histogram"],
                "square_digest_matches": payload["primary_comparisons"]["square_set_digest_equal"],
                "receipt_written": args.write_receipt,
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0 if payload["pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
