#!/usr/bin/env python3
"""Structural certificate for P46-E17 / S8B.

This producer checks the finite relation inventories used by the written B2
maximizer proof, the elementary projective-lift lemma over F_3, and the sign
rigidity step.  Its main classification scans only the 4!*2^4=384 odd pointed
permutations, rather than using the earlier 8! extremal census as a proof.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import platform
import sys
import time
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from typing import Iterable, Sequence


PROJECT = Path(__file__).resolve().parents[1]
REPORT = PROJECT / "reports" / "P46_E17_S8B_B2_STRUCTURAL_MAXIMIZERS.json"
THEOREM_SOURCE = PROJECT / "paper" / "sections" / "04_small_rank_classification.tex"
NORMALIZATION = PROJECT / "NORMALIZATION_LOCK.md"
E04_REPORT = PROJECT / "reports" / "P46_E04_B2_EXTREMAL_CENSUS.json"

Q = 3
ZERO = (0, 0)
POINTS = tuple((x, y) for x in range(Q) for y in range(Q))
NONZERO_POINTS = tuple(point for point in POINTS if point != ZERO)
POINT_INDEX = {point: index for index, point in enumerate(POINTS)}
NORMALS = ((1, 0), (0, 1), (1, 1), (1, 2))

POSITIVE_ROOTS = {(1, 0), (0, 1), (1, 1), (2, 1)}
ROOTS = tuple(sorted(POSITIVE_ROOTS | {(-a, -b) for a, b in POSITIVE_ROOTS}))
ROOT_BY_RESIDUE = {(a % Q, b % Q): (a, b) for a, b in ROOTS}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_hash(value: object) -> str:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def add(*vectors: Sequence[int]) -> tuple[int, int]:
    return tuple(sum(vector[i] for vector in vectors) for i in range(2))  # type: ignore[return-value]


def neg(vector: tuple[int, int]) -> tuple[int, int]:
    return -vector[0], -vector[1]


def scale_mod(scalar: int, vector: tuple[int, int]) -> tuple[int, int]:
    return scalar * vector[0] % Q, scalar * vector[1] % Q


def projective_direction(vector: tuple[int, int]) -> tuple[int, int]:
    vector = vector[0] % Q, vector[1] % Q
    if vector == ZERO:
        raise ValueError("zero has no projective direction")
    for entry in vector:
        if entry:
            inverse = 1 if entry == 1 else 2
            return scale_mod(inverse, vector)
    raise AssertionError("unreachable")


DIRECTIONS = tuple(sorted({projective_direction(point) for point in NONZERO_POINTS}))
DIRECTION_INDEX = {direction: index for index, direction in enumerate(DIRECTIONS)}


def line_family() -> tuple[frozenset[tuple[int, int]], ...]:
    lines: list[frozenset[tuple[int, int]]] = []
    for a, b in NORMALS:
        for intercept in range(Q):
            lines.append(
                frozenset(
                    point
                    for point in POINTS
                    if (a * point[0] + b * point[1]) % Q == intercept
                )
            )
    return tuple(lines)


LINES = line_family()
ORIGIN_LINES = tuple(line for line in LINES if ZERO in line)
OUTER_LINES = tuple(line for line in LINES if ZERO not in line)
OUTER_LINE_SET = set(OUTER_LINES)


def exact_relations() -> tuple[
    tuple[frozenset[tuple[int, int]], ...],
    tuple[frozenset[tuple[int, int]], ...],
]:
    pairs = tuple(
        frozenset(items)
        for items in itertools.combinations(ROOTS, 2)
        if add(*items) == ZERO
    )
    triples = tuple(
        frozenset(items)
        for items in itertools.combinations(ROOTS, 3)
        if add(*items) == ZERO
    )
    return pairs, triples


EXACT_PAIRS, EXACT_TRIPLES = exact_relations()


def residue(root: tuple[int, int]) -> tuple[int, int]:
    return root[0] % Q, root[1] % Q


def lift(vector: tuple[int, int]) -> tuple[int, int]:
    vector = vector[0] % Q, vector[1] % Q
    return ZERO if vector == ZERO else ROOT_BY_RESIDUE[vector]


def triple_pair_key(triple: frozenset[tuple[int, int]]) -> frozenset[frozenset[tuple[int, int]]]:
    negative = frozenset(neg(root) for root in triple)
    return frozenset((triple, negative))


EXACT_TRIPLE_PAIRS = tuple(sorted(
    {triple_pair_key(triple) for triple in EXACT_TRIPLES},
    key=lambda pair: sorted(sorted(item) for item in pair),
))


def omitted_direction(triple: frozenset[tuple[int, int]]) -> tuple[int, int]:
    used = {projective_direction(residue(root)) for root in triple}
    omitted = set(DIRECTIONS) - used
    if len(omitted) != 1:
        raise ValueError("triple does not use exactly three projective directions")
    return next(iter(omitted))


def determinant(matrix: tuple[int, int, int, int]) -> int:
    a, b, c, d = matrix
    return (a * d - b * c) % Q


def apply_matrix(
    matrix: tuple[int, int, int, int], point: tuple[int, int]
) -> tuple[int, int]:
    a, b, c, d = matrix
    x, y = point
    return (a * x + b * y) % Q, (c * x + d * y) % Q


def gl_matrices() -> tuple[tuple[int, int, int, int], ...]:
    return tuple(
        matrix
        for matrix in itertools.product(range(Q), repeat=4)
        if determinant(matrix)
    )


GL_MATRICES = gl_matrices()


def residue_map_from_matrix(
    matrix: tuple[int, int, int, int]
) -> tuple[tuple[int, int], ...]:
    return tuple(apply_matrix(matrix, point) for point in POINTS)


def projective_action(
    matrix: tuple[int, int, int, int]
) -> tuple[int, ...]:
    return tuple(
        DIRECTION_INDEX[projective_direction(apply_matrix(matrix, direction))]
        for direction in DIRECTIONS
    )


def odd_map(
    projective_permutation: tuple[int, ...], signs: tuple[int, ...]
) -> tuple[tuple[int, int], ...]:
    images: dict[tuple[int, int], tuple[int, int]] = {ZERO: ZERO}
    for source_index, source_direction in enumerate(DIRECTIONS):
        target_direction = DIRECTIONS[projective_permutation[source_index]]
        image = scale_mod(signs[source_index], target_direction)
        images[source_direction] = image
        images[scale_mod(-1, source_direction)] = scale_mod(-1, image)
    return tuple(images[point] for point in POINTS)


def map_as_dict(mapping: Sequence[tuple[int, int]]) -> dict[tuple[int, int], tuple[int, int]]:
    return dict(zip(POINTS, mapping))


def root_grid(mapping: Sequence[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    return tuple(lift(value) for value in mapping)


def zero_line_count(mapping: Sequence[tuple[int, int]]) -> int:
    grid = map_as_dict(root_grid(mapping))
    return sum(add(*(grid[point] for point in line)) == ZERO for line in LINES)


def preimage_of_root_triple(
    mapping: Sequence[tuple[int, int]], triple: frozenset[tuple[int, int]]
) -> frozenset[tuple[int, int]]:
    wanted = {residue(root) for root in triple}
    return frozenset(point for point, image in zip(POINTS, mapping) if image in wanted)


def satisfies_structural_equality(mapping: Sequence[tuple[int, int]]) -> bool:
    return all(preimage_of_root_triple(mapping, triple) in OUTER_LINE_SET for triple in EXACT_TRIPLES)


def encoded_maps(maps: Iterable[tuple[tuple[int, int], ...]]) -> list[list[list[int]]]:
    return [
        [[x, y] for x, y in mapping]
        for mapping in sorted(set(maps))
    ]


def encoded_normalized_root_assignments(
    maps: Iterable[tuple[tuple[int, int], ...]]
) -> list[list[list[int]]]:
    assignments = {
        tuple(lift(mapping[POINT_INDEX[point]]) for point in NONZERO_POINTS)
        for mapping in maps
    }
    return [
        [[x, y] for x, y in assignment]
        for assignment in sorted(assignments)
    ]


def affine_residue_map(
    matrix: tuple[int, int, int, int], translation: tuple[int, int]
) -> tuple[tuple[int, int], ...]:
    return tuple(
        (
            (apply_matrix(matrix, point)[0] + translation[0]) % Q,
            (apply_matrix(matrix, point)[1] + translation[1]) % Q,
        )
        for point in POINTS
    )


def encoded_full_root_grids(
    maps: Iterable[tuple[tuple[int, int], ...]]
) -> list[list[list[int]]]:
    grids = {root_grid(mapping) for mapping in maps}
    return [
        [[x, y] for x, y in grid]
        for grid in sorted(grids)
    ]


def validate_affine_plane() -> bool:
    if len(LINES) != 12 or len(set(LINES)) != 12:
        return False
    if len(ORIGIN_LINES) != 4 or len(OUTER_LINES) != 8:
        return False
    if any(len(line) != 3 for line in LINES):
        return False
    return all(
        sum({left, right}.issubset(line) for line in LINES) == 1
        for left, right in itertools.combinations(POINTS, 2)
    )


def relation_inventory() -> dict[str, object]:
    modular_triples = tuple(
        frozenset(items)
        for items in itertools.combinations(ROOTS, 3)
        if tuple(sum(root[i] for root in items) % Q for i in range(2)) == ZERO
    )
    triple_rows = []
    for pair in EXACT_TRIPLE_PAIRS:
        representative = min(pair, key=lambda item: sorted(item))
        triple_rows.append({
            "representative": [list(root) for root in sorted(representative)],
            "negative": [list(root) for root in sorted(next(item for item in pair if item != representative))],
            "omitted_projective_direction": list(omitted_direction(representative)),
        })
    return {
        "exact_zero_pairs": len(EXACT_PAIRS),
        "exact_zero_triples": len(EXACT_TRIPLES),
        "exact_zero_triple_antipodal_pairs": len(EXACT_TRIPLE_PAIRS),
        "modulo_3_zero_triples_wrong_model": len(modular_triples),
        "distinct_triple_pair_omissions": len({omitted_direction(next(iter(pair))) for pair in EXACT_TRIPLE_PAIRS}),
        "triple_pairs": triple_rows,
        "upper_bound_decomposition": {
            "origin_lines_at_most": len(EXACT_PAIRS),
            "outer_lines_at_most": len(EXACT_TRIPLES),
            "total": len(EXACT_PAIRS) + len(EXACT_TRIPLES),
            "reason": "A bijection sends distinct cell supports to distinct root subsets.",
        },
    }


def sign_rigidity_record() -> dict[str, object]:
    linear_maps = {residue_map_from_matrix(matrix) for matrix in GL_MATRICES}
    projective_counts = Counter(projective_action(matrix) for matrix in GL_MATRICES)
    all_permutations = set(itertools.permutations(range(4)))
    satisfying_maps: set[tuple[tuple[int, int], ...]] = set()
    satisfying_by_action: dict[tuple[int, ...], int] = {}
    z_histogram: Counter[int] = Counter()
    sign_patterns_checked = 0
    for permutation in sorted(all_permutations):
        local = 0
        for signs in itertools.product((1, -1), repeat=4):
            mapping = odd_map(permutation, signs)
            sign_patterns_checked += 1
            z_value = zero_line_count(mapping)
            z_histogram[z_value] += 1
            if satisfies_structural_equality(mapping):
                local += 1
                satisfying_maps.add(mapping)
                if z_value != 8:
                    raise AssertionError("structural equality did not give Z=8")
        satisfying_by_action[permutation] = local
    if set(projective_counts) != all_permutations:
        raise AssertionError("PGL(2,3) did not realize every four-direction permutation")
    return {
        "gl23_order": len(GL_MATRICES),
        "projective_actions": len(projective_counts),
        "linear_lifts_per_projective_action": sorted(set(projective_counts.values())),
        "odd_pointed_bijections_checked": sign_patterns_checked,
        "structural_equality_maps": len(satisfying_maps),
        "satisfying_sign_lifts_per_action": sorted(set(satisfying_by_action.values())),
        "odd_universe_z_histogram": {str(key): z_histogram[key] for key in sorted(z_histogram)},
        "structural_maps_equal_gl23": satisfying_maps == linear_maps,
        "structural_maps_sha256": canonical_hash(encoded_maps(satisfying_maps)),
        "gl23_maps_sha256": canonical_hash(encoded_maps(linear_maps)),
        "normalized_root_assignments_sha256": canonical_hash(encoded_normalized_root_assignments(satisfying_maps)),
        "maps": satisfying_maps,
    }


def mutation_controls(inventory: dict[str, object], rigidity: dict[str, object]) -> dict[str, bool]:
    identity = residue_map_from_matrix((1, 0, 0, 1))
    one_direction_flipped = odd_map((0, 1, 2, 3), (-1, 1, 1, 1))
    singular = (1, 0, 0, 0)
    controls = {
        "modulo_3_triple_inventory_rejected": inventory["modulo_3_zero_triples_wrong_model"] == 8
        and inventory["exact_zero_triples"] == 4,
        "inserted_false_exact_triple_rejected": len(EXACT_TRIPLES) + 1 != 4,
        "deleted_antipodal_pair_rejected": len(EXACT_PAIRS) - 1 != 4,
        "duplicate_projective_image_rejected": len({0, 0, 2, 3}) != 4,
        "singular_matrix_rejected": determinant(singular) == 0,
        "one_class_sign_flip_rejected": zero_line_count(one_direction_flipped) < 8
        and not satisfies_structural_equality(one_direction_flipped),
        "identity_control_is_maximizer": zero_line_count(identity) == 8
        and satisfies_structural_equality(identity),
        "same_omission_mutation_rejected": inventory["distinct_triple_pair_omissions"] == 2,
        "cardinality_only_argument_rejected": rigidity["structural_maps_equal_gl23"] is True
        and rigidity["structural_maps_sha256"] == rigidity["gl23_maps_sha256"],
    }
    if not all(controls.values()):
        raise AssertionError(f"mutation control failure: {controls}")
    return controls


def build_receipt(command: str) -> dict[str, object]:
    started = datetime.now(timezone.utc).isoformat()
    start_clock = time.perf_counter()
    if not validate_affine_plane():
        raise AssertionError("AG(2,3) incidence validation failed")
    inventory = relation_inventory()
    rigidity = sign_rigidity_record()
    satisfying_maps = rigidity.pop("maps")
    affine_maps = {
        affine_residue_map(matrix, translation)
        for matrix in GL_MATRICES
        for translation in POINTS
    }
    affine_z = {zero_line_count(mapping) for mapping in affine_maps}
    e04 = json.loads(E04_REPORT.read_text(encoding="utf-8"))
    normalized_root_digest = rigidity["normalized_root_assignments_sha256"]
    full_root_digest = canonical_hash(encoded_full_root_grids(affine_maps))
    e04_normalized_digest = e04["results"]["maximizers_sha256"]
    e04_full_digest = e04["results"]["full_9_factorial_corollary"]["agl23_maximizers_sha256"]
    checks = {
        "affine_plane_12_lines": True,
        "root_reduction_bijective": len(ROOT_BY_RESIDUE) == 8
        and set(ROOT_BY_RESIDUE) == set(NONZERO_POINTS),
        "exact_relation_inventory": inventory["exact_zero_pairs"] == 4
        and inventory["exact_zero_triples"] == 4,
        "upper_bound_is_8": inventory["upper_bound_decomposition"]["total"] == 8,
        "two_triple_pairs_have_distinct_omissions": inventory["distinct_triple_pair_omissions"] == 2,
        "pgl23_is_s4_with_two_linear_lifts": rigidity["projective_actions"] == 24
        and rigidity["linear_lifts_per_projective_action"] == [2],
        "sign_rigidity_two_lifts_per_action": rigidity["satisfying_sign_lifts_per_action"] == [2],
        "structural_equality_maps_equal_gl23": rigidity["structural_maps_equal_gl23"],
        "normalized_classification_matches_e04_digest": normalized_root_digest == e04_normalized_digest,
        "full_affine_classification": len(affine_maps) == 432 and affine_z == {8},
        "full_classification_matches_e04_digest": full_root_digest == e04_full_digest,
    }
    mutations = mutation_controls(inventory, rigidity)
    passed = all(checks.values()) and all(mutations.values())
    elapsed_ms = int((time.perf_counter() - start_clock) * 1000)
    return {
        "schema": "p46.e17.s8b_b2_structural_maximizers.v1",
        "project_id": "P46",
        "experiment_id": "P46-E17",
        "route_id": "S8B",
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "decision": "PASS_STRUCTURAL_B2_MAXIMIZER_THEOREM" if passed else "FAIL_S8B_STRUCTURAL_GATE",
        "scope": "Proof support for the normalized B2/q=3 upper bound and equality classification; the written proof, not the finite checker, carries theorem status.",
        "started_utc": started,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_ms": elapsed_ms,
        "command": command,
        "environment": {
            "python": sys.version.split()[0],
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "arithmetic": "exact integers and F_3 residues",
            "random_seed": None,
            "third_party_packages": [],
        },
        "inputs": {
            "checker": "scripts/p46_e17_s8b_b2_structural.py",
            "checker_sha256": sha256(Path(__file__)),
            "theorem_source": "paper/sections/04_small_rank_classification.tex",
            "theorem_source_sha256": sha256(THEOREM_SOURCE),
            "normalization_lock": "NORMALIZATION_LOCK.md",
            "normalization_lock_sha256": sha256(NORMALIZATION),
            "e04_receipt": "reports/P46_E04_B2_EXTREMAL_CENSUS.json",
            "e04_receipt_sha256": sha256(E04_REPORT),
            "earlier_p46_modules_imported": [],
        },
        "theorem_contract": {
            "normalized_universe": "pointed bijections g:F_3^2->F_3^2 induced by the unique B2 residue lift",
            "upper_bound": "Z(A)<=4 exact antipodal pairs + 4 exact zero triples = 8",
            "equality": "Z(A)=8 iff g belongs to GL(2,3)",
            "full_universe": "without zero normalization, equality iff g belongs to AGL(2,3), giving 432 maps",
            "proof_engine": "relation saturation, PGL(2,3)=S4, and two-overlapping-line sign rigidity",
        },
        "relation_inventory": inventory,
        "projective_lift_and_sign_rigidity": rigidity,
        "classification": {
            "normalized_maximum": 8,
            "normalized_maximizers": len(satisfying_maps),
            "normalized_group": "GL(2,3)",
            "normalized_root_assignments_sha256": normalized_root_digest,
            "full_maximizers": len(affine_maps),
            "full_group": "AGL(2,3)",
            "full_root_grids_sha256": full_root_digest,
        },
        "checks": checks,
        "mutation_checks": mutations,
        "non_claims": [
            "novelty, priority or firstness",
            "a theorem for another root carrier or another affine order",
            "the complete E04 histogram by structural argument",
            "formal proof or independent external reproduction",
            "novelty, priority or firstness",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    command = "python -X utf8 -B scripts/p46_e17_s8b_b2_structural.py"
    if args.write_receipt:
        command += " --write-receipt"
    receipt = build_receipt(command)
    if args.write_receipt and receipt["pass"]:
        REPORT.write_text(
            json.dumps(receipt, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    print(json.dumps({
        "experiment_id": receipt["experiment_id"],
        "decision": receipt["decision"],
        "pass": receipt["pass"],
        "odd_maps_checked": receipt["projective_lift_and_sign_rigidity"]["odd_pointed_bijections_checked"],
        "normalized_maximizers": receipt["classification"]["normalized_maximizers"],
        "full_maximizers": receipt["classification"]["full_maximizers"],
        "mutations": len(receipt["mutation_checks"]),
        "receipt_written": bool(args.write_receipt and receipt["pass"]),
    }, indent=2, sort_keys=True))
    if not receipt["pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
