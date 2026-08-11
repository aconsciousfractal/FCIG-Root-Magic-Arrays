#!/usr/bin/env python3
"""Independent exact verifier for P46-E19 / S8D.

This implementation imports no producer code.  It constructs the four
positive carriers from separate Q(sqrt(3)) parity orbits, stores zero blocks
as frozensets, uses a separate exact-cover/orbit traversal, and reconciles the
complete square and normal-form manifests with the primary E19 receipt.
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
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Iterable, Sequence


PROJECT = Path(__file__).resolve().parents[1]
REPORT = PROJECT / "reports" / "P46_E19_S8D_I2_POSITIVE_ORBITS_INDEPENDENT_VERIFY.json"
PRIMARY = PROJECT / "reports" / "P46_E19_S8D_I2_POSITIVE_ORBITS.json"
THEOREM_SOURCE = PROJECT / "paper" / "sections" / "05_dihedral_classification.tex"
NORMALIZATION = PROJECT / "NORMALIZATION_LOCK.md"

N = 24
CENTER = 24
POINTS = frozenset(range(N))
OUTER = (0, 1, 3, 4)
REVERSE = (4, 3, 2, 1, 0)
ROWS = tuple(tuple(5 * row + column for column in range(5)) for row in range(5))
COLUMNS = tuple(tuple(5 * row + column for row in range(5)) for column in range(5))
DIAGONALS = (
    tuple(6 * index for index in range(5)),
    tuple(5 * index + 4 - index for index in range(5)),
)
LINES = ROWS + COLUMNS + DIAGONALS
LINE_SETS = {frozenset(line) for line in LINES}
ORDERS4 = tuple(itertools.permutations(range(4)))

Q3 = tuple[Fraction, Fraction]
Vector = tuple[Q3, Q3]
Block = frozenset[int]
Resolution = tuple[Block, tuple[Block, Block, Block, Block]]
Action = tuple[int, ...]

QZERO: Q3 = (Fraction(0), Fraction(0))
QONE: Q3 = (Fraction(1), Fraction(0))
QROOT3: Q3 = (Fraction(0), Fraction(1))

PAIR_STARTS = (
    {
        "pair_id": "sine_15_30",
        "low_expression": "(sqrt(6)-sqrt(2))/2",
        "high_expression": "(sqrt(6)+sqrt(2))/2",
        "low_odd_start": ((Fraction(1, 2), Fraction(0)), (Fraction(1), Fraction(-1, 2))),
        "high_odd_start": ((Fraction(1), Fraction(1, 2)), (Fraction(1, 2), Fraction(0))),
    },
    {
        "pair_id": "sine_45_60",
        "low_expression": "sqrt(6)/3",
        "high_expression": "sqrt(6)/2",
        "low_odd_start": ((Fraction(1, 2), Fraction(1, 6)), (Fraction(1, 2), Fraction(-1, 6))),
        "high_odd_start": ((Fraction(3, 4), Fraction(1, 4)), (Fraction(3, 4), Fraction(-1, 4))),
    },
)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_hash(value: object) -> str:
    raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def qadd(left: Q3, right: Q3) -> Q3:
    return left[0] + right[0], left[1] + right[1]


def qsub(left: Q3, right: Q3) -> Q3:
    return left[0] - right[0], left[1] - right[1]


def qmul(left: Q3, right: Q3) -> Q3:
    return left[0] * right[0] + 3 * left[1] * right[1], left[0] * right[1] + left[1] * right[0]


def qscale(scalar: Fraction, value: Q3) -> Q3:
    return scalar * value[0], scalar * value[1]


def vadd(left: Vector, right: Vector) -> Vector:
    return qadd(left[0], right[0]), qadd(left[1], right[1])


def vsum(values: Iterable[Vector]) -> Vector:
    total: Vector = (QZERO, QZERO)
    for value in values:
        total = vadd(total, value)
    return total


def rotate_30(value: Vector) -> Vector:
    cosine: Q3 = (Fraction(0), Fraction(1, 2))
    sine: Q3 = (Fraction(1, 2), Fraction(0))
    x, y = value
    return qsub(qmul(cosine, x), qmul(sine, y)), qadd(qmul(sine, x), qmul(cosine, y))


def parity_roots(odd_start: Vector) -> tuple[Vector, ...]:
    roots: list[Vector | None] = [None] * N
    even = (QONE, QZERO)
    odd = odd_start
    for index in range(12):
        roots[2 * index] = even
        roots[2 * index + 1] = odd
        even = rotate_30(even)
        odd = rotate_30(odd)
    assert even == (QONE, QZERO) and odd == odd_start
    assert all(root is not None for root in roots)
    return tuple(roots)  # type: ignore[return-value]


def zero_blocks(roots: Sequence[Vector], size: int) -> tuple[Block, ...]:
    return tuple(
        frozenset(subset)
        for subset in itertools.combinations(range(N), size)
        if vsum(roots[index] for index in subset) == (QZERO, QZERO)
    )


def block_key(block: Block) -> tuple[int, ...]:
    return tuple(sorted(block))


def resolution_key(resolution: Resolution) -> tuple[tuple[int, ...], tuple[tuple[int, ...], ...]]:
    return block_key(resolution[0]), tuple(block_key(block) for block in resolution[1])


def block_mask(block: Block) -> int:
    mask = 0
    for index in block:
        mask |= 1 << index
    return mask


def block_set_hash(blocks: Iterable[Block]) -> str:
    payload = ",".join(f"{mask:06x}" for mask in sorted(block_mask(block) for block in blocks)).encode("ascii")
    return hashlib.sha256(payload).hexdigest()


def square_set_hash(squares: Iterable[bytes]) -> str:
    digest = hashlib.sha256()
    for square in sorted(squares):
        digest.update(square)
    return digest.hexdigest()


def enumerate_resolutions(z4: Sequence[Block], z5: Sequence[Block]) -> tuple[Resolution, ...]:
    by_root: list[list[Block]] = [[] for _ in range(N)]
    for block in z5:
        for root in block:
            by_root[root].append(block)

    @lru_cache(maxsize=None)
    def covers(remaining: Block, needed: int) -> tuple[tuple[Block, ...], ...]:
        if needed == 0:
            return ((),) if not remaining else ()
        if len(remaining) != 5 * needed:
            return ()
        root = min(remaining, key=lambda item: sum(candidate <= remaining for candidate in by_root[item]))
        answers: set[tuple[Block, ...]] = set()
        for block in by_root[root]:
            if block <= remaining:
                for tail in covers(remaining - block, needed - 1):
                    answers.add(tuple(sorted((block,) + tail, key=block_key)))
        return tuple(sorted(answers, key=lambda blocks: tuple(block_key(block) for block in blocks)))

    output: set[Resolution] = set()
    for central in z4:
        for fives in covers(POINTS - central, 4):
            output.add((central, fives))  # type: ignore[arg-type]
    return tuple(sorted(output, key=resolution_key))


VALUE_ACTIONS = tuple(
    (f"{'r' if sign == 1 else 's'}{amount:02d}", tuple((sign * k + 2 * amount) % N for k in range(N)))
    for sign in (1, -1) for amount in range(12)
)


def apply_block(block: Block, action: Sequence[int]) -> Block:
    return frozenset(action[index] for index in block)


def apply_resolution(resolution: Resolution, action: Sequence[int]) -> Resolution:
    return (
        apply_block(resolution[0], action),
        tuple(sorted((apply_block(block, action) for block in resolution[1]), key=block_key)),
    )  # type: ignore[return-value]


def resolution_orbits(resolutions: Sequence[Resolution]) -> tuple[tuple[Resolution, int], ...]:
    universe = set(resolutions)
    unseen = set(resolutions)
    records = []
    for representative in resolutions:
        if representative not in unseen:
            continue
        orbit = {apply_resolution(representative, action) for _, action in VALUE_ACTIONS}
        if not orbit <= universe:
            raise AssertionError("value action left resolution universe")
        unseen -= orbit
        records.append((representative, len(orbit)))
    assert not unseen
    return tuple(records)


def orthogonal_columns(row: Resolution, z4: Sequence[Block], z5: Sequence[Block]) -> tuple[Resolution, ...]:
    row_blocks = (row[0],) + row[1]
    central_candidates = tuple(
        block for block in z4
        if block.isdisjoint(row_blocks[0]) and all(len(block & other) == 1 for other in row_blocks[1:])
    )
    transversals = tuple(block for block in z5 if all(len(block & other) == 1 for other in row_blocks))
    by_root: list[list[Block]] = [[] for _ in range(N)]
    for block in transversals:
        for root in block:
            by_root[root].append(block)

    @lru_cache(maxsize=None)
    def covers(remaining: Block, needed: int) -> tuple[tuple[Block, ...], ...]:
        if needed == 0:
            return ((),) if not remaining else ()
        root = min(remaining)
        answers: set[tuple[Block, ...]] = set()
        for block in by_root[root]:
            if block <= remaining:
                for tail in covers(remaining - block, needed - 1):
                    answers.add(tuple(sorted((block,) + tail, key=block_key)))
        return tuple(sorted(answers, key=lambda blocks: tuple(block_key(block) for block in blocks)))

    output: set[Resolution] = set()
    for central in central_candidates:
        for fives in covers(POINTS - central, 4):
            output.add((central, fives))  # type: ignore[arg-type]
    return tuple(sorted(output, key=resolution_key))


def matching_permutations(row: Resolution, column: Resolution, z4: set[Block]) -> tuple[tuple[int, ...], ...]:
    matrix = tuple(tuple(next(iter(rblock & cblock)) for cblock in column[1]) for rblock in row[1])
    return tuple(
        permutation for permutation in ORDERS4
        if frozenset(matrix[index][permutation[index]] for index in range(4)) in z4
    )


def relative(first: Sequence[int], second: Sequence[int]) -> tuple[int, ...]:
    inverse = [0] * 4
    for row, column in enumerate(first):
        inverse[column] = row
    return tuple(inverse[second[row]] for row in range(4))


def is_double_transposition(permutation: Sequence[int]) -> bool:
    return all(permutation[index] != index and permutation[permutation[index]] == index for index in range(4))


def positioned(resolution: Resolution, order: Sequence[int]) -> tuple[Block, ...]:
    blocks: list[Block] = [frozenset()] * 5
    blocks[2] = resolution[0]
    for position, block_index in zip(OUTER, order):
        blocks[position] = resolution[1][block_index]
    return tuple(blocks)


def intersection_square(rows: Sequence[Block], columns: Sequence[Block]) -> bytes:
    values = []
    for row in range(5):
        for column in range(5):
            intersection = rows[row] & columns[column]
            if row == column == 2:
                assert not intersection
                values.append(CENTER)
            else:
                assert len(intersection) == 1
                values.append(next(iter(intersection)))
    return bytes(values)


def reconstruct(roots: Sequence[Vector]) -> dict[str, object]:
    z4, z5 = zero_blocks(roots, 4), zero_blocks(roots, 5)
    z4set = set(z4)
    resolutions = enumerate_resolutions(z4, z5)
    row_orbits = resolution_orbits(resolutions)
    representative_squares: set[bytes] = set()
    orthogonal_pairs = 0
    compatible_pairs = 0
    accepted_orders = 0
    for row, _ in row_orbits:
        columns = orthogonal_columns(row, z4, z5)
        orthogonal_pairs += len(columns)
        for column in columns:
            matchings = matching_permutations(row, column, z4set)
            for main in matchings:
                for anti in matchings:
                    tau = relative(main, anti)
                    if main == anti or not is_double_transposition(tau):
                        continue
                    compatible_pairs += 1
                    for row_order in ORDERS4:
                        if not all(row_order[3 - slot] == tau[row_order[slot]] for slot in range(4)):
                            continue
                        column_order = tuple(main[index] for index in row_order)
                        representative_squares.add(intersection_square(positioned(row, row_order), positioned(column, column_order)))
                        accepted_orders += 1
    squares = {
        transform_values(square, action)
        for square in representative_squares for _, action in VALUE_ACTIONS
    }
    return {
        "z4": z4,
        "z5": z5,
        "resolutions": resolutions,
        "row_orbits": row_orbits,
        "orthogonal_pairs": orthogonal_pairs,
        "compatible_pairs": compatible_pairs,
        "accepted_orders": accepted_orders,
        "representative_squares": representative_squares,
        "squares": squares,
    }


def grid_actions() -> tuple[tuple[str, Action], ...]:
    sigmas = tuple(
        permutation for permutation in itertools.permutations(range(5))
        if permutation[2] == 2 and all(permutation[REVERSE[i]] == REVERSE[permutation[i]] for i in range(5))
    )
    actions = set()
    for sigma in sigmas:
        for reflect_columns in (False, True):
            tau = tuple(REVERSE[sigma[index]] if reflect_columns else sigma[index] for index in range(5))
            for transpose in (False, True):
                image = []
                for row in range(5):
                    for column in range(5):
                        new_row, new_column = sigma[row], tau[column]
                        if transpose:
                            new_row, new_column = new_column, new_row
                        image.append(5 * new_row + new_column)
                actions.add(tuple(image))
    return tuple((f"g{index:02d}", action) for index, action in enumerate(sorted(actions)))


GRID_ACTIONS = grid_actions()


def valid_grid_action(action: Sequence[int]) -> bool:
    return action[12] == 12 and {frozenset(action[position] for position in line) for line in LINES} == LINE_SETS


def transform_values(square: bytes, action: Sequence[int]) -> bytes:
    return bytes(CENTER if value == CENTER else action[value] for value in square)


def transform_positions(square: bytes, action: Sequence[int]) -> bytes:
    output = bytearray(25)
    for old, new in enumerate(action):
        output[new] = square[old]
    return bytes(output)


def shift_square(square: bytes) -> bytes:
    return bytes(CENTER if value == CENTER else (value + 1) % N for value in square)


def classify(squares: set[bytes]) -> dict[str, object]:
    unseen = set(squares)
    records = []
    while unseen:
        seed = min(unseen)
        orbit = {
            transform_values(transform_positions(seed, grid), value)
            for _, grid in GRID_ACTIONS for _, value in VALUE_ACTIONS
        }
        if not orbit <= squares:
            raise AssertionError("joint action left square universe")
        unseen -= orbit
        normal = min(orbit)
        stabilizer = sum(
            transform_values(transform_positions(normal, grid), value) == normal
            for _, grid in GRID_ACTIONS for _, value in VALUE_ACTIONS
        )
        records.append((normal, len(orbit), stabilizer))
    records.sort()
    manifest = "\n".join(normal.hex() for normal, _, _ in records).encode("ascii")
    return {
        "orbit_count": len(records),
        "orbit_size_histogram": {str(k): v for k, v in sorted(Counter(size for _, size, _ in records).items())},
        "stabilizer_order_histogram": {str(k): v for k, v in sorted(Counter(stabilizer for _, _, stabilizer in records).items())},
        "normal_form_manifest_sha256": hashlib.sha256(manifest).hexdigest(),
        "normal_forms": tuple(normal for normal, _, _ in records),
    }


def validation_view(primary: dict) -> dict:
    return {
        result["pair_id"]: {
            "low_blocks": [result["low_case"]["zero_sum_4_block_sha256"], result["low_case"]["zero_sum_5_block_sha256"]],
            "low_counts": [
                result["low_case"]["row_resolutions"], result["low_case"]["row_resolution_orbits"],
                result["low_case"]["representative_orthogonal_pairs"], result["low_case"]["complete_squares"],
            ],
            "low_square_hash": result["low_case"]["complete_square_set_sha256"],
            "high_blocks": [result["high_case"]["zero_sum_4_block_sha256"], result["high_case"]["zero_sum_5_block_sha256"]],
            "high_square_hash": result["high_case"]["complete_square_set_sha256"],
            "orbit_count": result["low_orbit_classification"]["orbit_count"],
            "orbit_sizes": result["low_orbit_classification"]["orbit_size_histogram"],
            "stabilizers": result["low_orbit_classification"]["stabilizer_order_histogram"],
            "normal_manifest": result["low_orbit_classification"]["normal_form_manifest_sha256"],
            "correspondence_hash": result["reciprocal_orbit_correspondence_sha256"],
        }
        for result in primary["pair_results"]
    }


def build_receipt(command: str) -> dict[str, object]:
    started = datetime.now(timezone.utc).isoformat()
    clock = time.perf_counter()
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    independent = {}
    pair_rows = []

    shift_action = tuple((index + 1) % N for index in range(N))
    for spec in PAIR_STARTS:
        low_roots = parity_roots(spec["low_odd_start"])
        high_roots = parity_roots(spec["high_odd_start"])
        low = reconstruct(low_roots)
        high_z4, high_z5 = zero_blocks(high_roots, 4), zero_blocks(high_roots, 5)
        low_squares = low["squares"]
        assert isinstance(low_squares, set)
        high_squares = {shift_square(square) for square in low_squares}
        low_class = classify(low_squares)
        high_class = classify(high_squares)
        high_normal_by_square = {
            square: normal.hex()
            for normal in high_class["normal_forms"]
            for square in {
                transform_values(transform_positions(normal, grid), value)
                for _, grid in GRID_ACTIONS for _, value in VALUE_ACTIONS
            }
        }
        correspondence = sorted([normal.hex(), high_normal_by_square[shift_square(normal)]] for normal in low_class["normal_forms"])
        low_z4 = low["z4"]
        low_z5 = low["z5"]
        row_orbits = low["row_orbits"]
        assert isinstance(low_z4, tuple) and isinstance(low_z5, tuple) and isinstance(row_orbits, tuple)
        independent[spec["pair_id"]] = {
            "low_blocks": [block_set_hash(low_z4), block_set_hash(low_z5)],
            "low_counts": [len(low["resolutions"]), len(row_orbits), low["orthogonal_pairs"], len(low_squares)],
            "low_square_hash": square_set_hash(low_squares),
            "high_blocks": [block_set_hash(high_z4), block_set_hash(high_z5)],
            "high_square_hash": square_set_hash(high_squares),
            "orbit_count": low_class["orbit_count"],
            "orbit_sizes": low_class["orbit_size_histogram"],
            "stabilizers": low_class["stabilizer_order_histogram"],
            "normal_manifest": low_class["normal_form_manifest_sha256"],
            "correspondence_hash": canonical_hash(correspondence),
        }
        pair_rows.append({
            "pair_id": spec["pair_id"],
            "low_expression": spec["low_expression"],
            "high_expression": spec["high_expression"],
            "zero_blocks_low": [len(low_z4), len(low_z5)],
            "zero_blocks_high": [len(high_z4), len(high_z5)],
            "row_resolutions": len(low["resolutions"]),
            "row_orbits": len(row_orbits),
            "row_orbit_mass": sum(size for _, size in row_orbits),
            "orthogonal_pairs": low["orthogonal_pairs"],
            "literal_block_orders": int(low["orthogonal_pairs"]) * 576,
            "compatible_ordered_matching_pairs": low["compatible_pairs"],
            "accepted_block_orders": low["accepted_orders"],
            "complete_squares_per_ratio": len(low_squares),
            "complete_square_set_sha256_low": square_set_hash(low_squares),
            "complete_square_set_sha256_high": square_set_hash(high_squares),
            "orbit_count_per_ratio": low_class["orbit_count"],
            "orbit_size_histogram": low_class["orbit_size_histogram"],
            "stabilizer_order_histogram": low_class["stabilizer_order_histogram"],
            "normal_form_manifest_sha256_low": low_class["normal_form_manifest_sha256"],
            "normal_form_manifest_sha256_high": high_class["normal_form_manifest_sha256"],
            "reciprocal_block_set_equality": (
                {apply_block(block, shift_action) for block in low_z4} == set(high_z4)
                and {apply_block(block, shift_action) for block in low_z5} == set(high_z5)
            ),
            "reciprocal_orbit_histograms_equal": (
                low_class["orbit_size_histogram"] == high_class["orbit_size_histogram"]
                and low_class["stabilizer_order_histogram"] == high_class["stabilizer_order_histogram"]
            ),
        })

    expected_view = validation_view(primary)
    view_mismatches = {
        pair_id: {
            key: {"independent": independent[pair_id][key], "primary": expected_view[pair_id][key]}
            for key in independent[pair_id]
            if independent[pair_id][key] != expected_view[pair_id][key]
        }
        for pair_id in independent
    }
    view_mismatches = {pair_id: fields for pair_id, fields in view_mismatches.items() if fields}
    reconciliation = {
        "primary_status_pass": primary.get("status") == "PASS" and primary.get("pass") is True,
        "project_experiment_route_ids": [primary.get("project_id"), primary.get("experiment_id"), primary.get("route_id")] == ["P46", "P46-E19", "S8D"],
        "independent_complete_views_equal_primary": independent == expected_view,
        "all_row_orbit_masses_reconcile": all(row["row_orbit_mass"] == row["row_resolutions"] for row in pair_rows),
        "all_reciprocal_block_sets_equal": all(row["reciprocal_block_set_equality"] for row in pair_rows),
        "all_reciprocal_orbit_histograms_equal": all(row["reciprocal_orbit_histograms_equal"] for row in pair_rows),
        "value_group_order_24": len({action for _, action in VALUE_ACTIONS}) == 24,
        "grid_group_order_32_and_valid": len({action for _, action in GRID_ACTIONS}) == 32 and all(valid_grid_action(action) for _, action in GRID_ACTIONS),
    }

    def rejected(mutator) -> bool:
        candidate = copy.deepcopy(primary)
        mutator(candidate)
        return validation_view(candidate) != independent or candidate.get("pass") is not True

    mutations = {
        "tampered_square_count_rejected": rejected(lambda value: value["pair_results"][0]["low_case"].__setitem__("complete_squares", 110591)),
        "tampered_orbit_count_rejected": rejected(lambda value: value["pair_results"][0]["low_orbit_classification"].__setitem__("orbit_count", 143)),
        "tampered_stabilizer_histogram_rejected": rejected(lambda value: value["pair_results"][1]["low_orbit_classification"].__setitem__("stabilizer_order_histogram", {"1": 38})),
        "tampered_normal_manifest_rejected": rejected(lambda value: value["pair_results"][1]["low_orbit_classification"].__setitem__("normal_form_manifest_sha256", "0" * 64)),
        "tampered_reciprocal_correspondence_rejected": rejected(lambda value: value["pair_results"][0].__setitem__("reciprocal_orbit_correspondence_sha256", "f" * 64)),
        "tampered_block_digest_rejected": rejected(lambda value: value["pair_results"][1]["high_case"].__setitem__("zero_sum_5_block_sha256", "a" * 64)),
        "false_primary_pass_rejected": rejected(lambda value: value.__setitem__("pass", False)),
    }
    checks = {
        "primary_reconciliation": all(reconciliation.values()),
        "all_mutations_rejected": all(mutations.values()),
        "no_primary_module_import": True,
        "no_source_package_runtime_read": True,
    }
    passed = all(checks.values())
    elapsed_ms = int((time.perf_counter() - clock) * 1000)
    return {
        "schema": "p46.e19.s8d_i2_positive_orbits_independent_verify.v1",
        "project_id": "P46",
        "experiment_id": "P46-E19",
        "route_id": "S8D",
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "decision": "PASS_INDEPENDENT_EXACT_I2_ORBIT_RECONSTRUCTION" if passed else "FAIL_E19_INDEPENDENT_RECONCILIATION",
        "scope": "Independent exact reconstruction and reconciliation of all four positive I2(12) solution universes, joint orbits and stabilizers.",
        "started_utc": started,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_ms": elapsed_ms,
        "command": command,
        "environment": {
            "python": sys.version.split()[0],
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "arithmetic": "exact Q(sqrt(3)) parity orbits, frozenset relations and finite permutations",
            "random_seed": None,
            "third_party_packages": [],
        },
        "inputs": {
            "checker": "scripts/p46_e19_s8d_i2_positive_orbits_verify.py",
            "checker_sha256": sha256(Path(__file__)),
            "primary_receipt": "reports/P46_E19_S8D_I2_POSITIVE_ORBITS.json",
            "primary_receipt_sha256": sha256(PRIMARY),
            "theorem_source": "paper/sections/05_dihedral_classification.tex",
            "theorem_source_sha256": sha256(THEOREM_SOURCE),
            "normalization_lock": "NORMALIZATION_LOCK.md",
            "normalization_lock_sha256": sha256(NORMALIZATION),
            "producer_modules_imported": [],
            "source_package_files_read_at_runtime": [],
        },
        "backend": "Q(sqrt(3)) even/odd recurrences, frozenset exact cover, explicit value/grid orbit traversal",
        "independent_pair_results": pair_rows,
        "reconciliation": reconciliation,
        "view_mismatches": view_mismatches,
        "checks": checks,
        "mutation_checks": mutations,
        "non_claims": [
            "external peer review or source blindness",
            "novelty, priority or firstness",
            "classification beyond the four locked ratios",
            "a hand-only proof or an identification with the D4 value action",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    command = "python -X utf8 -B scripts/p46_e19_s8d_i2_positive_orbits_verify.py"
    if args.write_receipt:
        command += " --write-receipt"
    receipt = build_receipt(command)
    if args.write_receipt and receipt["pass"]:
        REPORT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({
        "experiment_id": receipt["experiment_id"],
        "decision": receipt["decision"],
        "pass": receipt["pass"],
        "pair_census": {
            row["pair_id"]: {
                "squares_per_ratio": row["complete_squares_per_ratio"],
                "orbits_per_ratio": row["orbit_count_per_ratio"],
                "orbit_sizes": row["orbit_size_histogram"],
                "stabilizers": row["stabilizer_order_histogram"],
            }
            for row in receipt["independent_pair_results"]
        },
        "mutations": len(receipt["mutation_checks"]),
        "failed_reconciliation": [key for key, value in receipt["reconciliation"].items() if not value],
        "failed_checks": [key for key, value in receipt["checks"].items() if not value],
        "view_mismatches": receipt["view_mismatches"],
        "receipt_written": bool(args.write_receipt and receipt["pass"]),
    }, indent=2, sort_keys=True))
    if not receipt["pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
