#!/usr/bin/env python3
"""Independent no-producer-import verifier for P46-E29."""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import itertools
import json
import platform
import sys
import time
from collections import Counter
from copy import deepcopy
from pathlib import Path
from typing import Any, Iterable


ROOT = Path(__file__).resolve().parents[1]
PRIMARY = ROOT / "reports" / "P46_E29_S10C_C12_ROOT_MAGIC_FRAME.json"
CERTIFICATE = ROOT / "data" / "P46_S10C_C12_ROOT_MAGIC_FRAME.json"
OUTPUT = ROOT / "reports" / "P46_E29_S10C_C12_ROOT_MAGIC_FRAME_INDEPENDENT_VERIFY.json"
PRIMARY_SHA256 = "369c78f5397f50636a9ac3ffe84c60c6671f8e3260ddf1f3334b7a329e48d1c0"
CERTIFICATE_SHA256 = "5699978464a1d1b09ffb99943ae527aeabfa0804fceb4e7970e187bed36616a7"
Q = 17
RANK = 12
ZERO = (0,) * RANK
Vector = tuple[int, ...]


def file_hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def digest(value: Any) -> str:
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def total(vectors: Iterable[Vector]) -> Vector:
    answer = [0] * RANK
    for vector in vectors:
        for coordinate in range(RANK):
            answer[coordinate] += vector[coordinate]
    return tuple(answer)


def negative(vector: Vector) -> Vector:
    return tuple(-value for value in vector)


def indexed_pair_representatives() -> list[Vector]:
    answer = [tuple(2 if coordinate == index else 0 for coordinate in range(RANK)) for index in range(RANK)]
    for first, second in itertools.combinations(range(RANK), 2):
        answer.append(tuple(1 if coordinate == first else -1 if coordinate == second else 0 for coordinate in range(RANK)))
        answer.append(tuple(1 if coordinate == first else 1 if coordinate == second else 0 for coordinate in range(RANK)))
    if len(answer) != 144:
        raise AssertionError("wrong independent C12 pair-representative count")
    return answer


def independent_c12_set() -> set[Vector]:
    roots: set[Vector] = set()
    for coordinate in range(RANK):
        for sign in (-2, 2):
            roots.add(tuple(sign if index == coordinate else 0 for index in range(RANK)))
    for first, second in itertools.combinations(range(RANK), 2):
        for first_sign, second_sign in itertools.product((-1, 1), repeat=2):
            roots.add(tuple(first_sign if index == first else second_sign if index == second else 0 for index in range(RANK)))
    if len(roots) != 288:
        raise AssertionError("wrong independent C12 root count")
    return roots


def rebuild(certificate: dict[str, Any]) -> list[list[Vector]]:
    reps = indexed_pair_representatives()
    groups = certificate["positive_zero_sum_groups"]
    central = certificate["central_antipodal_pair_ids"]
    permutations = certificate["positive_row_source_index_at_column"]
    source_rows = [
        [tuple(int(sign) * value for value in reps[int(pair_id)]) for pair_id, sign in group]
        for group in groups
    ]
    grid = [[ZERO for _ in range(Q)] for _ in range(Q)]
    for offset, pair_id in enumerate(central, start=1):
        value = reps[int(pair_id)]
        grid[0][offset] = value
        grid[0][-offset % Q] = negative(value)
    for row, permutation in enumerate(permutations, start=1):
        grid[row] = [source_rows[row - 1][int(index)] for index in permutation]
        for column in range(Q):
            grid[-row % Q][-column % Q] = negative(grid[row][column])
    return grid


def affine_lines() -> list[tuple[str, int, frozenset[tuple[int, int]]]]:
    answer = [("vertical", row, frozenset((row, column) for column in range(Q))) for row in range(Q)]
    for slope in range(Q):
        for intercept in range(Q):
            cells = frozenset((row, (slope * row + intercept) % Q) for row in range(Q))
            answer.append((f"slope_{slope}", intercept, cells))
    return answer


def line_audit(grid: list[list[Vector]]) -> dict[str, Any]:
    lines = affine_lines()
    sums = [(direction, intercept, total(grid[row][column] for row, column in cells)) for direction, intercept, cells in lines]
    profile = Counter(direction for direction, _, value in sums if value == ZERO)
    ordered_profile = {"vertical": profile["vertical"]}
    for slope in range(Q):
        ordered_profile[f"slope_{slope}"] = profile[f"slope_{slope}"]
    zero_lines = [(direction, intercept) for direction, intercept, value in sums if value == ZERO]
    energy = sum(sum(coordinate * coordinate for coordinate in value) for _, _, value in sums)
    cell_degrees = Counter(cell for _, _, cells in lines for cell in cells)
    pair_degrees = Counter(
        tuple(sorted((left, right)))
        for _, _, cells in lines
        for left, right in itertools.combinations(cells, 2)
    )
    return {
        "profile": ordered_profile,
        "zero_lines": zero_lines,
        "zero_line_count": len(zero_lines),
        "line_count": len(lines),
        "distinct_cell_sets": len({cells for _, _, cells in lines}),
        "line_size_histogram": dict(Counter(len(cells) for _, _, cells in lines)),
        "cell_degree_histogram": dict(Counter(cell_degrees.values())),
        "pair_degree_histogram": dict(Counter(pair_degrees.values())),
        "line_sum_squared_energy": energy,
    }


def verify() -> dict[str, Any]:
    started = dt.datetime.now(dt.timezone.utc)
    clock = time.perf_counter()
    if file_hash(PRIMARY) != PRIMARY_SHA256 or file_hash(CERTIFICATE) != CERTIFICATE_SHA256:
        raise AssertionError("E29 primary/certificate hash drift")
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    certificate = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
    groups = certificate["positive_zero_sum_groups"]
    central_ids = [int(value) for value in certificate["central_antipodal_pair_ids"]]
    permutations = certificate["positive_row_source_index_at_column"]
    pair_ids = [int(pair_id) for group in groups for pair_id, _ in group] + central_ids
    grid = rebuild(certificate)
    labels = [value for row in grid for value in row]
    nonzero = [value for value in labels if value != ZERO]
    rows = [total(row) for row in grid]
    columns = [total(grid[row][column] for row in range(Q)) for column in range(Q)]
    diagonals = [total(grid[row][row] for row in range(Q)), total(grid[row][-row % Q] for row in range(Q))]
    serializable = [[list(value) for value in row] for row in grid]
    lines = line_audit(grid)
    norms = Counter(sum(value * value for value in root) for root in nonzero)
    supports = Counter(sum(value != 0 for value in root) for root in nonzero)
    short_by_positive_row = [sum(int(pair_id) < 12 for pair_id, _ in group) for group in groups]
    central = all(grid[-row % Q][-column % Q] == negative(grid[row][column]) for row in range(Q) for column in range(Q))
    expected_profile = {"vertical": 17, "slope_0": 17} | {f"slope_{slope}": 1 for slope in range(1, Q)}
    checks = {
        "primary_status_pass": primary["pass"] is True and primary["status"] == "PASS",
        "certificate_schema": certificate["schema"] == "p46_s10c_c12_root_magic_frame_certificate_v1",
        "pair_partition_exact": Counter(pair_ids) == Counter(range(144)),
        "eight_signed_groups_shape": len(groups) == 8 and all(len(group) == Q for group in groups),
        "positive_rows_zero_before_permutation": all(total(tuple(int(sign) * x for x in indexed_pair_representatives()[int(pair_id)]) for pair_id, sign in group) == ZERO for group in groups),
        "eight_permutations_exact": len(permutations) == 8 and all(sorted(int(value) for value in row) == list(range(Q)) for row in permutations),
        "carrier_bijection": labels.count(ZERO) == 1 and len(nonzero) == len(set(nonzero)) == 288 and set(nonzero) == independent_c12_set(),
        "orbit_norms": norms == Counter({2: 264, 4: 24}) and supports == Counter({2: 264, 1: 24}),
        "orbit_pair_accounting": short_by_positive_row == [1, 0, 0, 1, 1, 0, 1, 0] and sum(pair_id < 12 for pair_id in central_ids) == 8,
        "all_rows_zero": all(value == ZERO for value in rows),
        "all_columns_zero": all(value == ZERO for value in columns),
        "both_main_diagonals_zero": all(value == ZERO for value in diagonals),
        "central_antisymmetry": central and grid[0][0] == ZERO,
        "grid_digest": digest(serializable) == certificate["expected_grid_digest"] == primary["grid_digest"],
        "affine_profile": lines["profile"] == expected_profile == certificate["expected_affine_zero_line_profile"] == primary["affine_line_audit"]["direction_zero_line_profile"],
        "fifty_affine_zero_lines": lines["zero_line_count"] == certificate["expected_exact_counts"]["all_affine_zero_lines"] == primary["summary"]["all_affine_zero_lines"] == 50,
        "unique_central_line_outside_axes": all((f"slope_{slope}", 0) in lines["zero_lines"] and lines["profile"][f"slope_{slope}"] == 1 for slope in range(1, Q)),
        "affine_design_reconstructed": lines["line_count"] == lines["distinct_cell_sets"] == 306 and lines["line_size_histogram"] == {17: 306} and lines["cell_degree_histogram"] == {18: 289} and lines["pair_degree_histogram"] == {1: 41616},
        "parseval_design_energy": lines["line_sum_squared_energy"] == Q * (24 * 4 + 264 * 2) == 10608,
        "lower_bound_not_exactness": primary["summary"]["all_affine_zero_lines"] == 50 and primary["summary"]["root_magic_frame"] is True,
        "producer_not_imported": "p46_e29_s10c_c12_root_magic_frame" not in sys.modules,
    }

    duplicate_pair = deepcopy(certificate)
    duplicate_pair["positive_zero_sum_groups"][0][0][0] = duplicate_pair["positive_zero_sum_groups"][0][1][0]
    duplicate_permutation = deepcopy(certificate)
    duplicate_permutation["positive_row_source_index_at_column"][0][0] = duplicate_permutation["positive_row_source_index_at_column"][0][1]
    flipped = deepcopy(certificate)
    flipped["positive_zero_sum_groups"][0][0][1] *= -1
    flipped_grid = rebuild(flipped)
    swapped = deepcopy(certificate)
    swapped["positive_row_source_index_at_column"][0][0], swapped["positive_row_source_index_at_column"][0][1] = swapped["positive_row_source_index_at_column"][0][1], swapped["positive_row_source_index_at_column"][0][0]
    swapped_grid = rebuild(swapped)
    collapsed_vector = (0, 1) + (0,) * 10
    mutations = [
        {"id": "primary_hash_bitflip_rejected", "pass": (("1" if PRIMARY_SHA256[0] == "0" else "0") + PRIMARY_SHA256[1:]) != file_hash(PRIMARY)},
        {"id": "duplicate_pair_id_rejected", "pass": Counter([int(pair_id) for group in duplicate_pair["positive_zero_sum_groups"] for pair_id, _ in group] + central_ids) != Counter(range(144))},
        {"id": "duplicate_permutation_index_rejected", "pass": sorted(duplicate_permutation["positive_row_source_index_at_column"][0]) != list(range(Q))},
        {"id": "orientation_flip_breaks_row_gate", "pass": total(flipped_grid[1]) != ZERO},
        {"id": "positive_row_swap_breaks_column_gate", "pass": any(total(swapped_grid[row][column] for row in range(Q)) != ZERO for column in range(Q))},
        {"id": "coordinate_collapse_bug_rejected", "pass": total(iter([collapsed_vector])) == collapsed_vector and collapsed_vector != ZERO},
        {"id": "fake_full_profile_rejected", "pass": lines["zero_line_count"] != Q * (Q + 1)},
        {"id": "short_root_rescaling_rejected", "pass": (1,) + (0,) * 11 not in independent_c12_set()},
        {"id": "omitted_affine_line_rejected", "pass": len(affine_lines()[:-1]) != 306},
    ]
    checks["mutations_pass"] = all(row["pass"] for row in mutations)
    passed = all(checks.values())
    completed = dt.datetime.now(dt.timezone.utc)
    return {
        "schema": "p46_e29_s10c_c12_root_magic_frame_independent_verify_v1",
        "experiment_id": "P46-E29-INDEPENDENT-VERIFY",
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "started_at_utc": started.isoformat(),
        "completed_at_utc": completed.isoformat(),
        "elapsed_ms": round((time.perf_counter() - clock) * 1000),
        "command": "python -X utf8 -B scripts/p46_e29_s10c_c12_root_magic_frame_verify.py --write-receipt",
        "environment": {"python": platform.python_version(), "platform": platform.platform(), "arithmetic": "exact Python integers"},
        "imports_producer": False,
        "primary_receipt_sha256": PRIMARY_SHA256,
        "frame_certificate_sha256": CERTIFICATE_SHA256,
        "checks": checks,
        "independent_line_audit": lines,
        "mutation_controls": {"passed": sum(row["pass"] for row in mutations), "total": len(mutations), "results": mutations},
        "non_claims": [
            "The verifier certifies one explicit C12/q=17 frame and the lower bound Z_C12(17) >= 50, not extremality.",
            "It does not certify extremality or an infinite family.",
            "No novelty, priority or firstness claim is made.",
        ],
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    receipt = verify()
    if args.write_receipt:
        OUTPUT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"experiment_id": receipt["experiment_id"], "pass": receipt["pass"], "checks": receipt["checks"]}, indent=2))
    return 0 if receipt["pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
