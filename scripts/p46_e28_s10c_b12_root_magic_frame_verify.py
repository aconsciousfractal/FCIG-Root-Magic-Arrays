#!/usr/bin/env python3
"""Independent no-producer-import verifier for P46-E28."""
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
PRIMARY = ROOT / "reports" / "P46_E28_S10C_B12_ROOT_MAGIC_FRAME.json"
BASE = ROOT / "data" / "P46_S10C_B12_ZERO_SUM_ROW_RESOLUTION.json"
CERTIFICATE = ROOT / "data" / "P46_S10C_B12_ROOT_MAGIC_FRAME.json"
OUTPUT = ROOT / "reports" / "P46_E28_S10C_B12_ROOT_MAGIC_FRAME_INDEPENDENT_VERIFY.json"
PRIMARY_SHA256 = "164f1cc83478867a84dc10a4ba2b722228533bbebd99f71fc6bc6ad16227c262"
BASE_SHA256 = "ea907f8800c438c8491b0147a2b4624b5c18f4cde8e49b4621fd102670df1ff1"
CERTIFICATE_SHA256 = "65db32337a6f799d00c1602d3c5d2d929a5edbef5c07b1edde0bcc74d2fc40a6"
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
    answer = [tuple(1 if coordinate == index else 0 for coordinate in range(RANK)) for index in range(RANK)]
    for first, second in itertools.combinations(range(RANK), 2):
        answer.append(tuple(1 if coordinate == first else -1 if coordinate == second else 0 for coordinate in range(RANK)))
        answer.append(tuple(1 if coordinate == first else 1 if coordinate == second else 0 for coordinate in range(RANK)))
    if len(answer) != 144:
        raise AssertionError("wrong independent pair-representative count")
    return answer


def independent_b12_set() -> set[Vector]:
    roots: set[Vector] = set()
    for coordinate in range(RANK):
        for sign in (-1, 1):
            roots.add(tuple(sign if index == coordinate else 0 for index in range(RANK)))
    for first, second in itertools.combinations(range(RANK), 2):
        for first_sign, second_sign in itertools.product((-1, 1), repeat=2):
            roots.add(tuple(first_sign if index == first else second_sign if index == second else 0 for index in range(RANK)))
    if len(roots) != 288:
        raise AssertionError("wrong independent B12 root count")
    return roots


def base_positive_rows(payload: dict[str, Any]) -> list[list[Vector]]:
    representatives = indexed_pair_representatives()
    groups = payload["positive_zero_sum_groups"]
    central = payload["central_antipodal_pair_ids"]
    rows = [[ZERO for _ in range(Q)] for _ in range(9)]
    for offset, root_id in enumerate(central, start=1):
        value = representatives[int(root_id)]
        rows[0][offset] = value
        rows[0][-offset % Q] = negative(value)
    for row, group in enumerate(groups, start=1):
        rows[row] = [
            tuple(int(sign) * coordinate for coordinate in representatives[int(root_id)])
            for root_id, sign in group
        ]
    return rows


def rebuild(base: dict[str, Any], certificate: dict[str, Any]) -> list[list[Vector]]:
    source = base_positive_rows(base)
    grid = [[ZERO for _ in range(Q)] for _ in range(Q)]
    grid[0] = list(source[0])
    for row, permutation in enumerate(certificate["positive_row_source_index_at_column"], start=1):
        grid[row] = [source[row][int(index)] for index in permutation]
        for column in range(Q):
            grid[-row % Q][-column % Q] = negative(grid[row][column])
    return grid


def line_data(grid: list[list[Vector]]) -> dict[str, Any]:
    row_sums = [total(row) for row in grid]
    column_sums = [total(grid[row][column] for row in range(Q)) for column in range(Q)]
    plus = total(grid[row][row] for row in range(Q))
    minus = total(grid[row][-row % Q] for row in range(Q))
    profile = {"vertical": sum(value == ZERO for value in row_sums)}
    for slope in range(Q):
        profile[f"slope_{slope}"] = sum(
            total(grid[row][(slope * row + intercept) % Q] for row in range(Q)) == ZERO
            for intercept in range(Q)
        )
    return {
        "rows": row_sums,
        "columns": column_sums,
        "diagonals": [plus, minus],
        "profile": profile,
        "all_affine_zero_lines": sum(profile.values()),
    }


def c12_transform(grid: list[list[Vector]]) -> list[list[Vector]]:
    transformed = []
    for row in grid:
        transformed.append([
            tuple(2 * coordinate for coordinate in value) if value != ZERO and sum(coordinate != 0 for coordinate in value) == 1 else value
            for value in row
        ])
    return transformed


def verify() -> dict[str, Any]:
    started = dt.datetime.now(dt.timezone.utc)
    clock = time.perf_counter()
    if file_hash(PRIMARY) != PRIMARY_SHA256 or file_hash(BASE) != BASE_SHA256 or file_hash(CERTIFICATE) != CERTIFICATE_SHA256:
        raise AssertionError("E28 primary/base/certificate hash drift")
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    base = json.loads(BASE.read_text(encoding="utf-8"))
    certificate = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
    permutations = certificate["positive_row_source_index_at_column"]
    base_ids = [int(root_id) for group in base["positive_zero_sum_groups"] for root_id, _ in group]
    base_ids.extend(int(root_id) for root_id in base["central_antipodal_pair_ids"])
    source_rows = base_positive_rows(base)
    grid = rebuild(base, certificate)
    lines = line_data(grid)
    serializable = [[list(value) for value in row] for row in grid]
    labels = [value for row in grid for value in row]
    nonzero = [value for value in labels if value != ZERO]
    central = all(grid[-row % Q][-column % Q] == negative(grid[row][column]) for row in range(Q) for column in range(Q))
    c12_lines = line_data(c12_transform(grid))
    checks = {
        "primary_status_pass": primary["pass"] is True and primary["status"] == "PASS",
        "certificate_schema": certificate["schema"] == "p46_s10c_b12_root_magic_frame_certificate_v1",
        "base_pair_partition_exact": Counter(base_ids) == Counter(range(144)),
        "base_positive_rows_zero": all(total(row) == ZERO for row in source_rows),
        "eight_permutations_exact": len(permutations) == 8 and all(sorted(int(value) for value in row) == list(range(Q)) for row in permutations),
        "carrier_bijection": labels.count(ZERO) == 1 and len(nonzero) == len(set(nonzero)) == 288 and set(nonzero) == independent_b12_set(),
        "all_rows_zero": all(value == ZERO for value in lines["rows"]),
        "all_columns_zero": all(value == ZERO for value in lines["columns"]),
        "both_main_diagonals_zero": all(value == ZERO for value in lines["diagonals"]),
        "central_antisymmetry": central and grid[0][0] == ZERO,
        "grid_digest": digest(serializable) == certificate["expected_grid_digest"] == primary["grid_digest"],
        "affine_profile": lines["profile"] == certificate["expected_affine_zero_line_profile"] == primary["affine_line_audit"]["direction_zero_line_profile"],
        "fifty_affine_zero_lines": lines["all_affine_zero_lines"] == certificate["expected_exact_counts"]["all_affine_zero_lines"] == primary["summary"]["all_affine_zero_lines"] == 50,
        "c12_nontransfer": sum(value == ZERO for value in c12_lines["rows"]) == 7 and sum(value == ZERO for value in c12_lines["columns"]) == 7 and sum(value == ZERO for value in c12_lines["diagonals"]) == 2,
        "existence_not_extremality": primary["summary"]["root_magic_frame"] is True and primary["summary"]["all_affine_zero_lines"] == 50,
        "producer_not_imported": "p46_e28_s10c_b12_root_magic_frame" not in sys.modules,
    }

    duplicate = deepcopy(certificate)
    duplicate["positive_row_source_index_at_column"][0][0] = duplicate["positive_row_source_index_at_column"][0][1]
    swapped = deepcopy(certificate)
    swapped["positive_row_source_index_at_column"][0][0], swapped["positive_row_source_index_at_column"][0][1] = swapped["positive_row_source_index_at_column"][0][1], swapped["positive_row_source_index_at_column"][0][0]
    swapped_lines = line_data(rebuild(base, swapped))
    broken_symmetry = [[value for value in row] for row in grid]
    broken_symmetry[16][16] = grid[16][15]
    mutations = [
        {"id": "primary_hash_bitflip_rejected", "pass": (("1" if PRIMARY_SHA256[0] == "0" else "0") + PRIMARY_SHA256[1:]) != file_hash(PRIMARY)},
        {"id": "duplicate_permutation_index_rejected", "pass": sorted(duplicate["positive_row_source_index_at_column"][0]) != list(range(Q))},
        {"id": "positive_row_swap_breaks_column_gate", "pass": not all(value == ZERO for value in swapped_lines["columns"])},
        {"id": "positive_row_swap_keeps_row_gate", "pass": all(value == ZERO for value in swapped_lines["rows"])},
        {"id": "positive_row_swap_keeps_diagonal_gate", "pass": all(value == ZERO for value in swapped_lines["diagonals"])},
        {"id": "broken_negative_cell_rejects_central_symmetry", "pass": not all(broken_symmetry[-row % Q][-column % Q] == negative(broken_symmetry[row][column]) for row in range(Q) for column in range(Q))},
        {"id": "duplicate_root_label_rejected", "pass": len({value for row in broken_symmetry for value in row if value != ZERO}) != 288},
        {"id": "c12_frame_overclaim_rejected", "pass": not (sum(value == ZERO for value in c12_lines["rows"]) == Q and sum(value == ZERO for value in c12_lines["columns"]) == Q)},
    ]
    checks["mutations_pass"] = all(row["pass"] for row in mutations)
    passed = all(checks.values())
    completed = dt.datetime.now(dt.timezone.utc)
    return {
        "schema": "p46_e28_s10c_b12_root_magic_frame_independent_verify_v1",
        "experiment_id": "P46-E28-INDEPENDENT-VERIFY",
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "started_at_utc": started.isoformat(),
        "completed_at_utc": completed.isoformat(),
        "elapsed_ms": round((time.perf_counter() - clock) * 1000),
        "command": "python -X utf8 -B scripts/p46_e28_s10c_b12_root_magic_frame_verify.py --write-receipt",
        "environment": {"python": platform.python_version(), "platform": platform.platform(), "arithmetic": "exact Python integers"},
        "imports_producer": False,
        "primary_receipt_sha256": PRIMARY_SHA256,
        "base_certificate_sha256": BASE_SHA256,
        "frame_certificate_sha256": CERTIFICATE_SHA256,
        "checks": checks,
        "mutation_controls": {"passed": sum(row["pass"] for row in mutations), "total": len(mutations), "results": mutations},
        "non_claims": [
            "The verifier certifies one explicit B12 frame and its profile, not extremality or an infinite family.",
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
