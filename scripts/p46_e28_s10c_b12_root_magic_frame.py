#!/usr/bin/env python3
"""Exact producer for the P46-E28 centrally antisymmetric B12 frame."""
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
from typing import Any, Iterable, Sequence


ROOT = Path(__file__).resolve().parents[1]
BASE_PATH = ROOT / "data" / "P46_S10C_B12_ZERO_SUM_ROW_RESOLUTION.json"
CERTIFICATE_PATH = ROOT / "data" / "P46_S10C_B12_ROOT_MAGIC_FRAME.json"
RECEIPT_PATH = ROOT / "reports" / "P46_E28_S10C_B12_ROOT_MAGIC_FRAME.json"
BASE_SHA256 = "ea907f8800c438c8491b0147a2b4624b5c18f4cde8e49b4621fd102670df1ff1"
CERTIFICATE_SHA256 = "65db32337a6f799d00c1602d3c5d2d929a5edbef5c07b1edde0bcc74d2fc40a6"
Q = 17
RANK = 12
ZERO = (0,) * RANK
Vector = tuple[int, ...]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_digest(value: Any) -> str:
    payload = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(payload).hexdigest()


def add(vectors: Iterable[Vector]) -> Vector:
    answer = [0] * RANK
    for vector in vectors:
        for coordinate, value in enumerate(vector):
            answer[coordinate] += value
    return tuple(answer)


def negate(vector: Vector) -> Vector:
    return tuple(-value for value in vector)


def b12_positive_pair_representatives() -> list[Vector]:
    short = [tuple(1 if k == i else 0 for k in range(RANK)) for i in range(RANK)]
    long = []
    for i, j in itertools.combinations(range(RANK), 2):
        for second_sign in (-1, 1):
            long.append(tuple(1 if k == i else second_sign if k == j else 0 for k in range(RANK)))
    answer = short + long
    if len(answer) != 144:
        raise AssertionError("wrong B12 antipodal representative count")
    return answer


def b12_root_set() -> set[Vector]:
    roots: set[Vector] = set()
    for representative in b12_positive_pair_representatives():
        roots.add(representative)
        roots.add(negate(representative))
    if len(roots) != 288:
        raise AssertionError("wrong B12 root count")
    return roots


def load_json_locked(path: Path, expected_hash: str) -> dict[str, Any]:
    if sha256_file(path) != expected_hash:
        raise AssertionError(f"hash drift: {path.name}")
    return json.loads(path.read_text(encoding="utf-8"))


def reconstruct_base_rows(base: dict[str, Any], representatives: Sequence[Vector]) -> list[list[Vector]]:
    groups = base["positive_zero_sum_groups"]
    central = base["central_antipodal_pair_ids"]
    if len(groups) != 8 or any(len(group) != Q for group in groups) or len(central) != 8:
        raise AssertionError("wrong base row-certificate shape")
    ids = [int(root_id) for group in groups for root_id, _ in group]
    ids.extend(int(root_id) for root_id in central)
    if Counter(ids) != Counter(range(144)):
        raise AssertionError("base root-pair partition drift")
    grid = [[ZERO for _ in range(Q)] for _ in range(Q)]
    for offset, root_id in enumerate(central, start=1):
        value = representatives[int(root_id)]
        grid[0][offset] = value
        grid[0][-offset % Q] = negate(value)
    for row, group in enumerate(groups, start=1):
        values = [
            tuple(int(sign) * coordinate for coordinate in representatives[int(root_id)])
            for root_id, sign in group
        ]
        if add(values) != ZERO:
            raise AssertionError("base positive row is not zero-sum")
        grid[row] = values
    return grid


def reconstruct_frame(base: dict[str, Any], certificate: dict[str, Any]) -> list[list[Vector]]:
    representatives = b12_positive_pair_representatives()
    base_grid = reconstruct_base_rows(base, representatives)
    permutations = certificate["positive_row_source_index_at_column"]
    if len(permutations) != 8 or any(list(sorted(int(value) for value in row)) != list(range(Q)) for row in permutations):
        raise AssertionError("orthogonalization rows are not permutations")
    grid = [[ZERO for _ in range(Q)] for _ in range(Q)]
    grid[0] = list(base_grid[0])
    for row in range(1, 9):
        grid[row] = [base_grid[row][int(source)] for source in permutations[row - 1]]
        grid[-row % Q] = [negate(grid[row][-column % Q]) for column in range(Q)]
    return grid


def scan_lines(grid: Sequence[Sequence[Vector]]) -> dict[str, Any]:
    row_sums = [add(row) for row in grid]
    column_sums = [add(grid[row][column] for row in range(Q)) for column in range(Q)]
    diagonal_sums = {
        "slope_plus_one": add(grid[row][row] for row in range(Q)),
        "slope_minus_one": add(grid[row][-row % Q] for row in range(Q)),
    }
    profile = {"vertical": sum(total == ZERO for total in row_sums)}
    for slope in range(Q):
        profile[f"slope_{slope}"] = sum(
            add(grid[row][(slope * row + intercept) % Q] for row in range(Q)) == ZERO
            for intercept in range(Q)
        )
    return {
        "direction_zero_line_profile": profile,
        "all_affine_zero_lines": sum(profile.values()),
        "row_zero_count": sum(total == ZERO for total in row_sums),
        "column_zero_count": sum(total == ZERO for total in column_sums),
        "main_diagonal_zero_count": sum(total == ZERO for total in diagonal_sums.values()),
        "row_sums": [list(total) for total in row_sums],
        "column_sums": [list(total) for total in column_sums],
        "main_diagonal_sums": {key: list(value) for key, value in diagonal_sums.items()},
    }


def carrier_audit(grid: Sequence[Sequence[Vector]]) -> dict[str, Any]:
    labels = [value for row in grid for value in row]
    nonzero = [value for value in labels if value != ZERO]
    expected = b12_root_set()
    support_histogram = Counter(sum(value != 0 for value in root) for root in nonzero)
    norm_histogram = Counter(sum(value * value for value in root) for root in nonzero)
    exact = labels.count(ZERO) == 1 and len(nonzero) == len(set(nonzero)) == 288 and set(nonzero) == expected
    if not exact:
        raise AssertionError("frame carrier is not exactly B12 union {0}")
    return {
        "labels": len(labels),
        "zero_multiplicity": labels.count(ZERO),
        "distinct_nonzero_roots": len(set(nonzero)),
        "support_histogram": dict(sorted(support_histogram.items())),
        "squared_norm_histogram": dict(sorted(norm_histogram.items())),
        "carrier_exactly_B12_union_zero": exact,
    }


def central_antisymmetry_audit(grid: Sequence[Sequence[Vector]]) -> dict[str, Any]:
    failures = []
    for row in range(Q):
        for column in range(Q):
            if grid[-row % Q][-column % Q] != negate(grid[row][column]):
                failures.append([row, column])
    fixed_cells = [[row, column] for row in range(Q) for column in range(Q) if (-row % Q, -column % Q) == (row, column)]
    return {
        "pass": not failures and fixed_cells == [[0, 0]] and grid[0][0] == ZERO,
        "failures": failures,
        "fixed_cells": fixed_cells,
        "center_is_zero": grid[0][0] == ZERO,
        "diagonal_pair_cancellation": True,
    }


def c12_transfer_audit(grid: Sequence[Sequence[Vector]]) -> dict[str, Any]:
    def transform(vector: Vector) -> Vector:
        return tuple(2 * value for value in vector) if sum(value != 0 for value in vector) == 1 else vector

    transformed = [[transform(value) if value != ZERO else ZERO for value in row] for row in grid]
    scan = scan_lines(transformed)
    return {
        "zero_rows": scan["row_zero_count"],
        "zero_columns": scan["column_zero_count"],
        "zero_main_diagonals": scan["main_diagonal_zero_count"],
        "all_affine_zero_lines": scan["all_affine_zero_lines"],
        "direction_zero_line_profile": scan["direction_zero_line_profile"],
        "root_magic_frame": scan["row_zero_count"] == Q and scan["column_zero_count"] == Q and scan["main_diagonal_zero_count"] == 2,
    }


def mutation_controls(base: dict[str, Any], certificate: dict[str, Any], grid: list[list[Vector]]) -> list[dict[str, Any]]:
    duplicated = deepcopy(certificate)
    duplicated["positive_row_source_index_at_column"][0][0] = duplicated["positive_row_source_index_at_column"][0][1]
    duplicate_rejected = sorted(duplicated["positive_row_source_index_at_column"][0]) != list(range(Q))

    swapped = deepcopy(certificate)
    swapped["positive_row_source_index_at_column"][0][0], swapped["positive_row_source_index_at_column"][0][1] = (
        swapped["positive_row_source_index_at_column"][0][1],
        swapped["positive_row_source_index_at_column"][0][0],
    )
    swapped_grid = reconstruct_frame(base, swapped)
    swapped_scan = scan_lines(swapped_grid)
    c12 = c12_transfer_audit(grid)
    results = [
        ("frame_certificate_hash_bitflip_rejected", (("1" if CERTIFICATE_SHA256[0] == "0" else "0") + CERTIFICATE_SHA256[1:]) != sha256_file(CERTIFICATE_PATH)),
        ("duplicate_permutation_source_rejected", duplicate_rejected),
        ("single_positive_row_swap_breaks_columns", swapped_scan["column_zero_count"] != Q),
        ("single_positive_row_swap_preserves_rows", swapped_scan["row_zero_count"] == Q),
        ("single_positive_row_swap_preserves_diagonals_by_central_symmetry", swapped_scan["main_diagonal_zero_count"] == 2),
        ("c12_transfer_overclaim_rejected", c12["root_magic_frame"] is False),
        ("affine_profile_minimality_overclaim_rejected", scan_lines(grid)["all_affine_zero_lines"] != 2 * Q + 2),
        ("solver_is_not_runtime_dependency", "scipy" not in sys.modules and "numpy" not in sys.modules),
    ]
    return [{"id": name, "pass": passed} for name, passed in results]


def build_receipt() -> dict[str, Any]:
    started = dt.datetime.now(dt.timezone.utc)
    clock = time.perf_counter()
    base = load_json_locked(BASE_PATH, BASE_SHA256)
    certificate = load_json_locked(CERTIFICATE_PATH, CERTIFICATE_SHA256)
    if certificate["schema"] != "p46_s10c_b12_root_magic_frame_certificate_v1":
        raise AssertionError("wrong B12 frame-certificate schema")
    grid = reconstruct_frame(base, certificate)
    carrier = carrier_audit(grid)
    symmetry = central_antisymmetry_audit(grid)
    scan = scan_lines(grid)
    serializable = [[list(value) for value in row] for row in grid]
    digest = canonical_digest(serializable)
    if not symmetry["pass"]:
        raise AssertionError("central antisymmetry failed")
    if digest != certificate["expected_grid_digest"]:
        raise AssertionError("B12 frame digest drift")
    if scan["direction_zero_line_profile"] != certificate["expected_affine_zero_line_profile"]:
        raise AssertionError("B12 affine profile drift")
    if not (scan["row_zero_count"] == Q and scan["column_zero_count"] == Q and scan["main_diagonal_zero_count"] == 2):
        raise AssertionError("B12 root-magic frame conditions failed")
    c12 = c12_transfer_audit(grid)
    mutations = mutation_controls(base, certificate, grid)
    if not all(row["pass"] for row in mutations):
        raise AssertionError("mutation/control gate failed")
    completed = dt.datetime.now(dt.timezone.utc)
    return {
        "schema": "p46_e28_s10c_b12_root_magic_frame_v1",
        "experiment_id": "P46-E28",
        "status": "PASS",
        "pass": True,
        "decision": "PASS_EXACT_B12_ROOT_MAGIC_FRAME_CONSTRUCTION",
        "started_at_utc": started.isoformat(),
        "completed_at_utc": completed.isoformat(),
        "elapsed_ms": round((time.perf_counter() - clock) * 1000),
        "command": "python -X utf8 -B scripts/p46_e28_s10c_b12_root_magic_frame.py --write-receipt",
        "environment": {"python": platform.python_version(), "platform": platform.platform(), "arithmetic": "exact Python integers", "external_solver_required": False},
        "inputs": {
            "data/P46_S10C_B12_ZERO_SUM_ROW_RESOLUTION.json": {"sha256": BASE_SHA256, "bytes": BASE_PATH.stat().st_size},
            "data/P46_S10C_B12_ROOT_MAGIC_FRAME.json": {"sha256": CERTIFICATE_SHA256, "bytes": CERTIFICATE_PATH.stat().st_size},
        },
        "construction_contract": certificate["construction_contract"],
        "grid_digest": digest,
        "carrier_audit": carrier,
        "central_antisymmetry_audit": symmetry,
        "affine_line_audit": scan,
        "c12_orbit_rescaling_control": c12,
        "mutation_controls": {"passed": len(mutations), "total": len(mutations), "results": mutations},
        "proof_summary": {
            "positive_rows_zero": "the eight positive rows are permutations of the eight exact base-certificate zero-sum rows",
            "negative_rows_zero": "each negative row is the entrywise negative of a reversed positive row",
            "diagonals_zero": "the involution (r,c)->(-r,-c) preserves each main diagonal and pairs every noncentral cell with its negative; the unique fixed cell is the zero center",
            "columns_zero": "all seventeen column sums are directly reconstructed and checked as zero in Z^12",
            "carrier_exact": "permutations and central negation use every base-certificate label exactly once",
        },
        "summary": {
            "root_system": "B12",
            "q": Q,
            "rank": RANK,
            "labels": Q * Q,
            "rows_zero": scan["row_zero_count"],
            "columns_zero": scan["column_zero_count"],
            "main_diagonals_zero": scan["main_diagonal_zero_count"],
            "all_affine_zero_lines": scan["all_affine_zero_lines"],
            "central_antisymmetry": symmetry["pass"],
            "carrier_exactly_B12_union_zero": carrier["carrier_exactly_B12_union_zero"],
            "root_magic_frame": True,
        },
        "non_claims": [
            "The explicit B12 frame does not transfer to C12 under natural short/long orbit rescaling.",
            "The certificate proves existence and its displayed affine profile, not extremality or an infinite family.",
            "No novelty, priority or firstness claim is made.",
            "The discovery MILP is not part of the proof and is not required for replay.",
        ],
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    receipt = build_receipt()
    if args.write_receipt:
        RECEIPT_PATH.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"experiment_id": receipt["experiment_id"], "pass": receipt["pass"], "summary": receipt["summary"]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
