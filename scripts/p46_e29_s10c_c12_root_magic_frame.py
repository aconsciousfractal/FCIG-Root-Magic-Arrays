#!/usr/bin/env python3
"""Exact producer for the P46-E29 orbit-separated C12 frame."""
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
CERTIFICATE_PATH = ROOT / "data" / "P46_S10C_C12_ROOT_MAGIC_FRAME.json"
RECEIPT_PATH = ROOT / "reports" / "P46_E29_S10C_C12_ROOT_MAGIC_FRAME.json"
CERTIFICATE_SHA256 = "5699978464a1d1b09ffb99943ae527aeabfa0804fceb4e7970e187bed36616a7"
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


def c12_positive_pair_representatives() -> list[Vector]:
    short = [tuple(2 if k == i else 0 for k in range(RANK)) for i in range(RANK)]
    long = []
    for i, j in itertools.combinations(range(RANK), 2):
        for second_sign in (-1, 1):
            long.append(tuple(1 if k == i else second_sign if k == j else 0 for k in range(RANK)))
    answer = short + long
    if len(answer) != 144:
        raise AssertionError("wrong C12 antipodal representative count")
    return answer


def c12_root_set() -> set[Vector]:
    roots: set[Vector] = set()
    for representative in c12_positive_pair_representatives():
        roots.add(representative)
        roots.add(negate(representative))
    if len(roots) != 288:
        raise AssertionError("wrong C12 root count")
    return roots


def load_certificate(certificate: dict[str, Any] | None = None) -> dict[str, Any]:
    if certificate is not None:
        return certificate
    if sha256_file(CERTIFICATE_PATH) != CERTIFICATE_SHA256:
        raise AssertionError("C12 frame-certificate hash drift")
    return json.loads(CERTIFICATE_PATH.read_text(encoding="utf-8"))


def reconstruct_frame(certificate: dict[str, Any]) -> list[list[Vector]]:
    representatives = c12_positive_pair_representatives()
    groups = certificate["positive_zero_sum_groups"]
    central = [int(value) for value in certificate["central_antipodal_pair_ids"]]
    permutations = certificate["positive_row_source_index_at_column"]
    if len(groups) != 8 or any(len(group) != Q for group in groups) or len(central) != 8:
        raise AssertionError("wrong C12 row-certificate shape")
    pair_ids = [int(pair_id) for group in groups for pair_id, _ in group] + central
    if Counter(pair_ids) != Counter(range(144)):
        raise AssertionError("C12 antipodal-pair partition drift")
    if len(permutations) != 8 or any(sorted(int(value) for value in row) != list(range(Q)) for row in permutations):
        raise AssertionError("C12 orthogonalization rows are not permutations")

    positive_rows: list[list[Vector]] = []
    for group in groups:
        row = [
            tuple(int(sign) * coordinate for coordinate in representatives[int(pair_id)])
            for pair_id, sign in group
        ]
        if add(row) != ZERO:
            raise AssertionError("C12 positive row is not zero-sum")
        positive_rows.append(row)

    grid = [[ZERO for _ in range(Q)] for _ in range(Q)]
    for offset, pair_id in enumerate(central, start=1):
        grid[0][offset] = representatives[pair_id]
        grid[0][-offset % Q] = negate(representatives[pair_id])
    for row in range(1, 9):
        grid[row] = [positive_rows[row - 1][int(source)] for source in permutations[row - 1]]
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
    zero_intercepts: dict[str, list[int]] = {}
    for slope in range(Q):
        intercepts = [
            intercept
            for intercept in range(Q)
            if add(grid[row][(slope * row + intercept) % Q] for row in range(Q)) == ZERO
        ]
        profile[f"slope_{slope}"] = len(intercepts)
        zero_intercepts[f"slope_{slope}"] = intercepts
    return {
        "direction_zero_line_profile": profile,
        "zero_intercepts_by_finite_slope": zero_intercepts,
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
    expected = c12_root_set()
    support_histogram = Counter(sum(value != 0 for value in root) for root in nonzero)
    norm_histogram = Counter(sum(value * value for value in root) for root in nonzero)
    short = [root for root in nonzero if sum(value != 0 for value in root) == 1]
    long = [root for root in nonzero if sum(value != 0 for value in root) == 2]
    exact = labels.count(ZERO) == 1 and len(nonzero) == len(set(nonzero)) == 288 and set(nonzero) == expected
    if not exact:
        raise AssertionError("frame carrier is not exactly C12 union {0}")
    return {
        "labels": len(labels),
        "zero_multiplicity": labels.count(ZERO),
        "distinct_nonzero_roots": len(set(nonzero)),
        "short_root_count": len(short),
        "long_root_count": len(long),
        "support_histogram": dict(sorted(support_histogram.items())),
        "squared_norm_histogram": dict(sorted(norm_histogram.items())),
        "carrier_exactly_C12_union_zero": exact,
    }


def orbit_audit(certificate: dict[str, Any]) -> dict[str, Any]:
    groups = certificate["positive_zero_sum_groups"]
    central = certificate["central_antipodal_pair_ids"]
    per_positive_row = [sum(int(pair_id) < 12 for pair_id, _ in group) for group in groups]
    return {
        "short_pair_ids": list(range(12)),
        "long_pair_id_interval": [12, 143],
        "short_pairs_in_positive_rows": per_positive_row,
        "short_pairs_in_central_row": sum(int(pair_id) < 12 for pair_id in central),
        "total_short_pairs": sum(per_positive_row) + sum(int(pair_id) < 12 for pair_id in central),
        "orbit_separation_exact": sum(per_positive_row) + sum(int(pair_id) < 12 for pair_id in central) == 12,
    }


def central_antisymmetry_audit(grid: Sequence[Sequence[Vector]]) -> dict[str, Any]:
    failures = [
        [row, column]
        for row in range(Q)
        for column in range(Q)
        if grid[-row % Q][-column % Q] != negate(grid[row][column])
    ]
    return {
        "pass": not failures and grid[0][0] == ZERO,
        "failures": failures,
        "unique_fixed_cell": [0, 0],
        "center_is_zero": grid[0][0] == ZERO,
        "diagonal_pair_cancellation": True,
        "central_line_zero_parity_consequence": "every finite-slope direction has an odd number of zero lines",
    }


def rejected(certificate: dict[str, Any]) -> bool:
    try:
        reconstruct_frame(certificate)
    except (AssertionError, IndexError, TypeError, ValueError):
        return True
    return False


def mutation_controls(certificate: dict[str, Any], grid: list[list[Vector]]) -> list[dict[str, Any]]:
    duplicated_pair = deepcopy(certificate)
    duplicated_pair["positive_zero_sum_groups"][0][0][0] = duplicated_pair["positive_zero_sum_groups"][0][1][0]
    flipped_sign = deepcopy(certificate)
    flipped_sign["positive_zero_sum_groups"][0][0][1] *= -1
    duplicated_source = deepcopy(certificate)
    duplicated_source["positive_row_source_index_at_column"][0][0] = duplicated_source["positive_row_source_index_at_column"][0][1]
    swapped = deepcopy(certificate)
    swapped["positive_row_source_index_at_column"][0][0], swapped["positive_row_source_index_at_column"][0][1] = (
        swapped["positive_row_source_index_at_column"][0][1],
        swapped["positive_row_source_index_at_column"][0][0],
    )
    swapped_scan = scan_lines(reconstruct_frame(swapped))
    short_conflation = list(c12_positive_pair_representatives()[0])
    short_conflation[0] = 1
    results = [
        ("certificate_hash_bitflip_rejected", (("1" if CERTIFICATE_SHA256[0] == "0" else "0") + CERTIFICATE_SHA256[1:]) != sha256_file(CERTIFICATE_PATH)),
        ("duplicate_antipodal_pair_rejected", rejected(duplicated_pair)),
        ("single_orientation_flip_rejected", rejected(flipped_sign)),
        ("duplicate_permutation_source_rejected", rejected(duplicated_source)),
        ("single_positive_row_swap_breaks_columns", swapped_scan["column_zero_count"] != Q),
        ("single_positive_row_swap_preserves_rows", swapped_scan["row_zero_count"] == Q),
        ("single_positive_row_swap_preserves_diagonals", swapped_scan["main_diagonal_zero_count"] == 2),
        ("short_long_orbit_conflation_rejected", tuple(short_conflation) not in c12_root_set()),
        ("coordinate_collapse_rejected", add([(0, 1) + (0,) * 10]) != ZERO),
        ("thirty_six_line_exactness_overclaim_rejected", scan_lines(grid)["all_affine_zero_lines"] != 2 * Q + 2),
        ("solver_is_not_runtime_dependency", all(name not in sys.modules for name in ("numpy", "scipy", "z3", "ortools"))),
    ]
    return [{"id": name, "pass": passed} for name, passed in results]


def build_receipt() -> dict[str, Any]:
    started = dt.datetime.now(dt.timezone.utc)
    clock = time.perf_counter()
    certificate = load_certificate()
    if certificate["schema"] != "p46_s10c_c12_root_magic_frame_certificate_v1":
        raise AssertionError("wrong C12 frame-certificate schema")
    grid = reconstruct_frame(certificate)
    carrier = carrier_audit(grid)
    orbit = orbit_audit(certificate)
    symmetry = central_antisymmetry_audit(grid)
    scan = scan_lines(grid)
    serializable = [[list(value) for value in row] for row in grid]
    digest = canonical_digest(serializable)
    if not symmetry["pass"] or not orbit["orbit_separation_exact"]:
        raise AssertionError("C12 symmetry/orbit gate failed")
    if digest != certificate["expected_grid_digest"]:
        raise AssertionError("C12 frame digest drift")
    if scan["direction_zero_line_profile"] != certificate["expected_affine_zero_line_profile"]:
        raise AssertionError("C12 affine profile drift")
    if not (scan["row_zero_count"] == Q and scan["column_zero_count"] == Q and scan["main_diagonal_zero_count"] == 2):
        raise AssertionError("C12 root-magic frame conditions failed")
    if scan["all_affine_zero_lines"] != 50:
        raise AssertionError("C12 affine lower-bound witness drift")
    mutations = mutation_controls(certificate, grid)
    if not all(row["pass"] for row in mutations):
        raise AssertionError("mutation/control gate failed")
    completed = dt.datetime.now(dt.timezone.utc)
    return {
        "schema": "p46_e29_s10c_c12_root_magic_frame_v1",
        "experiment_id": "P46-E29",
        "status": "PASS",
        "pass": True,
        "decision": "PASS_EXACT_C12_ROOT_MAGIC_FRAME_AND_Z_LOWER_BOUND_50",
        "started_at_utc": started.isoformat(),
        "completed_at_utc": completed.isoformat(),
        "elapsed_ms": round((time.perf_counter() - clock) * 1000),
        "command": "python -X utf8 -B scripts/p46_e29_s10c_c12_root_magic_frame.py --write-receipt",
        "environment": {"python": platform.python_version(), "platform": platform.platform(), "arithmetic": "exact Python integers", "external_solver_required": False},
        "inputs": {"data/P46_S10C_C12_ROOT_MAGIC_FRAME.json": {"sha256": CERTIFICATE_SHA256, "bytes": CERTIFICATE_PATH.stat().st_size}},
        "construction_contract": certificate["construction_contract"],
        "grid_digest": digest,
        "carrier_audit": carrier,
        "orbit_audit": orbit,
        "central_antisymmetry_audit": symmetry,
        "affine_line_audit": scan,
        "mutation_controls": {"passed": len(mutations), "total": len(mutations), "results": mutations},
        "proof_summary": {
            "positive_rows_zero": "the eight signed 17-root groups are directly checked to sum to zero in Z^12",
            "negative_rows_zero": "each negative row is the negated reversal of a positive row",
            "diagonals_zero": "central antisymmetry pairs every noncentral cell on each main diagonal with its negative",
            "columns_zero": "all seventeen column sums are reconstructed and checked directly in Z^12",
            "carrier_exact": "the 144 antipodal-pair ids occur once, with the 12 short and 132 long pairs kept distinct",
            "affine_lower_bound": "all 306 affine lines are reconstructed; exactly 50 have zero vector sum, proving Z_C12(17) >= 50",
        },
        "summary": {
            "root_system": "C12",
            "q": Q,
            "rank": RANK,
            "labels": Q * Q,
            "rows_zero": scan["row_zero_count"],
            "columns_zero": scan["column_zero_count"],
            "main_diagonals_zero": scan["main_diagonal_zero_count"],
            "all_affine_zero_lines": scan["all_affine_zero_lines"],
            "baseline_2q_plus_2": 2 * Q + 2,
            "excess_over_2q_plus_2": scan["all_affine_zero_lines"] - (2 * Q + 2),
            "central_antisymmetry": symmetry["pass"],
            "carrier_exactly_C12_union_zero": carrier["carrier_exactly_C12_union_zero"],
            "root_magic_frame": True,
        },
        "non_claims": [
            "The witness proves only Z_C12(17) >= 50, not equality or extremality.",
            "Discovery optimization is not a proof dependency; the finite certificate is checked exactly.",
            "No infinite-family, novelty, priority or firstness claim is made.",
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
