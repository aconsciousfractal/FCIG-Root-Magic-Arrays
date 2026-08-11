#!/usr/bin/env python3
"""Independent no-producer-import verifier for P46-E31."""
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
PRIMARY = ROOT / "reports" / "P46_E31_S10C_D21_ROOT_MAGIC_FRAME.json"
CERTIFICATE = ROOT / "data" / "P46_S10C_D21_ROOT_MAGIC_FRAME.json"
OUTPUT = ROOT / "reports" / "P46_E31_S10C_D21_ROOT_MAGIC_FRAME_INDEPENDENT_VERIFY.json"
PRIMARY_SHA256 = "8cd0835a3d3da9ae95c2407d2d3603c5bd8fc1732d8e9b6c5cbb248cc167e3a6"
CERTIFICATE_SHA256 = "faad9b4c065440a524ea8a559d1f6223a94fb891afeeb73c554ef464512b0ee9"
Q = 29
N = 21
ZERO = (0,) * N
Vector = tuple[int, ...]


def file_hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def digest(value: Any) -> str:
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def independent_root_set() -> set[Vector]:
    roots = set()
    for support in itertools.combinations(range(N), 2):
        for signs in itertools.product((-1, 1), repeat=2):
            vector = [0] * N
            for coordinate, sign in zip(support, signs):
                vector[coordinate] = sign
            roots.add(tuple(vector))
    if len(roots) != 840:
        raise AssertionError("independent D21 root set")
    return roots


def decode_root(identifier: int) -> Vector:
    pairs = list(itertools.combinations(range(N), 2))
    pair_index, sign_index = divmod(identifier, 4)
    first, second = pairs[pair_index]
    sign_table = ((-1, -1), (-1, 1), (1, -1), (1, 1))
    first_sign, second_sign = sign_table[sign_index]
    return tuple(
        first_sign if coordinate == first else second_sign if coordinate == second else 0
        for coordinate in range(N)
    )


def rebuild(certificate: dict[str, Any]) -> list[list[Vector]]:
    identifiers = certificate["root_id_grid"]
    zero_id = int(certificate["zero_id"])
    if len(identifiers) != Q or any(len(row) != Q for row in identifiers):
        raise AssertionError("grid shape")
    grid = []
    for row in identifiers:
        rebuilt = []
        for raw_identifier in row:
            identifier = int(raw_identifier)
            if identifier == zero_id:
                rebuilt.append(ZERO)
            elif 0 <= identifier < 840:
                rebuilt.append(decode_root(identifier))
            else:
                raise AssertionError(("identifier", identifier))
        grid.append(rebuilt)
    return grid


def vector_sum(values: Iterable[Vector]) -> Vector:
    materialized = tuple(values)
    return tuple(sum(value[coordinate] for value in materialized) for coordinate in range(N))


def negative(value: Vector) -> Vector:
    return tuple(-coordinate for coordinate in value)


def line_audit(grid: list[list[Vector]]) -> dict[str, Any]:
    row_sums = [vector_sum(row) for row in grid]
    column_sums = [vector_sum(grid[row][column] for row in range(Q)) for column in range(Q)]
    diagonal_sums = [
        vector_sum(grid[row][row] for row in range(Q)),
        vector_sum(grid[row][-row % Q] for row in range(Q)),
    ]
    families = [row_sums]
    families.extend([
        vector_sum(grid[row][(slope * row + intercept) % Q] for row in range(Q))
        for intercept in range(Q)
    ] for slope in range(Q))
    profile = [sum(value == ZERO for value in family) for family in families]
    return {
        "rows": row_sums,
        "columns": column_sums,
        "diagonals": diagonal_sums,
        "profile": profile,
        "all_affine_zero_lines": sum(profile),
        "energy": sum(entry * entry for family in families for value in family for entry in value),
    }


def verify() -> dict[str, Any]:
    started = dt.datetime.now(dt.timezone.utc)
    clock = time.perf_counter()
    if file_hash(PRIMARY) != PRIMARY_SHA256 or file_hash(CERTIFICATE) != CERTIFICATE_SHA256:
        raise AssertionError("E31 primary/certificate hash drift")
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    certificate = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
    identifiers = [int(value) for row in certificate["root_id_grid"] for value in row]
    grid = rebuild(certificate)
    labels = [value for row in grid for value in row]
    nonzero = [value for value in labels if value != ZERO]
    lines = line_audit(grid)
    symmetry = all(grid[-row % Q][-column % Q] == negative(grid[row][column]) for row in range(Q) for column in range(Q))
    serializable = [[list(value) for value in row] for row in grid]
    expected_profile = [29, 29] + [1] * 28
    checks = {
        "primary_status_pass": primary["pass"] is True and primary["status"] == "PASS",
        "certificate_schema": certificate["schema"] == "p46_s10c_d21_root_magic_frame_certificate_v1",
        "identifier_bijection": Counter(identifiers) == Counter(range(841)),
        "carrier_bijection": labels.count(ZERO) == 1 and len(nonzero) == len(set(nonzero)) == 840 and set(nonzero) == independent_root_set(),
        "all_rows_zero": all(value == ZERO for value in lines["rows"]),
        "all_columns_zero": all(value == ZERO for value in lines["columns"]),
        "both_main_diagonals_zero": all(value == ZERO for value in lines["diagonals"]),
        "central_antisymmetry": symmetry and grid[0][0] == ZERO,
        "grid_digest": digest(serializable) == certificate["expected_grid_digest"] == primary["grid_digest"],
        "affine_profile": lines["profile"] == certificate["expected_affine_zero_line_profile"] == primary["affine_line_audit"]["direction_zero_line_profile"] == expected_profile,
        "eighty_six_affine_zero_lines": lines["all_affine_zero_lines"] == certificate["expected_exact_counts"]["all_affine_zero_lines"] == primary["affine_line_audit"]["all_affine_zero_lines"] == 86,
        "affine_energy": lines["energy"] == certificate["expected_exact_counts"]["affine_line_sum_energy"] == primary["affine_line_audit"]["affine_line_sum_energy"] == 48720,
        "existence_not_extremality": lines["all_affine_zero_lines"] == 86 and lines["profile"] != [29] * 30,
        "producer_not_imported": "p46_e31_s10c_d21_root_magic_frame" not in sys.modules,
    }

    duplicated = deepcopy(certificate)
    duplicated["root_id_grid"][1][1] = duplicated["root_id_grid"][1][2]
    duplicate_ids = [int(value) for row in duplicated["root_id_grid"] for value in row]
    swapped = deepcopy(certificate)
    swapped["root_id_grid"][1][1], swapped["root_id_grid"][1][2] = swapped["root_id_grid"][1][2], swapped["root_id_grid"][1][1]
    swapped_grid = rebuild(swapped)
    swapped_lines = line_audit(swapped_grid)
    origin_changed = deepcopy(certificate)
    origin_changed["root_id_grid"][0][0] = 0
    origin_ids = [int(value) for row in origin_changed["root_id_grid"] for value in row]
    mutations = [
        {"id": "primary_hash_bitflip_rejected", "pass": (("1" if PRIMARY_SHA256[0] == "0" else "0") + PRIMARY_SHA256[1:]) != file_hash(PRIMARY)},
        {"id": "duplicate_identifier_rejected", "pass": Counter(duplicate_ids) != Counter(range(841))},
        {"id": "positive_row_swap_keeps_rows", "pass": all(value == ZERO for value in swapped_lines["rows"])},
        {"id": "positive_row_swap_breaks_columns", "pass": not all(value == ZERO for value in swapped_lines["columns"])},
        {"id": "positive_row_swap_breaks_central_antisymmetry", "pass": not all(swapped_grid[-row % Q][-column % Q] == negative(swapped_grid[row][column]) for row in range(Q) for column in range(Q))},
        {"id": "nonzero_origin_rejected", "pass": Counter(origin_ids) != Counter(range(841))},
        {"id": "exact_extremality_overclaim_rejected", "pass": lines["all_affine_zero_lines"] == 86 and lines["profile"] != [29] * 30},
    ]
    checks["mutations_pass"] = all(item["pass"] for item in mutations)
    passed = all(checks.values())
    completed = dt.datetime.now(dt.timezone.utc)
    return {
        "schema": "p46_e31_s10c_d21_root_magic_frame_independent_verify_v1",
        "experiment_id": "P46-E31-INDEPENDENT-VERIFY",
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "started_at_utc": started.isoformat(),
        "completed_at_utc": completed.isoformat(),
        "elapsed_ms": round((time.perf_counter() - clock) * 1000),
        "command": "python -X utf8 -B scripts/p46_e31_s10c_d21_root_magic_frame_verify.py --write-receipt",
        "environment": {"python": platform.python_version(), "platform": platform.platform(), "arithmetic": "exact Python integers"},
        "imports_producer": False,
        "primary_receipt_sha256": PRIMARY_SHA256,
        "certificate_sha256": CERTIFICATE_SHA256,
        "checks": checks,
        "mutation_controls": {"passed": sum(item["pass"] for item in mutations), "total": len(mutations), "results": mutations},
        "non_claims": [
            "The verifier certifies one D21 frame and the lower bound Z_D21(29)>=86, not exact affine extremality.",
            "It proves no exact maximum or infinite family.",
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
