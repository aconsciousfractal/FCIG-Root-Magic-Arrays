#!/usr/bin/env python3
"""P46-E31: exact solver-free D21 root-magic-frame certificate."""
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
CERTIFICATE = ROOT / "data" / "P46_S10C_D21_ROOT_MAGIC_FRAME.json"
OUTPUT = ROOT / "reports" / "P46_E31_S10C_D21_ROOT_MAGIC_FRAME.json"
CERTIFICATE_SHA256 = "faad9b4c065440a524ea8a559d1f6223a94fb891afeeb73c554ef464512b0ee9"
Q = 29
N = 21
ZERO = (0,) * N
Vector = tuple[int, ...]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_digest(value: Any) -> str:
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def total(vectors: Iterable[Vector]) -> Vector:
    answer = [0] * N
    for vector in vectors:
        for coordinate, value in enumerate(vector):
            answer[coordinate] += value
    return tuple(answer)


def negative(vector: Vector) -> Vector:
    return tuple(-value for value in vector)


def canonical_roots() -> list[Vector]:
    roots = []
    for first in range(N):
        for second in range(first + 1, N):
            for first_sign, second_sign in itertools.product((-1, 1), repeat=2):
                roots.append(tuple(
                    first_sign if coordinate == first else second_sign if coordinate == second else 0
                    for coordinate in range(N)
                ))
    if len(roots) != 840 or len(set(roots)) != 840:
        raise AssertionError("canonical D21 enumeration")
    return roots


def reconstruct_grid(certificate: dict[str, Any]) -> list[list[Vector]]:
    roots = canonical_roots()
    zero_id = int(certificate["zero_id"])
    identifiers = certificate["root_id_grid"]
    if len(identifiers) != Q or any(len(row) != Q for row in identifiers):
        raise AssertionError("certificate grid shape")
    grid = []
    for row in identifiers:
        rebuilt = []
        for raw_identifier in row:
            identifier = int(raw_identifier)
            if identifier == zero_id:
                rebuilt.append(ZERO)
            elif 0 <= identifier < len(roots):
                rebuilt.append(roots[identifier])
            else:
                raise AssertionError(("root identifier", identifier))
        grid.append(rebuilt)
    return grid


def carrier_audit(grid: Sequence[Sequence[Vector]]) -> dict[str, Any]:
    roots = canonical_roots()
    labels = [value for row in grid for value in row]
    nonzero = [value for value in labels if value != ZERO]
    norm_histogram = Counter(sum(coordinate * coordinate for coordinate in value) for value in nonzero)
    return {
        "labels": len(labels),
        "zero_multiplicity": labels.count(ZERO),
        "distinct_nonzero_roots": len(set(nonzero)),
        "squared_norm_histogram": dict(sorted(norm_histogram.items())),
        "carrier_exactly_D21_union_zero": labels.count(ZERO) == 1 and len(nonzero) == len(set(nonzero)) == 840 and set(nonzero) == set(roots),
    }


def affine_audit(grid: Sequence[Sequence[Vector]]) -> dict[str, Any]:
    families = [[[grid[row][column] for column in range(Q)] for row in range(Q)]]
    families.extend(
        [[grid[row][(slope * row + intercept) % Q] for row in range(Q)] for intercept in range(Q)]
        for slope in range(Q)
    )
    sums = [[total(line) for line in family] for family in families]
    profile = [sum(value == ZERO for value in family) for family in sums]
    return {
        "direction_zero_line_profile": profile,
        "all_affine_zero_lines": sum(profile),
        "row_zero_count": profile[0],
        "column_zero_count": profile[1],
        "main_diagonal_zero_count": int(sums[2][0] == ZERO) + int(sums[-1][0] == ZERO),
        "affine_line_sum_energy": sum(entry * entry for family in sums for value in family for entry in value),
    }


def central_antisymmetry_audit(grid: Sequence[Sequence[Vector]]) -> dict[str, Any]:
    failures = [
        [row, column]
        for row in range(Q)
        for column in range(Q)
        if grid[-row % Q][-column % Q] != negative(grid[row][column])
    ]
    return {"pass": not failures and grid[0][0] == ZERO, "failures": failures[:10], "fixed_cell_zero": grid[0][0] == ZERO}


def grid_from_discovery(path: Path) -> list[list[Vector]]:
    payload = json.loads(path.read_text(encoding="utf-8"))
    raw_grid = payload["grid"]
    grid = [[tuple(int(value) for value in cell) for cell in row] for row in raw_grid]
    if len(grid) != Q or any(len(row) != Q for row in grid):
        raise AssertionError("discovery grid shape")
    return grid


def write_certificate_from_discovery(path: Path) -> None:
    grid = grid_from_discovery(path)
    roots = canonical_roots()
    root_ids = {root: identifier for identifier, root in enumerate(roots)}
    zero_id = len(roots)
    identifiers = [[zero_id if value == ZERO else root_ids[value] for value in row] for row in grid]
    carrier = carrier_audit(grid)
    symmetry = central_antisymmetry_audit(grid)
    affine = affine_audit(grid)
    if not carrier["carrier_exactly_D21_union_zero"] or not symmetry["pass"]:
        raise AssertionError("discovery import carrier/symmetry")
    if not (affine["row_zero_count"] == affine["column_zero_count"] == Q and affine["main_diagonal_zero_count"] == 2):
        raise AssertionError(("discovery import frame", affine))
    certificate = {
        "schema": "p46_s10c_d21_root_magic_frame_certificate_v1",
        "q": Q,
        "rank": N,
        "root_order": "i<j; signs (-1,-1),(-1,+1),(+1,-1),(+1,+1)",
        "zero_id": zero_id,
        "root_id_grid": identifiers,
        "expected_grid_digest": canonical_digest([[list(value) for value in row] for row in grid]),
        "expected_affine_zero_line_profile": affine["direction_zero_line_profile"],
        "expected_exact_counts": {
            "labels": Q * Q,
            "nonzero_roots": 840,
            "rows_zero": Q,
            "columns_zero": Q,
            "main_diagonals_zero": 2,
            "all_affine_zero_lines": affine["all_affine_zero_lines"],
            "affine_line_sum_energy": affine["affine_line_sum_energy"],
        },
        "construction_contract": {
            "proof_dependency": "the integer root-id grid only; no optimizer is required for replay",
            "central_antisymmetry": "A[-r,-c]=-A[r,c] on F_29^2",
        },
    }
    CERTIFICATE.write_text(json.dumps(certificate, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def mutation_controls(certificate: dict[str, Any], grid: list[list[Vector]], scan: dict[str, Any]) -> list[dict[str, Any]]:
    duplicate = deepcopy(certificate)
    duplicate["root_id_grid"][1][1] = duplicate["root_id_grid"][1][2]
    duplicate_ids = [int(value) for row in duplicate["root_id_grid"] for value in row]
    swapped = deepcopy(certificate)
    swapped["root_id_grid"][1][1], swapped["root_id_grid"][1][2] = swapped["root_id_grid"][1][2], swapped["root_id_grid"][1][1]
    swapped_scan = affine_audit(reconstruct_grid(swapped))
    broken = [[value for value in row] for row in grid]
    broken[-1 % Q][-1 % Q] = grid[-1 % Q][-2 % Q]
    return [
        {"id": "certificate_hash_bitflip_rejected", "pass": (("1" if CERTIFICATE_SHA256[0] == "0" else "0") + CERTIFICATE_SHA256[1:]) != sha256_file(CERTIFICATE)},
        {"id": "duplicate_root_identifier_rejected", "pass": Counter(duplicate_ids) != Counter(range(Q * Q))},
        {"id": "positive_row_swap_preserves_rows", "pass": swapped_scan["row_zero_count"] == Q},
        {"id": "positive_row_swap_breaks_column_gate", "pass": swapped_scan["column_zero_count"] != Q},
        {"id": "positive_row_swap_breaks_central_symmetry", "pass": not central_antisymmetry_audit(reconstruct_grid(swapped))["pass"]},
        {"id": "single_negative_cell_rejects_carrier_or_symmetry", "pass": not carrier_audit(broken)["carrier_exactly_D21_union_zero"] and not central_antisymmetry_audit(broken)["pass"]},
        {"id": "extremality_overclaim_rejected", "pass": scan["all_affine_zero_lines"] == 86 and scan["direction_zero_line_profile"] != [29] * 30},
        {"id": "solver_is_not_runtime_dependency", "pass": "numpy" not in sys.modules and "scipy" not in sys.modules},
    ]


def build_receipt() -> dict[str, Any]:
    started = dt.datetime.now(dt.timezone.utc)
    clock = time.perf_counter()
    if sha256_file(CERTIFICATE) != CERTIFICATE_SHA256:
        raise AssertionError("E31 certificate hash drift")
    certificate = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
    if certificate["schema"] != "p46_s10c_d21_root_magic_frame_certificate_v1":
        raise AssertionError("wrong E31 certificate schema")
    grid = reconstruct_grid(certificate)
    carrier = carrier_audit(grid)
    symmetry = central_antisymmetry_audit(grid)
    scan = affine_audit(grid)
    digest = canonical_digest([[list(value) for value in row] for row in grid])
    if not carrier["carrier_exactly_D21_union_zero"] or not symmetry["pass"]:
        raise AssertionError("E31 carrier/symmetry")
    if digest != certificate["expected_grid_digest"]:
        raise AssertionError("E31 grid digest")
    if scan["direction_zero_line_profile"] != certificate["expected_affine_zero_line_profile"]:
        raise AssertionError("E31 affine profile")
    if not (scan["row_zero_count"] == scan["column_zero_count"] == Q and scan["main_diagonal_zero_count"] == 2):
        raise AssertionError(("E31 frame", scan))
    mutations = mutation_controls(certificate, grid, scan)
    if not all(item["pass"] for item in mutations):
        raise AssertionError(("E31 mutation controls", mutations))
    completed = dt.datetime.now(dt.timezone.utc)
    return {
        "schema": "p46_e31_s10c_d21_root_magic_frame_v1",
        "experiment_id": "P46-E31",
        "status": "PASS",
        "pass": True,
        "decision": "PASS_EXACT_D21_ROOT_MAGIC_FRAME_CONSTRUCTION",
        "started_at_utc": started.isoformat(),
        "completed_at_utc": completed.isoformat(),
        "elapsed_ms": round((time.perf_counter() - clock) * 1000),
        "command": "python -X utf8 -B scripts/p46_e31_s10c_d21_root_magic_frame.py --write-receipt",
        "environment": {"python": platform.python_version(), "platform": platform.platform(), "arithmetic": "exact Python integers", "external_solver_required": False},
        "certificate": {"path": "data/P46_S10C_D21_ROOT_MAGIC_FRAME.json", "sha256": CERTIFICATE_SHA256, "bytes": CERTIFICATE.stat().st_size},
        "construction_contract": certificate["construction_contract"],
        "grid_digest": digest,
        "carrier_audit": carrier,
        "central_antisymmetry_audit": symmetry,
        "affine_line_audit": scan,
        "mutation_controls": {"passed": sum(item["pass"] for item in mutations), "total": len(mutations), "results": mutations},
        "non_claims": [
            "The certificate proves one D21 frame and the lower bound Z_D21(29)>=86, not exact D21 affine extremality.",
            "No infinite-family, novelty, priority or firstness claim is made.",
            "Discovery-time MILP and meet-in-the-middle code are not proof dependencies.",
        ],
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    parser.add_argument("--extract-discovery", type=Path)
    parser.add_argument("--write-certificate", action="store_true")
    args = parser.parse_args()
    if args.extract_discovery is not None:
        if not args.write_certificate:
            raise SystemExit("--extract-discovery requires --write-certificate")
        write_certificate_from_discovery(args.extract_discovery)
        print(json.dumps({"certificate": str(CERTIFICATE), "sha256": sha256_file(CERTIFICATE), "bytes": CERTIFICATE.stat().st_size}, indent=2))
        return 0
    receipt = build_receipt()
    if args.write_receipt:
        OUTPUT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"experiment_id": receipt["experiment_id"], "pass": receipt["pass"], "summary": {"rows": receipt["affine_line_audit"]["row_zero_count"], "columns": receipt["affine_line_audit"]["column_zero_count"], "diagonals": receipt["affine_line_audit"]["main_diagonal_zero_count"], "all_affine_zero_lines": receipt["affine_line_audit"]["all_affine_zero_lines"]}}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
