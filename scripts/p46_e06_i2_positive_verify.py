#!/usr/bin/env python3
"""Independent exact verifier for the P46-E06 positive I2(12) cases.

This checker imports neither the producer nor the VA/VC source package.  It
works in Q(sqrt(3)), generates each parity orbit by an exact 30-degree
rotation, verifies all four exponent grids, and compares the resulting exact
coordinates and line sums with the primary receipt.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import platform
import sys
import time
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Sequence


PROJECT = Path(__file__).resolve().parents[1]
PRIMARY = PROJECT / "reports" / "P46_E06_I2_POSITIVE_CASES.json"
RECEIPT = PROJECT / "reports" / "P46_E06_I2_POSITIVE_CASES_INDEPENDENT_VERIFY.json"

Quad = tuple[Fraction, Fraction]  # a+b*sqrt(3)
Vec = tuple[Quad, Quad]

QZERO: Quad = (Fraction(0), Fraction(0))
QONE: Quad = (Fraction(1), Fraction(0))
VZERO: Vec = (QZERO, QZERO)

GRID_TWO_SIN_15 = (
    (16, 3, 5, 14, 2),
    (9, 4, 11, 18, 21),
    (1, 12, -1, 0, 13),
    (22, 15, 23, 7, 10),
    (8, 20, 17, 6, 19),
)

GRID_SQRT6_OVER_3 = (
    (18, 16, 5, 2, 9),
    (8, 3, 11, 19, 20),
    (1, 0, -1, 12, 13),
    (10, 7, 23, 15, 22),
    (21, 14, 17, 4, 6),
)


def shifted_grid(grid: Sequence[Sequence[int]]) -> tuple[tuple[int, ...], ...]:
    return tuple(
        tuple(-1 if exponent == -1 else (exponent + 1) % 24 for exponent in row)
        for row in grid
    )


CASE_SPECS = (
    {
        "case_id": "two_sin_15",
        "ratio_coefficients": ["0", "-1/2", "0", "1/2"],
        "ratio_square": (Fraction(2), Fraction(-1)),
        "odd_base": (
            (Fraction(1, 2), Fraction(0)),
            (Fraction(1), Fraction(-1, 2)),
        ),
        "grid": GRID_TWO_SIN_15,
    },
    {
        "case_id": "two_sin_15_reciprocal",
        "ratio_coefficients": ["0", "1/2", "0", "1/2"],
        "ratio_square": (Fraction(2), Fraction(1)),
        "odd_base": (
            (Fraction(1), Fraction(1, 2)),
            (Fraction(1, 2), Fraction(0)),
        ),
        "grid": shifted_grid(GRID_TWO_SIN_15),
    },
    {
        "case_id": "sqrt6_over_3",
        "ratio_coefficients": ["0", "0", "0", "1/3"],
        "ratio_square": (Fraction(2, 3), Fraction(0)),
        "odd_base": (
            (Fraction(1, 2), Fraction(1, 6)),
            (Fraction(1, 2), Fraction(-1, 6)),
        ),
        "grid": GRID_SQRT6_OVER_3,
    },
    {
        "case_id": "sqrt6_over_2",
        "ratio_coefficients": ["0", "0", "0", "1/2"],
        "ratio_square": (Fraction(3, 2), Fraction(0)),
        "odd_base": (
            (Fraction(3, 4), Fraction(1, 4)),
            (Fraction(3, 4), Fraction(-1, 4)),
        ),
        "grid": shifted_grid(GRID_SQRT6_OVER_3),
    },
)

ROTATE_30: Vec = (
    (Fraction(0), Fraction(1, 2)),
    (Fraction(1, 2), Fraction(0)),
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def canonical_hash(value: object) -> str:
    return sha256_bytes(
        json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    )


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")


def fstr(value: Fraction) -> str:
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator}/{value.denominator}"


def qserialize(value: Quad) -> list[str]:
    return [fstr(value[0]), fstr(value[1])]


def qserialize_as_quartic(value: Quad) -> list[str]:
    return [fstr(value[0]), "0", fstr(value[1]), "0"]


def vserialize(value: Vec) -> list[list[str]]:
    return [qserialize(value[0]), qserialize(value[1])]


def vserialize_as_quartic(value: Vec) -> list[list[str]]:
    return [qserialize_as_quartic(value[0]), qserialize_as_quartic(value[1])]


def qadd(left: Quad, right: Quad) -> Quad:
    return left[0] + right[0], left[1] + right[1]


def qneg(value: Quad) -> Quad:
    return -value[0], -value[1]


def qsub(left: Quad, right: Quad) -> Quad:
    return qadd(left, qneg(right))


def qmul(left: Quad, right: Quad) -> Quad:
    return (
        left[0] * right[0] + 3 * left[1] * right[1],
        left[0] * right[1] + left[1] * right[0],
    )


def vadd(left: Vec, right: Vec) -> Vec:
    return qadd(left[0], right[0]), qadd(left[1], right[1])


def vneg(value: Vec) -> Vec:
    return qneg(value[0]), qneg(value[1])


def vsum(values: Iterable[Vec]) -> Vec:
    total = VZERO
    for value in values:
        total = vadd(total, value)
    return total


def complex_multiply(left: Vec, right: Vec) -> Vec:
    return (
        qsub(qmul(left[0], right[0]), qmul(left[1], right[1])),
        qadd(qmul(left[0], right[1]), qmul(left[1], right[0])),
    )


def squared_norm(value: Vec) -> Quad:
    return qadd(qmul(value[0], value[0]), qmul(value[1], value[1]))


def construct_roots(odd_base: Vec, ratio_square: Quad) -> tuple[Vec, ...]:
    roots: list[Vec | None] = [None] * 24
    even: Vec = (QONE, QZERO)
    odd = odd_base
    for orbit_index in range(12):
        roots[2 * orbit_index] = even
        roots[2 * orbit_index + 1] = odd
        even = complex_multiply(even, ROTATE_30)
        odd = complex_multiply(odd, ROTATE_30)
    if even != (QONE, QZERO) or odd != odd_base:
        raise AssertionError("30-degree parity orbits did not close")
    complete = tuple(root for root in roots if root is not None)
    if len(complete) != 24:
        raise AssertionError("incomplete root construction")
    for exponent, root in enumerate(complete):
        expected = QONE if exponent % 2 == 0 else ratio_square
        if squared_norm(root) != expected:
            raise AssertionError("quadratic root norm mismatch")
        if complete[(exponent + 12) % 24] != vneg(root):
            raise AssertionError("quadratic central symmetry mismatch")
    if len({tuple(root[0] + root[1]) for root in complete}) != 24:
        raise AssertionError("quadratic roots are not distinct")
    return complete


def named_lines(grid: Sequence[Sequence[int]]) -> list[tuple[str, list[int]]]:
    lines: list[tuple[str, list[int]]] = []
    lines.extend((f"row_{index}", list(row)) for index, row in enumerate(grid))
    lines.extend(
        (f"column_{column}", [grid[row][column] for row in range(5)])
        for column in range(5)
    )
    lines.append(("main_diagonal", [grid[index][index] for index in range(5)]))
    lines.append(
        ("anti_diagonal", [grid[index][4 - index] for index in range(5)])
    )
    return lines


def coordinate_grid(
    grid: Sequence[Sequence[int]], roots: Sequence[Vec]
) -> list[list[list[list[str]] | None]]:
    return [
        [None if exponent == -1 else vserialize(roots[exponent]) for exponent in row]
        for row in grid
    ]


def evaluate_case(spec: dict[str, object]) -> dict[str, object]:
    grid = spec["grid"]
    assert isinstance(grid, tuple)
    roots = construct_roots(spec["odd_base"], spec["ratio_square"])  # type: ignore[arg-type]
    flat = [exponent for row in grid for exponent in row]
    line_sums = {
        name: vserialize_as_quartic(
            vsum(roots[exponent] for exponent in line if exponent >= 0)
        )
        for name, line in named_lines(grid)
    }
    coordinates = coordinate_grid(grid, roots)
    quartic_roots = [vserialize_as_quartic(root) for root in roots]
    checks = {
        "root_bijection": sorted(exponent for exponent in flat if exponent >= 0)
        == list(range(24)),
        "unique_zero_at_center": [
            index for index, exponent in enumerate(flat) if exponent == -1
        ]
        == [12],
        "all_twelve_prescribed_lines_zero": all(
            all(all(coefficient == "0" for coefficient in coordinate) for coordinate in total)
            for total in line_sums.values()
        ),
        "root_count_24": len(roots) == 24,
        "central_symmetry": all(roots[(k + 12) % 24] == vneg(roots[k]) for k in range(24)),
    }
    return {
        "case_id": spec["case_id"],
        "ratio_coefficients_basis_1_sqrt2_sqrt3_sqrt6": spec["ratio_coefficients"],
        "ratio_squared_basis_1_sqrt3": qserialize(spec["ratio_square"]),  # type: ignore[arg-type]
        "grid_exponents": [list(row) for row in grid],
        "grid_sha256": canonical_hash(grid),
        "root_set_sha256_as_quartic": canonical_hash(quartic_roots),
        "quadratic_coordinate_grid_sha256": canonical_hash(coordinates),
        "line_sum_sha256_as_quartic": canonical_hash(line_sums),
        "checks": checks,
        "pass": all(checks.values()),
    }


def independent_results() -> dict[str, object]:
    cases = [evaluate_case(dict(spec)) for spec in CASE_SPECS]
    case_set = canonical_hash(
        [
            {
                "case_id": case["case_id"],
                "ratio": case["ratio_coefficients_basis_1_sqrt2_sqrt3_sqrt6"],
                "grid": case["grid_exponents"],
                "quadratic_coordinates": case["quadratic_coordinate_grid_sha256"],
            }
            for case in cases
        ]
    )
    pair_checks = {
        "first_pair_grids_shift_by_one": cases[1]["grid_exponents"]
        == [list(row) for row in shifted_grid(GRID_TWO_SIN_15)],
        "second_pair_grids_shift_by_one": cases[3]["grid_exponents"]
        == [list(row) for row in shifted_grid(GRID_SQRT6_OVER_3)],
        "first_pair_squared_norms_reciprocal": qmul(
            CASE_SPECS[0]["ratio_square"], CASE_SPECS[1]["ratio_square"]  # type: ignore[arg-type]
        )
        == QONE,
        "second_pair_squared_norms_reciprocal": qmul(
            CASE_SPECS[2]["ratio_square"], CASE_SPECS[3]["ratio_square"]  # type: ignore[arg-type]
        )
        == QONE,
    }
    return {
        "backend": "Q(sqrt(3)) parity orbits generated by exact 30-degree rotation",
        "cases": cases,
        "positive_case_set_sha256": case_set,
        "reciprocal_pair_checks": pair_checks,
        "checks": {
            "four_cases": len(cases) == 4,
            "all_cases": all(case["pass"] for case in cases),
            "reciprocal_pairs": all(pair_checks.values()),
        },
    }


def compare_primary(
    primary: dict[str, object], independent: dict[str, object]
) -> dict[str, bool]:
    primary_cases = {
        case["case_id"]: case for case in primary.get("positive_cases", [])  # type: ignore[union-attr]
    }
    independent_cases = {
        case["case_id"]: case for case in independent["cases"]  # type: ignore[index]
    }
    same_keys = set(primary_cases) == set(independent_cases)
    return {
        "schema": primary.get("schema") == "p46.e06.i2_positive_cases.v1",
        "primary_pass": primary.get("pass") is True,
        "case_ids": same_keys,
        "ratio_coefficients": same_keys
        and all(
            primary_cases[key]["ratio_coefficients_basis_1_sqrt2_sqrt3_sqrt6"]
            == independent_cases[key]["ratio_coefficients_basis_1_sqrt2_sqrt3_sqrt6"]
            for key in primary_cases
        ),
        "exponent_grids": same_keys
        and all(
            primary_cases[key]["grid_exponents"] == independent_cases[key]["grid_exponents"]
            for key in primary_cases
        ),
        "grid_digests": same_keys
        and all(
            primary_cases[key]["grid_sha256"] == independent_cases[key]["grid_sha256"]
            for key in primary_cases
        ),
        "root_set_digests": same_keys
        and all(
            primary_cases[key]["root_set_sha256"]
            == independent_cases[key]["root_set_sha256_as_quartic"]
            for key in primary_cases
        ),
        "quadratic_coordinate_digests": same_keys
        and all(
            primary_cases[key]["quadratic_coordinate_grid_sha256"]
            == independent_cases[key]["quadratic_coordinate_grid_sha256"]
            for key in primary_cases
        ),
        "line_sum_digests": same_keys
        and all(
            primary_cases[key]["line_sum_sha256"]
            == independent_cases[key]["line_sum_sha256_as_quartic"]
            for key in primary_cases
        ),
        "positive_case_set_digest": primary.get("positive_case_set_sha256")
        == independent.get("positive_case_set_sha256"),
        "reciprocal_transfer_map": primary.get("reciprocal_transfer", {}).get("map")  # type: ignore[union-attr]
        == "r_k(t) -> (1/t) R_(pi/12) r_k(t) = r_(k+1)(1/t)",
        "producer_mutation_controls": all(primary.get("mutation_checks", {}).values()),  # type: ignore[union-attr]
        "source_runtime_boundary": (
            primary.get("provenance", {}).get("source_package_files_imported") == []  # type: ignore[union-attr]
            and primary.get("provenance", {}).get("source_package_files_read_at_runtime")  # type: ignore[union-attr]
            == []
        ),
    }


def run_verification() -> dict[str, object]:
    if not PRIMARY.exists():
        raise FileNotFoundError(f"primary receipt missing: {PRIMARY}")
    started_at = utc_now()
    start = time.perf_counter()
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    independent = independent_results()
    comparisons = compare_primary(primary, independent)

    def accepted(payload: dict[str, object]) -> bool:
        return all(compare_primary(payload, independent).values())

    bad_ratio = copy.deepcopy(primary)
    bad_ratio["positive_cases"][0][
        "ratio_coefficients_basis_1_sqrt2_sqrt3_sqrt6"
    ][1] = "-1/3"
    bad_grid = copy.deepcopy(primary)
    bad_grid["positive_cases"][2]["grid_exponents"][0][0] = 17
    bad_coordinate = copy.deepcopy(primary)
    bad_coordinate["positive_cases"][1]["quadratic_coordinate_grid_sha256"] = "0" * 64
    bad_set = copy.deepcopy(primary)
    bad_set["positive_case_set_sha256"] = "f" * 64
    bad_transfer = copy.deepcopy(primary)
    bad_transfer["reciprocal_transfer"]["map"] = "untyped odd rotation"
    bad_source_boundary = copy.deepcopy(primary)
    bad_source_boundary["provenance"]["source_package_files_read_at_runtime"] = [
        "forbidden_source.json"
    ]
    bad_primary_pass = copy.deepcopy(primary)
    bad_primary_pass["pass"] = False
    mutation_checks = {
        "tampered_ratio_rejected": not accepted(bad_ratio),
        "tampered_grid_rejected": not accepted(bad_grid),
        "tampered_coordinate_digest_rejected": not accepted(bad_coordinate),
        "tampered_case_set_digest_rejected": not accepted(bad_set),
        "untyped_reciprocal_transfer_rejected": not accepted(bad_transfer),
        "source_runtime_violation_rejected": not accepted(bad_source_boundary),
        "false_primary_pass_rejected": not accepted(bad_primary_pass),
    }
    checks = {
        "independent_backend": all(independent["checks"].values()),  # type: ignore[union-attr]
        "all_primary_comparisons": all(comparisons.values()),
        "mutation_controls": all(mutation_checks.values()),
    }
    elapsed_ms = round((time.perf_counter() - start) * 1000)
    return {
        "schema": "p46.e06.i2_positive_cases_independent_verify.v1",
        "experiment_id": "P46-E06-VERIFY",
        "status": "PASS" if all(checks.values()) else "FAIL",
        "started_at_utc": started_at,
        "completed_at_utc": utc_now(),
        "elapsed_ms": elapsed_ms,
        "provenance": {
            "command": "python -X utf8 -B scripts/p46_e06_i2_positive_verify.py --write-receipt",
            "python": sys.version,
            "platform": platform.platform(),
            "third_party_packages": [],
            "checker_path": "scripts/p46_e06_i2_positive_verify.py",
            "checker_sha256": sha256_file(Path(__file__)),
            "primary_receipt_path": "reports/P46_E06_I2_POSITIVE_CASES.json",
            "primary_receipt_sha256": sha256_file(PRIMARY),
            "producer_imported": False,
            "source_package_files_imported": [],
            "source_package_files_read_at_runtime": [],
            "independent_backend": independent["backend"],
        },
        "independent_results": independent,
        "primary_comparisons": comparisons,
        "mutation_checks": mutation_checks,
        "checks": checks,
        "pass": all(checks.values()),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    result = run_verification()
    if args.write_receipt:
        RECEIPT.parent.mkdir(parents=True, exist_ok=True)
        RECEIPT.write_text(
            json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
    print(
        json.dumps(
            {
                "experiment_id": result["experiment_id"],
                "pass": result["pass"],
                "case_count": len(result["independent_results"]["cases"]),
                "primary_comparisons": sum(result["primary_comparisons"].values()),
                "mutation_checks": sum(result["mutation_checks"].values()),
                "elapsed_ms": result["elapsed_ms"],
                "receipt_written": args.write_receipt,
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0 if result["pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
