#!/usr/bin/env python3
"""Exact P46-E06 verification of the four positive I2(12) ratios.

The VA/VC package is a data-only source.  This script does not import or read
package files at runtime.  It reconstructs the 24 alternating-length roots in
Q(sqrt(2),sqrt(3)), verifies two pinned exponent-grid certificates, and proves
the other two positive cases by the exact reciprocal transfer k -> k+1.

E06 is an existence gate.  It does not prove that other ratios are impossible;
that heterogeneous completeness boundary belongs to P46-E07.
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
RECEIPT = PROJECT / "reports" / "P46_E06_I2_POSITIVE_CASES.json"

Elt = tuple[Fraction, Fraction, Fraction, Fraction]
Vec = tuple[Elt, Elt]

ZERO: Elt = (Fraction(0),) * 4
ONE: Elt = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
SQRT2: Elt = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
SQRT3: Elt = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
SQRT6: Elt = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))
VZERO: Vec = (ZERO, ZERO)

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

TWO_SIN_15: Elt = (Fraction(0), Fraction(-1, 2), Fraction(0), Fraction(1, 2))
TWO_SIN_15_INV: Elt = (
    Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2)
)
SQRT6_OVER_3: Elt = (Fraction(0), Fraction(0), Fraction(0), Fraction(1, 3))
SQRT6_OVER_2: Elt = (Fraction(0), Fraction(0), Fraction(0), Fraction(1, 2))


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


def eserialize(value: Elt) -> list[str]:
    return [fstr(coefficient) for coefficient in value]


def vserialize(value: Vec) -> list[list[str]]:
    return [eserialize(value[0]), eserialize(value[1])]


def eadd(left: Elt, right: Elt) -> Elt:
    return tuple(a + b for a, b in zip(left, right, strict=True))  # type: ignore[return-value]


def eneg(value: Elt) -> Elt:
    return tuple(-coefficient for coefficient in value)  # type: ignore[return-value]


def esub(left: Elt, right: Elt) -> Elt:
    return eadd(left, eneg(right))


def escale(scale: Fraction, value: Elt) -> Elt:
    return tuple(scale * coefficient for coefficient in value)  # type: ignore[return-value]


def emul(left: Elt, right: Elt) -> Elt:
    x0, x1, x2, x3 = left
    y0, y1, y2, y3 = right
    return (
        x0 * y0 + 2 * x1 * y1 + 3 * x2 * y2 + 6 * x3 * y3,
        x0 * y1 + x1 * y0 + 3 * (x2 * y3 + x3 * y2),
        x0 * y2 + x2 * y0 + 2 * (x1 * y3 + x3 * y1),
        x0 * y3 + x3 * y0 + x1 * y2 + x2 * y1,
    )


def econj_sqrt2(value: Elt) -> Elt:
    return value[0], -value[1], value[2], -value[3]


def econj_sqrt3(value: Elt) -> Elt:
    return value[0], value[1], -value[2], -value[3]


def econj_both(value: Elt) -> Elt:
    return value[0], -value[1], -value[2], value[3]


def einv(value: Elt) -> Elt:
    if value == ZERO:
        raise ZeroDivisionError("zero has no inverse")
    numerator = emul(
        emul(econj_sqrt2(value), econj_sqrt3(value)), econj_both(value)
    )
    norm = emul(value, numerator)
    if norm[1:] != (0, 0, 0) or norm[0] == 0:
        raise ArithmeticError("quartic norm did not reduce to a nonzero rational")
    return escale(Fraction(1, 1) / norm[0], numerator)


def ediv(left: Elt, right: Elt) -> Elt:
    return emul(left, einv(right))


def vadd(left: Vec, right: Vec) -> Vec:
    return eadd(left[0], right[0]), eadd(left[1], right[1])


def vscale(scale: Elt, value: Vec) -> Vec:
    return emul(scale, value[0]), emul(scale, value[1])


def vneg(value: Vec) -> Vec:
    return eneg(value[0]), eneg(value[1])


def vsum(values: Iterable[Vec]) -> Vec:
    total = VZERO
    for value in values:
        total = vadd(total, value)
    return total


def complex_multiply(left: Vec, right: Vec) -> Vec:
    return (
        esub(emul(left[0], right[0]), emul(left[1], right[1])),
        eadd(emul(left[0], right[1]), emul(left[1], right[0])),
    )


def squared_norm(value: Vec) -> Elt:
    return eadd(emul(value[0], value[0]), emul(value[1], value[1]))


COS_15 = escale(Fraction(1, 4), eadd(SQRT6, SQRT2))
SIN_15 = escale(Fraction(1, 4), esub(SQRT6, SQRT2))
ROTATE_15: Vec = (COS_15, SIN_15)


def unit_directions() -> tuple[Vec, ...]:
    directions: list[Vec] = []
    current: Vec = (ONE, ZERO)
    for _ in range(24):
        directions.append(current)
        current = complex_multiply(current, ROTATE_15)
    if current != (ONE, ZERO):
        raise AssertionError("24 exact 15-degree rotations did not close")
    if directions[12] != (eneg(ONE), ZERO):
        raise AssertionError("half turn is not exact negation")
    if not all(squared_norm(value) == ONE for value in directions):
        raise AssertionError("unit-direction norm failure")
    return tuple(directions)


DIRECTIONS = unit_directions()


def weighted_roots(ratio: Elt) -> tuple[Vec, ...]:
    roots = tuple(
        direction if exponent % 2 == 0 else vscale(ratio, direction)
        for exponent, direction in enumerate(DIRECTIONS)
    )
    ratio_square = emul(ratio, ratio)
    for exponent, root in enumerate(roots):
        expected = ONE if exponent % 2 == 0 else ratio_square
        if squared_norm(root) != expected:
            raise AssertionError("root length mismatch")
        if roots[(exponent + 12) % 24] != vneg(root):
            raise AssertionError("central symmetry mismatch")
    if len({tuple(root[0] + root[1]) for root in roots}) != 24:
        raise AssertionError("root configuration is not injective")
    return roots


def shifted_grid(grid: Sequence[Sequence[int]]) -> tuple[tuple[int, ...], ...]:
    return tuple(
        tuple(-1 if exponent == -1 else (exponent + 1) % 24 for exponent in row)
        for row in grid
    )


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


def quadratic_coordinate_grid(
    grid: Sequence[Sequence[int]], roots: Sequence[Vec]
) -> list[list[list[list[str]] | None]]:
    output: list[list[list[list[str]] | None]] = []
    for row in grid:
        current = []
        for exponent in row:
            if exponent == -1:
                current.append(None)
                continue
            x, y = roots[exponent]
            if x[1] or x[3] or y[1] or y[3]:
                raise AssertionError("positive-case coordinates did not reduce to Q(sqrt(3))")
            current.append([[fstr(x[0]), fstr(x[2])], [fstr(y[0]), fstr(y[2])]])
        output.append(current)
    return output


def evaluate_grid(grid: Sequence[Sequence[int]], ratio: Elt) -> dict[str, object]:
    shape_ok = len(grid) == 5 and all(len(row) == 5 for row in grid)
    flat = [exponent for row in grid for exponent in row] if shape_ok else []
    valid_values = shape_ok and all(-1 <= exponent < 24 for exponent in flat)
    zero_positions = [index for index, exponent in enumerate(flat) if exponent == -1]
    roots_used = sorted(exponent for exponent in flat if exponent >= 0)
    bijection = roots_used == list(range(24))
    zero_at_center = zero_positions == [12]
    roots = weighted_roots(ratio)
    sums: dict[str, list[list[str]]] = {}
    lines_zero = valid_values
    if valid_values:
        for name, line in named_lines(grid):
            total = vsum(roots[exponent] for exponent in line if exponent >= 0)
            sums[name] = vserialize(total)
            lines_zero = lines_zero and total == VZERO
    checks = {
        "shape_5_by_5": shape_ok,
        "entries_in_range": valid_values,
        "root_bijection": bijection,
        "unique_zero_at_center": zero_at_center,
        "all_twelve_prescribed_lines_zero": lines_zero,
    }
    return {
        "checks": checks,
        "line_sums": sums,
        "pass": all(checks.values()),
    }


def reciprocal_transfer_holds(ratio: Elt, inverse: Elt) -> bool:
    if emul(ratio, inverse) != ONE:
        return False
    source_roots = weighted_roots(ratio)
    target_roots = weighted_roots(inverse)
    for exponent, root in enumerate(source_roots):
        transformed = vscale(inverse, complex_multiply(root, ROTATE_15))
        if transformed != target_roots[(exponent + 1) % 24]:
            return False
    return True


def make_case(
    case_id: str,
    ratio: Elt,
    expression: str,
    sine_ratio: str,
    grid: Sequence[Sequence[int]],
    witness_origin: str,
) -> dict[str, object]:
    roots = weighted_roots(ratio)
    evaluation = evaluate_grid(grid, ratio)
    coordinates = coordinate_grid(grid, roots)
    quadratic_coordinates = quadratic_coordinate_grid(grid, roots)
    ratio_square = emul(ratio, ratio)
    checks = {
        "certificate_grid_pass": evaluation["pass"],
        "root_count_24": len(roots) == 24,
        "all_roots_distinct": len({tuple(root[0] + root[1]) for root in roots}) == 24,
        "central_symmetry": all(roots[(k + 12) % 24] == vneg(roots[k]) for k in range(24)),
        "coordinates_reduce_to_Q_sqrt3": all(
            coordinate[1] == 0 and coordinate[3] == 0
            for root in roots
            for coordinate in root
        ),
    }
    return {
        "case_id": case_id,
        "ratio_expression": expression,
        "ratio_coefficients_basis_1_sqrt2_sqrt3_sqrt6": eserialize(ratio),
        "ratio_squared_basis_1_sqrt2_sqrt3_sqrt6": eserialize(ratio_square),
        "sine_ratio_identity": sine_ratio,
        "witness_origin": witness_origin,
        "grid_exponents": [list(row) for row in grid],
        "grid_sha256": canonical_hash(grid),
        "root_set_sha256": canonical_hash([vserialize(root) for root in roots]),
        "coordinate_grid_basis_1_sqrt2_sqrt3_sqrt6": coordinates,
        "quadratic_coordinate_grid_sha256": canonical_hash(quadratic_coordinates),
        "line_sums_basis_1_sqrt2_sqrt3_sqrt6": evaluation["line_sums"],
        "line_sum_sha256": canonical_hash(evaluation["line_sums"]),
        "checks": checks,
        "pass": all(checks.values()),
    }


def run_experiment() -> dict[str, object]:
    started_at = utc_now()
    start = time.perf_counter()

    exact_ratio_checks = {
        "two_sin_15_reciprocal": emul(TWO_SIN_15, TWO_SIN_15_INV) == ONE,
        "sqrt6_pair_reciprocal": emul(SQRT6_OVER_3, SQRT6_OVER_2) == ONE,
        "two_sin_15_identity": ediv(SIN_15, escale(Fraction(1, 2), ONE)) == TWO_SIN_15,
        "two_sin_15_inverse_identity": ediv(
            escale(Fraction(1, 2), ONE), SIN_15
        ) == TWO_SIN_15_INV,
        "sqrt6_over_3_sine_identity": ediv(
            DIRECTIONS[3][1], DIRECTIONS[4][1]
        ) == SQRT6_OVER_3,
        "sqrt6_over_2_sine_identity": ediv(
            DIRECTIONS[4][1], DIRECTIONS[3][1]
        ) == SQRT6_OVER_2,
    }

    reciprocal_checks = {
        "two_sin_15_transfer": reciprocal_transfer_holds(
            TWO_SIN_15, TWO_SIN_15_INV
        ),
        "sqrt6_transfer": reciprocal_transfer_holds(SQRT6_OVER_3, SQRT6_OVER_2),
    }

    shifted_two_sin = shifted_grid(GRID_TWO_SIN_15)
    shifted_sqrt6 = shifted_grid(GRID_SQRT6_OVER_3)
    cases = [
        make_case(
            "two_sin_15",
            TWO_SIN_15,
            "(sqrt(6)-sqrt(2))/2",
            "sin(pi/12)/sin(pi/6)",
            GRID_TWO_SIN_15,
            "pinned base exponent grid",
        ),
        make_case(
            "two_sin_15_reciprocal",
            TWO_SIN_15_INV,
            "(sqrt(6)+sqrt(2))/2",
            "sin(pi/6)/sin(pi/12)",
            shifted_two_sin,
            "exact k -> k+1 reciprocal transfer from two_sin_15",
        ),
        make_case(
            "sqrt6_over_3",
            SQRT6_OVER_3,
            "sqrt(6)/3",
            "sin(pi/4)/sin(pi/3)",
            GRID_SQRT6_OVER_3,
            "pinned base exponent grid",
        ),
        make_case(
            "sqrt6_over_2",
            SQRT6_OVER_2,
            "sqrt(6)/2",
            "sin(pi/3)/sin(pi/4)",
            shifted_sqrt6,
            "exact k -> k+1 reciprocal transfer from sqrt6_over_3",
        ),
    ]

    duplicated = copy.deepcopy([list(row) for row in GRID_TWO_SIN_15])
    duplicated[0][0] = duplicated[0][1]
    swapped = copy.deepcopy([list(row) for row in GRID_TWO_SIN_15])
    swapped[0][0], swapped[1][0] = swapped[1][0], swapped[0][0]
    missing_zero = copy.deepcopy([list(row) for row in GRID_TWO_SIN_15])
    missing_zero[2][2] = 0
    mutation_checks = {
        "duplicate_exponent_rejected": not evaluate_grid(duplicated, TWO_SIN_15)["pass"],
        "row_column_swap_rejected": not evaluate_grid(swapped, TWO_SIN_15)["pass"],
        "missing_zero_rejected": not evaluate_grid(missing_zero, TWO_SIN_15)["pass"],
        "wrong_base_ratio_rejected": not evaluate_grid(
            GRID_TWO_SIN_15, SQRT6_OVER_3
        )["pass"],
        "reciprocal_without_shift_rejected": not evaluate_grid(
            GRID_TWO_SIN_15, TWO_SIN_15_INV
        )["pass"],
        "wrong_inverse_pair_rejected": not reciprocal_transfer_holds(
            TWO_SIN_15, SQRT6_OVER_2
        ),
    }

    checks = {
        "exact_ratio_identities": all(exact_ratio_checks.values()),
        "reciprocal_transfer_lemma": all(reciprocal_checks.values()),
        "four_positive_cases": len(cases) == 4,
        "all_case_certificates": all(case["pass"] for case in cases),
        "two_base_and_two_transferred": (
            sum(case["witness_origin"] == "pinned base exponent grid" for case in cases)
            == 2
        ),
        "mutation_controls": all(mutation_checks.values()),
    }
    elapsed_ms = round((time.perf_counter() - start) * 1000)
    return {
        "schema": "p46.e06.i2_positive_cases.v1",
        "experiment_id": "P46-E06",
        "status": "PASS" if all(checks.values()) else "FAIL",
        "started_at_utc": started_at,
        "completed_at_utc": utc_now(),
        "elapsed_ms": elapsed_ms,
        "provenance": {
            "command": "python -X utf8 -B scripts/p46_e06_i2_positive.py --write-receipt",
            "python": sys.version,
            "platform": platform.platform(),
            "third_party_packages": [],
            "checker_path": "scripts/p46_e06_i2_positive.py",
            "checker_sha256": sha256_file(Path(__file__)),
            "source_package_files_imported": [],
            "source_package_files_read_at_runtime": [],
            "backend": "quartic field basis with exact 15-degree complex rotation",
        },
        "scope": {
            "root_system": "I2(12) with even exponents of length 1 and odd exponents of length t",
            "order": 5,
            "coefficient_field": "Q(sqrt(2),sqrt(3))",
            "positive_ratios_checked": [case["ratio_expression"] for case in cases],
            "prescribed_lines_per_case": 12,
            "claim_boundary": (
                "exact existence for four ratios only; no negative-case completeness, "
                "only-if theorem, novelty, priority or firstness"
            ),
        },
        "exact_ratio_checks": exact_ratio_checks,
        "reciprocal_transfer": {
            "map": "r_k(t) -> (1/t) R_(pi/12) r_k(t) = r_(k+1)(1/t)",
            "checks": reciprocal_checks,
        },
        "positive_cases": cases,
        "positive_case_set_sha256": canonical_hash(
            [
                {
                    "case_id": case["case_id"],
                    "ratio": case["ratio_coefficients_basis_1_sqrt2_sqrt3_sqrt6"],
                    "grid": case["grid_exponents"],
                    "quadratic_coordinates": case["quadratic_coordinate_grid_sha256"],
                }
                for case in cases
            ]
        ),
        "mutation_checks": mutation_checks,
        "checks": checks,
        "pass": all(checks.values()),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    result = run_experiment()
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
                "positive_cases": [
                    case["case_id"] for case in result["positive_cases"]
                ],
                "case_count": len(result["positive_cases"]),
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
