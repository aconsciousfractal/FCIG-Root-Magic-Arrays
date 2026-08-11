#!/usr/bin/env python3
"""Independent exact verifier for P46-E16 / S8A.

This verifier imports no producer module.  Even-order leverage scores are
reconstructed from an independent constraint matrix H via
I-H^T(HH^T)^(-1)H, including three hold-out orders.  Root moment constants are
recomputed from separately generated carriers in exact arithmetic.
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
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Sequence


PROJECT = Path(__file__).resolve().parents[1]
PRIMARY = PROJECT / "reports" / "P46_E16_S8A_COISOMETRY_KERNEL_EVEN_NORMS.json"
REPORT = PROJECT / "reports" / "P46_E16_S8A_COISOMETRY_KERNEL_EVEN_NORMS_INDEPENDENT_VERIFY.json"
HOLDOUT_ORDERS = (14, 16, 18)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fraction_text(value: Fraction) -> str:
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def dot(x: Sequence[Fraction | int], y: Sequence[Fraction | int]) -> Fraction:
    return sum((Fraction(a) * Fraction(b) for a, b in zip(x, y)), Fraction(0))


def invert_exact(matrix: Sequence[Sequence[int | Fraction]]) -> list[list[Fraction]]:
    n = len(matrix)
    augmented = [
        [Fraction(value) for value in row]
        + [Fraction(int(i == j)) for j in range(n)]
        for i, row in enumerate(matrix)
    ]
    for col in range(n):
        pivot = next((row for row in range(col, n) if augmented[row][col]), None)
        if pivot is None:
            raise ValueError(f"singular matrix at column {col}")
        augmented[col], augmented[pivot] = augmented[pivot], augmented[col]
        scale = augmented[col][col]
        augmented[col] = [entry / scale for entry in augmented[col]]
        for row in range(n):
            if row == col or not augmented[row][col]:
                continue
            factor = augmented[row][col]
            augmented[row] = [x - factor * y for x, y in zip(augmented[row], augmented[col])]
    return [row[n:] for row in augmented]


def constraint_rows(n: int) -> list[list[int]]:
    size = n * n
    rows: list[list[int]] = []
    for i in range(n):
        row = [0] * size
        for j in range(n):
            row[i * n + j] = 1
        rows.append(row)
    for j in range(n - 1):
        row = [0] * size
        for i in range(n):
            row[i * n + j] = 1
        rows.append(row)
    main = [0] * size
    anti = [0] * size
    for i in range(n):
        main[i * n + i] = 1
        anti[i * n + (n - 1 - i)] = 1
    rows.extend((main, anti))
    return rows


def gram(rows: Sequence[Sequence[int]]) -> list[list[Fraction]]:
    return [[dot(left, right) for right in rows] for left in rows]


def matvec(matrix: Sequence[Sequence[Fraction]], vector: Sequence[Fraction]) -> list[Fraction]:
    return [dot(row, vector) for row in matrix]


def independent_even_case(n: int) -> dict[str, object]:
    rows = constraint_rows(n)
    inverse = invert_exact(gram(rows))
    histogram: dict[Fraction, int] = {}
    for cell in range(n * n):
        syndrome = [Fraction(row[cell]) for row in rows]
        leverage_removed = dot(syndrome, matvec(inverse, syndrome))
        norm = Fraction(1) - leverage_removed
        histogram[norm] = histogram.get(norm, 0) + 1
    generic = Fraction((n - 1) ** 2 * (n - 2) - 2, n * n * (n - 2))
    diagonal = Fraction((n - 1) * (n - 2), n * n)
    expected = {generic: n * (n - 2), diagonal: 2 * n}
    if histogram != expected:
        raise AssertionError(f"independent even histogram mismatch at n={n}: {histogram}")
    trace = sum((value * count for value, count in histogram.items()), Fraction(0))
    if trace != n * n - 2 * n - 1:
        raise AssertionError(f"independent trace mismatch at n={n}")
    return {
        "n": n,
        "constraint_rows": len(rows),
        "constraint_gram_inverted": True,
        "generic_squared_norm": fraction_text(generic),
        "generic_multiplicity": n * (n - 2),
        "one_diagonal_squared_norm": fraction_text(diagonal),
        "one_diagonal_multiplicity": 2 * n,
        "trace": int(trace),
    }


def rational_moment(
    roots: Iterable[Sequence[int]],
    metric: Sequence[Sequence[int]],
) -> tuple[list[list[Fraction]], Fraction, int]:
    roots_list = [tuple(Fraction(x) for x in root) for root in roots]
    rank = len(metric)
    moment = [[Fraction(0) for _ in range(rank)] for _ in range(rank)]
    energy = Fraction(0)
    for root in roots_list:
        covector = [sum((root[k] * metric[k][j] for k in range(rank)), Fraction(0)) for j in range(rank)]
        energy += dot(root, covector)
        for i in range(rank):
            for j in range(rank):
                moment[i][j] += root[i] * covector[j]
    return moment, energy, len(roots_list)


def scalar(moment: Sequence[Sequence[Fraction]]) -> Fraction | None:
    value = moment[0][0]
    return value if all(entry == (value if i == j else 0) for i, row in enumerate(moment) for j, entry in enumerate(row)) else None


def generate_b2() -> tuple[tuple[int, int], ...]:
    positive = {(1, 0), (0, 1), (1, 1), (2, 1)}
    return tuple(sorted(positive | {(-x, -y) for x, y in positive}))


def generate_d4() -> tuple[tuple[int, ...], ...]:
    result = []
    for zero_positions in itertools.combinations(range(4), 2):
        support = [index for index in range(4) if index not in zero_positions]
        for signs in itertools.product((-1, 1), repeat=2):
            root = [0] * 4
            for index, sign in zip(support, signs):
                root[index] = sign
            result.append(tuple(root))
    return tuple(sorted(set(result)))


def generate_f4_scaled2() -> tuple[tuple[int, ...], ...]:
    axes = []
    for axis, sign in itertools.product(range(4), (-2, 2)):
        root = [0] * 4
        root[axis] = sign
        axes.append(tuple(root))
    long_roots = []
    for support in itertools.combinations(range(4), 2):
        for signs in itertools.product((-2, 2), repeat=2):
            root = [0] * 4
            for axis, sign in zip(support, signs):
                root[axis] = sign
            long_roots.append(tuple(root))
    half_roots = list(itertools.product((-1, 1), repeat=4))
    return tuple(sorted(set(axes + long_roots + half_roots)))


@dataclass(frozen=True, order=True)
class Golden:
    a: Fraction = Fraction(0)
    b: Fraction = Fraction(0)

    @staticmethod
    def make(value: int | Fraction | "Golden") -> "Golden":
        return value if isinstance(value, Golden) else Golden(Fraction(value), Fraction(0))

    def __add__(self, other: int | Fraction | "Golden") -> "Golden":
        other = Golden.make(other)
        return Golden(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self) -> "Golden":
        return Golden(-self.a, -self.b)

    def __mul__(self, other: int | Fraction | "Golden") -> "Golden":
        other = Golden.make(other)
        return Golden(
            self.a * other.a + self.b * other.b,
            self.a * other.b + self.b * other.a + self.b * other.b,
        )

    __rmul__ = __mul__


def independent_h4_scaled2() -> tuple[tuple[Golden, ...], ...]:
    zero, one, phi, inverse_phi = Golden(), Golden.make(1), Golden(0, 1), Golden(-1, 1)
    roots: set[tuple[Golden, ...]] = set()
    for axis in range(4):
        for sign in (-2, 2):
            root = [zero] * 4
            root[axis] = Golden.make(sign)
            roots.add(tuple(root))
    roots.update(tuple(Golden.make(sign) for sign in signs) for signs in itertools.product((-1, 1), repeat=4))
    base = (zero, one, phi, inverse_phi)
    for permutation in itertools.permutations(range(4)):
        inversions = sum(permutation[i] > permutation[j] for i in range(4) for j in range(i + 1, 4))
        if inversions % 2:
            continue
        for signs in itertools.product((-1, 1), repeat=3):
            sign_index = 0
            root = []
            for slot in permutation:
                value = base[slot]
                if value != zero:
                    value = signs[sign_index] * value
                    sign_index += 1
                root.append(value)
            roots.add(tuple(root))
    return tuple(sorted(roots))


def verify_carriers(primary: dict[str, object]) -> dict[str, object]:
    records = {record["carrier"]: record for record in primary["carrier_moments"]}
    identity4 = [[int(i == j) for j in range(4)] for i in range(4)]
    rational_specs = (
        ("B2", generate_b2(), ((1, -1), (-1, 2)), Fraction(6), Fraction(12), 8),
        ("D4", generate_d4(), identity4, Fraction(12), Fraction(48), 24),
        ("F4_scaled2", generate_f4_scaled2(), identity4, Fraction(72), Fraction(288), 48),
    )
    comparisons: dict[str, bool] = {}
    for name, roots, metric, expected_constant, expected_energy, expected_count in rational_specs:
        moment, energy, count = rational_moment(roots, metric)
        constant = scalar(moment)
        comparisons[name] = (
            constant == expected_constant
            and energy == expected_energy
            and count == expected_count
            and records[name]["moment_constant"] == fraction_text(expected_constant)
            and records[name]["root_count"] == expected_count
        )
    h4 = independent_h4_scaled2()
    zero = Golden()
    h4_moment = [[zero for _ in range(4)] for _ in range(4)]
    h4_energy = zero
    for root in h4:
        for i in range(4):
            h4_energy += root[i] * root[i]
            for j in range(4):
                h4_moment[i][j] = h4_moment[i][j] + root[i] * root[j]
    comparisons["H4_scaled2"] = (
        len(h4) == 120
        and h4_energy == Golden.make(480)
        and all(entry == (Golden.make(120) if i == j else zero) for i, row in enumerate(h4_moment) for j, entry in enumerate(row))
        and records["H4_scaled2"]["moment_constant"] == "120"
        and records["H4_scaled2"]["root_count"] == 120
    )
    if not all(comparisons.values()):
        raise AssertionError(f"carrier comparison failure: {comparisons}")
    return {"comparisons": comparisons, "all_pass": True}


def primary_even_comparisons(primary: dict[str, object]) -> tuple[list[dict[str, object]], list[dict[str, object]]]:
    primary_cases = {case["n"]: case for case in primary["even_norm_strata"]["cases"]}
    compared: list[dict[str, object]] = []
    for n in sorted(primary_cases):
        independent = independent_even_case(n)
        case = primary_cases[n]
        passed = (
            independent["generic_squared_norm"] == case["strata"]["generic"]["squared_norm"]
            and independent["generic_multiplicity"] == case["strata"]["generic"]["multiplicity"]
            and independent["one_diagonal_squared_norm"] == case["strata"]["one_diagonal"]["squared_norm"]
            and independent["one_diagonal_multiplicity"] == case["strata"]["one_diagonal"]["multiplicity"]
            and independent["trace"] == case["trace"]
        )
        if not passed:
            raise AssertionError(f"primary even comparison failed at n={n}")
        compared.append({"n": n, "pass": True, "method": "constraint-projector diagonal leverage"})
    holdouts = [independent_even_case(n) for n in HOLDOUT_ORDERS]
    return compared, holdouts


def validate_primary_shape(payload: dict[str, object]) -> bool:
    return (
        payload.get("schema") == "p46.e16.s8a_coisometry_kernel_even_norms.v1"
        and payload.get("experiment_id") == "P46-E16"
        and payload.get("route_id") == "S8A"
        and payload.get("status") == "PASS"
        and payload.get("pass") is True
        and len(payload.get("carrier_moments", [])) == 4
        and len(payload.get("even_norm_strata", {}).get("cases", [])) == 5
    )


def mutations_rejected(primary: dict[str, object]) -> dict[str, bool]:
    controls: dict[str, bool] = {}

    mutated = copy.deepcopy(primary)
    mutated["carrier_moments"][0]["moment_constant"] = "5"
    controls["wrong_carrier_constant"] = not verify_mutated_carrier_summary(mutated)

    mutated = copy.deepcopy(primary)
    mutated["even_norm_strata"]["cases"][0]["strata"]["generic"]["multiplicity"] += 1
    controls["wrong_even_multiplicity"] = not verify_mutated_even_summary(mutated)

    mutated = copy.deepcopy(primary)
    mutated["carrier_moments"][1]["kernel_dimension"] += 1
    controls["wrong_kernel_dimension"] = not verify_mutated_kernel_summary(mutated)

    mutated = copy.deepcopy(primary)
    mutated["even_norm_strata"]["cases"].pop()
    controls["missing_even_case"] = not validate_primary_shape(mutated)

    if not all(controls.values()):
        raise AssertionError(f"mutation control failure: {controls}")
    return controls


def verify_mutated_carrier_summary(payload: dict[str, object]) -> bool:
    expected = {"B2": "6", "D4": "12", "F4_scaled2": "72", "H4_scaled2": "120"}
    return all(record["moment_constant"] == expected[record["carrier"]] for record in payload["carrier_moments"])


def verify_mutated_even_summary(payload: dict[str, object]) -> bool:
    return all(
        case["strata"]["generic"]["multiplicity"] == case["n"] * (case["n"] - 2)
        and case["strata"]["one_diagonal"]["multiplicity"] == 2 * case["n"]
        for case in payload["even_norm_strata"]["cases"]
    )


def verify_mutated_kernel_summary(payload: dict[str, object]) -> bool:
    return all(
        record["kernel_dimension"] == record["magic_dimension"] - record["rank"]
        for record in payload["carrier_moments"]
    )


def build_receipt(command: str) -> dict[str, object]:
    started = datetime.now(timezone.utc).isoformat()
    start_clock = time.perf_counter()
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    if not validate_primary_shape(primary):
        raise AssertionError("primary receipt shape/state invalid")
    compared, holdouts = primary_even_comparisons(primary)
    carrier_results = verify_carriers(primary)
    mutations = mutations_rejected(primary)
    elapsed_ms = int((time.perf_counter() - start_clock) * 1000)
    return {
        "schema": "p46.e16.s8a_coisometry_kernel_even_norms_independent_verify.v1",
        "project_id": "P46",
        "experiment_id": "P46-E16-VERIFY",
        "route_id": "S8A",
        "status": "PASS",
        "pass": True,
        "decision": "PASS_INDEPENDENT_CONSTRAINT_PROJECTOR_AND_CARRIER_MOMENT_VERIFY",
        "scope": "Independent exact verification of the E16 finite proof edges; the written proof remains authority for the all-order and all-array theorem.",
        "started_utc": started,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_ms": elapsed_ms,
        "command": command,
        "environment": {
            "python": sys.version.split()[0],
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "arithmetic": "fractions.Fraction and independent exact Q(phi) pairs",
            "random_seed": None,
            "third_party_packages": [],
        },
        "inputs": {
            "primary_receipt": "reports/P46_E16_S8A_COISOMETRY_KERNEL_EVEN_NORMS.json",
            "primary_receipt_sha256": sha256(PRIMARY),
            "verifier": "scripts/p46_e16_s8a_coisometry_verify.py",
            "verifier_sha256": sha256(Path(__file__)),
            "producer_module_imported": False,
        },
        "primary_comparisons": {
            "primary_shape_valid": True,
            "even_cases": compared,
            "carrier_moments": carrier_results,
            "kernel_dimension_formula_all_carriers": verify_mutated_kernel_summary(primary),
        },
        "holdout_even_cases": holdouts,
        "checks": {
            "primary_even_orders_compared": len(compared),
            "holdout_even_orders": len(holdouts),
            "constraint_projector_grams_inverted": len(compared) + len(holdouts),
            "carrier_moments_reconstructed": 4,
            "primary_receipt_hash_bound": True,
        },
        "mutation_checks": mutations,
        "non_claims": [
            "formal proof",
            "external independent reproduction",
            "novelty or priority",
            "reducible-carrier scalarity",
            "completion of later mandatory routes",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    command = "python -X utf8 -B scripts/p46_e16_s8a_coisometry_verify.py"
    if args.write_receipt:
        command += " --write-receipt"
    receipt = build_receipt(command)
    if args.write_receipt:
        REPORT.write_text(
            json.dumps(receipt, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    print(json.dumps({
        "experiment_id": receipt["experiment_id"],
        "decision": receipt["decision"],
        "pass": receipt["pass"],
        "primary_even_orders": receipt["checks"]["primary_even_orders_compared"],
        "holdout_even_orders": receipt["checks"]["holdout_even_orders"],
        "carrier_moments": receipt["checks"]["carrier_moments_reconstructed"],
        "mutation_checks": len(receipt["mutation_checks"]),
        "receipt_written": args.write_receipt,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
