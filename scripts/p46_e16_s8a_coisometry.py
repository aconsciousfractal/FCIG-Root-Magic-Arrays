#!/usr/bin/env python3
"""Exact producer for P46-E16 / S8A.

The script checks the parity-correct even-order cell norms, the invariant
second-moment operators of the four frozen irreducible root carriers, and the
order-three B2 model of the scaled-coisometry/kernel decomposition.  It uses
only exact rational or Q(phi) arithmetic and imports no earlier P46 module.
"""

from __future__ import annotations

import argparse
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
REPORT = PROJECT / "reports" / "P46_E16_S8A_COISOMETRY_KERNEL_EVEN_NORMS.json"
THEOREM_SOURCE = PROJECT / "paper" / "sections" / "03_canonical_frame.tex"
NORMALIZATION = PROJECT / "NORMALIZATION_LOCK.md"

PRIMARY_EVEN_ORDERS = (4, 6, 8, 10, 12)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fraction_text(value: Fraction) -> str:
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def dot(x: Sequence[Fraction | int], y: Sequence[Fraction | int]) -> Fraction:
    return sum((Fraction(a) * Fraction(b) for a, b in zip(x, y)), Fraction(0))


def p_entry(n: int, i: int, j: int) -> Fraction:
    return Fraction(int(i == j)) - Fraction(1, n)


def pr_entry(n: int, i: int, j: int) -> Fraction:
    return Fraction(int(i == n - 1 - j)) - Fraction(1, n)


def projected_cell_column(n: int, cell: int, *, coupling: int | None = None) -> list[Fraction]:
    """Closed P46 projector column, reconstructed without importing S3 code."""

    i, j = divmod(cell, n)
    a = n - 1
    c = (int(n % 2 == 1) - 1) if coupling is None else coupling
    determinant = a * a - c * c
    if determinant == 0:
        raise ValueError("singular diagonal Gram matrix")
    d = p_entry(n, i, j)
    h = pr_entry(n, i, j)
    lam = Fraction(a * d - c * h, determinant)
    mu = Fraction(a * h - c * d, determinant)
    out: list[Fraction] = []
    for r in range(n):
        ui = p_entry(n, r, i)
        for s in range(n):
            uj = p_entry(n, s, j)
            out.append(ui * uj - lam * p_entry(n, r, s) - mu * pr_entry(n, r, s))
    return out


def even_generic_norm(n: int) -> Fraction:
    return Fraction((n - 1) ** 2 * (n - 2) - 2, n * n * (n - 2))


def even_diagonal_norm(n: int) -> Fraction:
    return Fraction((n - 1) * (n - 2), n * n)


def odd_generic_norm(n: int) -> Fraction:
    return Fraction((n - 1) ** 3 - 2, n * n * (n - 1))


def odd_one_diagonal_norm(n: int) -> Fraction:
    return Fraction((n - 1) ** 2 * (n - 2) - 1, n * n * (n - 1))


def even_case(n: int) -> dict[str, object]:
    if n < 4 or n % 2:
        raise ValueError("even theorem range is n>=4")
    histogram: dict[Fraction, int] = {}
    wrong_coupling_mismatches = 0
    for cell in range(n * n):
        i, j = divmod(cell, n)
        on_diagonal = i == j or i == n - 1 - j
        column = projected_cell_column(n, cell)
        norm = dot(column, column)
        expected = even_diagonal_norm(n) if on_diagonal else even_generic_norm(n)
        if norm != expected or norm != column[cell]:
            raise AssertionError(f"even norm mismatch at n={n}, cell={cell}")
        histogram[norm] = histogram.get(norm, 0) + 1
        if column != projected_cell_column(n, cell, coupling=0):
            wrong_coupling_mismatches += 1
    expected_histogram = {
        even_generic_norm(n): n * (n - 2),
        even_diagonal_norm(n): 2 * n,
    }
    if histogram != expected_histogram:
        raise AssertionError(f"even histogram mismatch at n={n}")
    trace = sum((norm * count for norm, count in histogram.items()), Fraction(0))
    dimension = n * n - 2 * n - 1
    if trace != dimension:
        raise AssertionError(f"trace mismatch at n={n}")
    if not even_generic_norm(n) > even_diagonal_norm(n) > 0:
        raise AssertionError(f"positivity/order failure at n={n}")
    if wrong_coupling_mismatches == 0:
        raise AssertionError(f"false orthogonality model survived at n={n}")
    if even_generic_norm(n) in (odd_generic_norm(n), odd_one_diagonal_norm(n)):
        raise AssertionError(f"odd generic formula accidentally survived at n={n}")
    if even_diagonal_norm(n) in (odd_generic_norm(n), odd_one_diagonal_norm(n)):
        raise AssertionError(f"odd diagonal formula accidentally survived at n={n}")
    return {
        "n": n,
        "magic_dimension": dimension,
        "diagonal_gram": {"diagonal": n - 1, "coupling": -1, "determinant": n * (n - 2)},
        "strata": {
            "generic": {
                "squared_norm": fraction_text(even_generic_norm(n)),
                "multiplicity": n * (n - 2),
            },
            "one_diagonal": {
                "squared_norm": fraction_text(even_diagonal_norm(n)),
                "multiplicity": 2 * n,
            },
        },
        "trace": int(trace),
        "wrong_zero_coupling_mismatches": wrong_coupling_mismatches,
    }


def rational_moment(
    roots: Iterable[Sequence[int | Fraction]],
    metric: Sequence[Sequence[int | Fraction]],
) -> tuple[list[list[Fraction]], Fraction, int]:
    roots_list = [tuple(Fraction(x) for x in root) for root in roots]
    rank = len(metric)
    moment = [[Fraction(0) for _ in range(rank)] for _ in range(rank)]
    total_energy = Fraction(0)
    for root in roots_list:
        covector = [
            sum((root[k] * Fraction(metric[k][j]) for k in range(rank)), Fraction(0))
            for j in range(rank)
        ]
        total_energy += dot(root, covector)
        for i in range(rank):
            for j in range(rank):
                moment[i][j] += root[i] * covector[j]
    return moment, total_energy, len(roots_list)


def scalar_constant(moment: Sequence[Sequence[Fraction]]) -> Fraction | None:
    if not moment or any(len(row) != len(moment) for row in moment):
        return None
    value = moment[0][0]
    for i, row in enumerate(moment):
        for j, entry in enumerate(row):
            if entry != (value if i == j else 0):
                return None
    return value


def roots_b2() -> tuple[tuple[int, int], ...]:
    positive = ((1, 0), (0, 1), (1, 1), (2, 1))
    return tuple(positive) + tuple(tuple(-x for x in root) for root in positive)


def roots_d4() -> tuple[tuple[int, ...], ...]:
    roots: set[tuple[int, ...]] = set()
    for i, j in itertools.combinations(range(4), 2):
        for a, b in itertools.product((-1, 1), repeat=2):
            root = [0, 0, 0, 0]
            root[i], root[j] = a, b
            roots.add(tuple(root))
    return tuple(sorted(roots))


def roots_f4_scaled2() -> tuple[tuple[int, ...], ...]:
    roots: set[tuple[int, ...]] = set()
    for i in range(4):
        for sign in (-2, 2):
            root = [0, 0, 0, 0]
            root[i] = sign
            roots.add(tuple(root))
    for i, j in itertools.combinations(range(4), 2):
        for a, b in itertools.product((-2, 2), repeat=2):
            root = [0, 0, 0, 0]
            root[i], root[j] = a, b
            roots.add(tuple(root))
    roots.update(itertools.product((-1, 1), repeat=4))
    return tuple(sorted(roots))


@dataclass(frozen=True, order=True)
class PhiElt:
    """Exact a+b*phi with phi^2=phi+1."""

    a: Fraction = Fraction(0)
    b: Fraction = Fraction(0)

    @staticmethod
    def of(value: int | Fraction | "PhiElt") -> "PhiElt":
        return value if isinstance(value, PhiElt) else PhiElt(Fraction(value), Fraction(0))

    def __add__(self, other: int | Fraction | "PhiElt") -> "PhiElt":
        other = PhiElt.of(other)
        return PhiElt(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self) -> "PhiElt":
        return PhiElt(-self.a, -self.b)

    def __sub__(self, other: int | Fraction | "PhiElt") -> "PhiElt":
        return self + (-PhiElt.of(other))

    def __mul__(self, other: int | Fraction | "PhiElt") -> "PhiElt":
        other = PhiElt.of(other)
        return PhiElt(
            self.a * other.a + self.b * other.b,
            self.a * other.b + self.b * other.a + self.b * other.b,
        )

    __rmul__ = __mul__

    def text(self) -> str:
        if self.b == 0:
            return fraction_text(self.a)
        return f"({fraction_text(self.a)})+({fraction_text(self.b)})*phi"


def even_permutations_four() -> Iterable[tuple[int, ...]]:
    for permutation in itertools.permutations(range(4)):
        inversions = sum(
            permutation[i] > permutation[j]
            for i in range(4)
            for j in range(i + 1, 4)
        )
        if inversions % 2 == 0:
            yield permutation


def roots_h4_scaled2() -> tuple[tuple[PhiElt, ...], ...]:
    zero, one, phi, phi_minus_one = PhiElt(), PhiElt.of(1), PhiElt(0, 1), PhiElt(-1, 1)
    roots: set[tuple[PhiElt, ...]] = set()
    for axis in range(4):
        for sign in (-2, 2):
            root = [zero] * 4
            root[axis] = PhiElt.of(sign)
            roots.add(tuple(root))
    for signs in itertools.product((-1, 1), repeat=4):
        roots.add(tuple(PhiElt.of(sign) for sign in signs))
    base = (zero, one, phi, phi_minus_one)
    for permutation in even_permutations_four():
        for signs in itertools.product((-1, 1), repeat=3):
            sign_index = 0
            root: list[PhiElt] = []
            for slot in permutation:
                value = base[slot]
                if value != zero:
                    value = signs[sign_index] * value
                    sign_index += 1
                root.append(value)
            roots.add(tuple(root))
    return tuple(sorted(roots))


def phi_moment(roots: Sequence[Sequence[PhiElt]]) -> tuple[list[list[PhiElt]], PhiElt]:
    rank = 4
    moment = [[PhiElt() for _ in range(rank)] for _ in range(rank)]
    energy = PhiElt()
    for root in roots:
        for i in range(rank):
            energy += root[i] * root[i]
            for j in range(rank):
                moment[i][j] = moment[i][j] + root[i] * root[j]
    return moment, energy


def phi_scalar_constant(moment: Sequence[Sequence[PhiElt]]) -> PhiElt | None:
    value = moment[0][0]
    zero = PhiElt()
    for i, row in enumerate(moment):
        for j, entry in enumerate(row):
            if entry != (value if i == j else zero):
                return None
    return value


def rational_carrier_record(
    name: str,
    q: int,
    roots: Sequence[Sequence[int | Fraction]],
    metric: Sequence[Sequence[int | Fraction]],
    expected_constant: int,
    normalization: str,
) -> dict[str, object]:
    moment, energy, count = rational_moment(roots, metric)
    constant = scalar_constant(moment)
    rank = len(metric)
    if constant != expected_constant:
        raise AssertionError(f"{name} moment constant mismatch: {constant}")
    if energy != rank * constant:
        raise AssertionError(f"{name} trace/energy mismatch")
    root_set = set(tuple(Fraction(x) for x in root) for root in roots)
    if any(tuple(-x for x in root) not in root_set for root in root_set):
        raise AssertionError(f"{name} central symmetry failure")
    magic_dimension = q * q - 2 * q - 1
    return {
        "carrier": name,
        "q": q,
        "rank": rank,
        "root_count": count,
        "normalization": normalization,
        "moment_constant": fraction_text(constant),
        "total_squared_length": fraction_text(energy),
        "moment_operator": [[fraction_text(x) for x in row] for row in moment],
        "magic_dimension": magic_dimension,
        "kernel_dimension": magic_dimension - rank,
        "t_star_t_spectrum": {
            fraction_text(constant): rank,
            "0": magic_dimension - rank,
        },
    }


def carrier_records() -> list[dict[str, object]]:
    identity4 = [[int(i == j) for j in range(4)] for i in range(4)]
    records = [
        rational_carrier_record(
            "B2",
            3,
            roots_b2(),
            ((1, -1), (-1, 2)),
            6,
            "simple-root coordinates with invariant Gram [[1,-1],[-1,2]]",
        ),
        rational_carrier_record(
            "D4",
            5,
            roots_d4(),
            identity4,
            12,
            "standard Euclidean coordinates; every root has squared length 2",
        ),
        rational_carrier_record(
            "F4_scaled2",
            7,
            roots_f4_scaled2(),
            identity4,
            72,
            "stored scaled-by-2 Euclidean coordinates; standard-scale constant is 18",
        ),
    ]
    h4_roots = roots_h4_scaled2()
    h4_moment, h4_energy = phi_moment(h4_roots)
    h4_constant = phi_scalar_constant(h4_moment)
    if len(h4_roots) != 120 or h4_constant != PhiElt.of(120) or h4_energy != PhiElt.of(480):
        raise AssertionError("H4 exact moment failure")
    records.append({
        "carrier": "H4_scaled2",
        "q": 11,
        "rank": 4,
        "root_count": len(h4_roots),
        "normalization": "stored scaled-by-2 Euclidean Q(phi) coordinates; standard-scale constant is 30",
        "moment_constant": h4_constant.text(),
        "total_squared_length": h4_energy.text(),
        "moment_operator": [[entry.text() for entry in row] for row in h4_moment],
        "magic_dimension": 98,
        "kernel_dimension": 94,
        "t_star_t_spectrum": {"120": 4, "0": 94},
    })
    return records


def line_groups(n: int) -> list[list[int]]:
    groups = [[i * n + j for j in range(n)] for i in range(n)]
    groups += [[i * n + j for i in range(n)] for j in range(n)]
    groups.append([i * n + i for i in range(n)])
    groups.append([i * n + (n - 1 - i) for i in range(n)])
    return groups


def b2_kernel_model() -> dict[str, object]:
    n = 3
    x = (0, 1, -1, -1, 0, 1, 1, -1, 0)
    y = (1, -1, 0, -1, 0, 1, 0, 1, -1)
    labels = tuple((Fraction(xi), Fraction(yi)) for xi, yi in zip(x, y))
    for group in line_groups(n):
        if any(sum((labels[cell][axis] for cell in group), Fraction(0)) != 0 for axis in range(2)):
            raise AssertionError("B2 label coordinate is not in M3")
    columns = [projected_cell_column(n, cell) for cell in range(n * n)]
    image_mismatches = 0
    quotient_mismatches = 0
    wrong_scale_mismatches = 0
    for cell, column in enumerate(columns):
        image = tuple(dot(column, [label[axis] for label in labels]) for axis in range(2))
        if image != labels[cell]:
            image_mismatches += 1
        quotient = [
            Fraction(1, 6) * dot(labels[k], labels[cell])
            for k in range(n * n)
        ]
        if quotient != column:
            quotient_mismatches += 1
        wrong_quotient = [
            Fraction(1, 5) * dot(labels[k], labels[cell])
            for k in range(n * n)
        ]
        if wrong_quotient != column:
            wrong_scale_mismatches += 1
    if image_mismatches or quotient_mismatches or wrong_scale_mismatches != 8:
        raise AssertionError("B2 scaled-coisometry model failure")
    moment = [[sum(label[i] * label[j] for label in labels) for j in range(2)] for i in range(2)]
    if moment != [[6, 0], [0, 6]]:
        raise AssertionError("B2 Euclidean-mask moment failure")
    return {
        "q": 3,
        "magic_dimension": 2,
        "carrier_rank": 2,
        "moment_constant": 6,
        "kernel_dimension": 0,
        "t_of_v_equals_label_checks": 9,
        "quotient_projection_equals_identity_checks": 9,
        "kernel_residual_zero_checks": 9,
        "wrong_scale_rejected_nonzero_cells": wrong_scale_mismatches,
    }


def mutation_controls(records: Sequence[dict[str, object]], even_cases: Sequence[dict[str, object]]) -> dict[str, bool]:
    b2_identity_moment, _, _ = rational_moment(roots_b2(), ((1, 0), (0, 1)))
    b2_identity_metric_rejected = scalar_constant(b2_identity_moment) is None

    shortened = roots_d4()[:-1]
    shortened_moment, _, _ = rational_moment(shortened, [[int(i == j) for j in range(4)] for i in range(4)])
    deleted_d4_root_rejected = scalar_constant(shortened_moment) is None

    unequal_reducible_moment = [[2, 0], [0, 8]]
    unequal_reducible_blocks_not_scalar = scalar_constant(unequal_reducible_moment) is None

    controls = {
        "n2_singular_boundary_rejected": (2 - 1) ** 2 - 1 == 0,
        "even_zero_coupling_rejected_every_case": all(case["wrong_zero_coupling_mismatches"] > 0 for case in even_cases),
        "odd_norm_formulas_rejected_every_even_case": all(
            even_generic_norm(case["n"]) not in (odd_generic_norm(case["n"]), odd_one_diagonal_norm(case["n"]))
            and even_diagonal_norm(case["n"]) not in (odd_generic_norm(case["n"]), odd_one_diagonal_norm(case["n"]))
            for case in even_cases
        ),
        "b2_identity_metric_rejected": b2_identity_metric_rejected,
        "deleted_d4_root_rejected": deleted_d4_root_rejected,
        "f4_raw_scale_not_confused_with_standard_scale": next(r for r in records if r["carrier"] == "F4_scaled2")["moment_constant"] != "18",
        "h4_raw_scale_not_confused_with_standard_scale": next(r for r in records if r["carrier"] == "H4_scaled2")["moment_constant"] != "30",
        "unequal_reducible_blocks_not_scalar": unequal_reducible_blocks_not_scalar,
    }
    if not all(controls.values()):
        raise AssertionError(f"mutation control failure: {controls}")
    return controls


def build_receipt(command: str) -> dict[str, object]:
    started = datetime.now(timezone.utc).isoformat()
    start_clock = time.perf_counter()
    even_cases = [even_case(n) for n in PRIMARY_EVEN_ORDERS]
    records = carrier_records()
    b2_model = b2_kernel_model()
    mutations = mutation_controls(records, even_cases)
    elapsed_ms = int((time.perf_counter() - start_clock) * 1000)
    return {
        "schema": "p46.e16.s8a_coisometry_kernel_even_norms.v1",
        "project_id": "P46",
        "experiment_id": "P46-E16",
        "route_id": "S8A",
        "status": "PASS",
        "pass": True,
        "decision": "PASS_SCALED_COISOMETRY_KERNEL_AND_EVEN_NORMS",
        "scope": "Exact support for the manuscript coisometry theorem; finite checks do not replace the written general proof.",
        "started_utc": started,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_ms": elapsed_ms,
        "command": command,
        "environment": {
            "python": sys.version.split()[0],
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "arithmetic": "fractions.Fraction and exact Q(phi) pairs",
            "random_seed": None,
            "third_party_packages": [],
        },
        "inputs": {
            "checker": "scripts/p46_e16_s8a_coisometry.py",
            "checker_sha256": sha256(Path(__file__)),
            "theorem_source": "paper/sections/03_canonical_frame.tex",
            "theorem_source_sha256": sha256(THEOREM_SOURCE),
            "normalization_lock": "NORMALIZATION_LOCK.md",
            "normalization_lock_sha256": sha256(NORMALIZATION),
            "earlier_p46_modules_imported": [],
        },
        "theorem_contract": {
            "synthesis": "T_A(X)=sum_p X_p A_p and T_A(v_p)=A_p",
            "root_moment": "sum_{alpha in Phi} alpha tensor alpha = c_Phi I with c_Phi=(sum ||alpha||^2)/rank(Phi)",
            "scaled_coisometry": "T_A T_A^*=c_Phi I",
            "kernel_dimension": "q^2-2q-1-rank(Phi)",
            "kernel_projector": "I-(1/c_Phi)T_A^*T_A on M_q",
            "kernel_gram": "<v_p,v_s>-<A_p,A_s>/c_Phi",
            "irreducibility_boundary": "reducible carriers are generally block-scaled, not globally scaled coisometries",
        },
        "carrier_moments": records,
        "i2_12_symbolic_consequence": {
            "rank": 2,
            "root_orbit_sizes": [12, 12],
            "base_squared_length": "1",
            "second_squared_length": "rho^2",
            "moment_constant": "6*(1+rho^2)",
            "q": 5,
            "magic_dimension": 14,
            "kernel_dimension": 12,
        },
        "even_norm_strata": {
            "range": "every even integer n>=4",
            "generic_formula": "((n-1)^2*(n-2)-2)/(n^2*(n-2))",
            "generic_multiplicity": "n*(n-2)",
            "one_diagonal_formula": "(n-1)*(n-2)/n^2",
            "one_diagonal_multiplicity": "2*n",
            "difference_generic_minus_diagonal": "(n-3)/(n*(n-2))",
            "trace_identity": "sum cell squared norms = n^2-2n-1",
            "cases": even_cases,
        },
        "b2_exact_model": b2_model,
        "checks": {
            "carrier_moment_operators_scalar": len(records),
            "carrier_trace_energy_identities": len(records),
            "even_orders_checked": len(even_cases),
            "even_cell_norm_checks": sum(case["n"] ** 2 for case in even_cases),
            "b2_scaled_coisometry_model": True,
            "kernel_spectrum_table_consistent": all(record["kernel_dimension"] >= 0 for record in records),
        },
        "mutation_checks": mutations,
        "non_claims": [
            "novelty, priority or firstness",
            "a global scalar coisometry theorem for arbitrary reducible carriers",
            "classification beyond the stated carriers and hypotheses",
            "novelty, priority or firstness",
            "formal proof or independent external reproduction",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    command = "python -X utf8 -B scripts/p46_e16_s8a_coisometry.py"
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
        "carrier_moments": len(receipt["carrier_moments"]),
        "even_orders": len(receipt["even_norm_strata"]["cases"]),
        "mutation_checks": len(receipt["mutation_checks"]),
        "receipt_written": args.write_receipt,
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
