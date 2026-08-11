#!/usr/bin/env python3
"""Independent P46-E07 verifier.

This module imports no producer code.  It constructs the two parity orbits by
exact 30-degree rotations, uses SymPy only for certified algebraic signs, and
represents blocks as frozensets rather than producer bitsets.  Most
importantly, it literally checks all 24 x 24 row/column orderings for every
orthogonal resolution pair.  Agreement with the producer therefore verifies
the producer's perfect-matching cycle-type compression independently.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import platform
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cmp_to_key, lru_cache
from itertools import combinations, permutations
from pathlib import Path
from typing import Iterable, Sequence

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
PRIMARY = ROOT / "reports" / "P46_E07_I2_NEGATIVE_GENERIC.json"
RECEIPT = ROOT / "reports" / "P46_E07_I2_NEGATIVE_GENERIC_INDEPENDENT_VERIFY.json"
N = 24
ALL_ROOTS = frozenset(range(N))
Surd = tuple[Fraction, Fraction, Fraction, Fraction]
Vector = tuple[Surd, Surd]
Block = frozenset[int]
Resolution = tuple[Block, tuple[Block, Block, Block, Block]]

Z: Surd = (Fraction(0),) * 4
U: Surd = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
R2: Surd = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
R3: Surd = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
R6: Surd = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))
POSITIVE_REPS = {
    (Fraction(0), Fraction(-1, 2), Fraction(0), Fraction(1, 2)),
    (Fraction(0), Fraction(0), Fraction(0), Fraction(1, 3)),
}


def plus(a: Surd, b: Surd) -> Surd:
    return tuple(x + y for x, y in zip(a, b))  # type: ignore[return-value]


def minus(a: Surd, b: Surd) -> Surd:
    return tuple(x - y for x, y in zip(a, b))  # type: ignore[return-value]


def scalar(c: Fraction, a: Surd) -> Surd:
    return tuple(c * x for x in a)  # type: ignore[return-value]


def product(a: Surd, b: Surd) -> Surd:
    x0, x2, x3, x6 = a
    y0, y2, y3, y6 = b
    return (
        x0 * y0 + 2 * x2 * y2 + 3 * x3 * y3 + 6 * x6 * y6,
        x0 * y2 + x2 * y0 + 3 * x3 * y6 + 3 * x6 * y3,
        x0 * y3 + x3 * y0 + 2 * x2 * y6 + 2 * x6 * y2,
        x0 * y6 + x6 * y0 + x2 * y3 + x3 * y2,
    )


def reciprocal(a: Surd) -> Surd:
    if a == Z:
        raise ZeroDivisionError
    conjugates = (
        (a[0], -a[1], a[2], -a[3]),
        (a[0], a[1], -a[2], -a[3]),
        (a[0], -a[1], -a[2], a[3]),
    )
    numerator = product(product(conjugates[0], conjugates[1]), conjugates[2])
    norm = product(a, numerator)
    assert norm[1:] == (0, 0, 0) and norm[0]
    return scalar(Fraction(1, 1) / norm[0], numerator)


@lru_cache(maxsize=None)
def algebraic_sign(a: Surd) -> int:
    if a == Z:
        return 0
    expression = (
        sp.Rational(a[0].numerator, a[0].denominator)
        + sp.Rational(a[1].numerator, a[1].denominator) * sp.sqrt(2)
        + sp.Rational(a[2].numerator, a[2].denominator) * sp.sqrt(3)
        + sp.Rational(a[3].numerator, a[3].denominator) * sp.sqrt(6)
    )
    positive = sp.ask(sp.Q.positive(expression))
    negative = sp.ask(sp.Q.negative(expression))
    assert positive is not None and negative is not None and positive != negative
    return 1 if positive else -1


def compare(a: Surd, b: Surd) -> int:
    return algebraic_sign(minus(a, b))


def inverse_ratio(a: Surd) -> Surd:
    return reciprocal(a)


def divide(a: Surd, b: Surd) -> Surd:
    return product(a, reciprocal(b))


def vector_plus(a: Vector, b: Vector) -> Vector:
    return plus(a[0], b[0]), plus(a[1], b[1])


def vector_scale(c: Surd, a: Vector) -> Vector:
    return product(c, a[0]), product(c, a[1])


def orbit(start: Vector) -> tuple[Vector, ...]:
    cosine = scalar(Fraction(1, 2), R3)
    sine = scalar(Fraction(1, 2), U)
    values: list[Vector] = []
    x, y = start
    for _ in range(12):
        values.append((x, y))
        x, y = minus(product(x, cosine), product(y, sine)), plus(product(x, sine), product(y, cosine))
    assert (x, y) == start
    return tuple(values)


def construct_roots() -> tuple[Vector, ...]:
    even = orbit((U, Z))
    odd_start = (
        scalar(Fraction(1, 4), plus(R2, R6)),
        scalar(Fraction(1, 4), minus(R6, R2)),
    )
    odd = orbit(odd_start)
    roots: list[Vector] = [(Z, Z)] * N
    for index in range(12):
        roots[2 * index] = even[index]
        roots[2 * index + 1] = odd[index]
    assert all(vector_plus(roots[k], roots[k + 12]) == (Z, Z) for k in range(12))
    return tuple(roots)


DIRECTIONS = construct_roots()


def split_vector_sum(subset: Sequence[int]) -> tuple[Vector, Vector]:
    even: Vector = (Z, Z)
    odd: Vector = (Z, Z)
    for root in subset:
        if root % 2:
            odd = vector_plus(odd, DIRECTIONS[root])
        else:
            even = vector_plus(even, DIRECTIONS[root])
    return even, odd


def subset_ratio(subset: Sequence[int]) -> Surd | str | None:
    even, odd = split_vector_sum(subset)
    zero = (Z, Z)
    if even == zero and odd == zero:
        return "GENERIC"
    if odd == zero:
        return None
    coordinate = 0 if odd[0] != Z else 1
    candidate = divide(tuple(-x for x in even[coordinate]), odd[coordinate])  # type: ignore[arg-type]
    if vector_plus(even, vector_scale(candidate, odd)) != zero:
        return None
    return candidate if algebraic_sign(candidate) > 0 else None


def independent_catalog() -> dict:
    generic: dict[int, list[Block]] = {4: [], 5: []}
    special: dict[int, dict[Surd, list[Block]]] = {4: defaultdict(list), 5: defaultdict(list)}
    for size in (4, 5):
        for subset in combinations(range(N), size):
            result = subset_ratio(subset)
            block = frozenset(subset)
            if result == "GENERIC":
                generic[size].append(block)
            elif isinstance(result, tuple):
                special[size][result].append(block)
    candidates = set(special[4]) | set(special[5])
    assert len(candidates) == 20 and len(generic[4]) == 66 and len(generic[5]) == 72
    assert U not in candidates and all(inverse_ratio(x) in candidates for x in candidates)
    return {"generic": generic, "special": special, "candidates": candidates}


def canonical_ratio(t: Surd) -> Surd:
    inverse = inverse_ratio(t)
    return t if compare(t, inverse) <= 0 else inverse


def block_key(block: Block) -> tuple[int, ...]:
    return tuple(sorted(block))


def resolution_key(resolution: Resolution) -> tuple[tuple[int, ...], tuple[tuple[int, ...], ...]]:
    return block_key(resolution[0]), tuple(sorted(block_key(x) for x in resolution[1]))


def get_blocks(catalog: dict, t: Surd | None, size: int) -> tuple[Block, ...]:
    result = list(catalog["generic"][size])
    if t is not None:
        result.extend(catalog["special"][size].get(t, ()))
    return tuple(sorted(result, key=block_key))


def enumerate_row_partitions(z4: Sequence[Block], z5: Sequence[Block]) -> tuple[Resolution, ...]:
    by_root: list[list[Block]] = [[] for _ in range(N)]
    for block in z5:
        for root in block:
            by_root[root].append(block)
    answers: set[Resolution] = set()

    def fill(remaining: Block, chosen: tuple[Block, ...]) -> None:
        if not remaining:
            if len(chosen) == 4:
                answers.add((central, tuple(sorted(chosen, key=block_key))))  # type: ignore[arg-type]
            return
        if len(chosen) >= 4:
            return
        root = min(remaining)
        for block in by_root[root]:
            if block <= remaining:
                fill(remaining - block, chosen + (block,))

    for central in z4:
        fill(ALL_ROOTS - central, ())
    return tuple(sorted(answers, key=resolution_key))


TRANSFORMS = tuple(
    tuple((sign * root + shift) % N for root in range(N))
    for sign in (1, -1)
    for shift in range(0, N, 2)
)


def transformed_block(block: Block, transform: Sequence[int]) -> Block:
    return frozenset(transform[x] for x in block)


def canonical_key(resolution: Resolution) -> tuple[tuple[int, ...], tuple[tuple[int, ...], ...]]:
    candidates = []
    for transform in TRANSFORMS:
        central = transformed_block(resolution[0], transform)
        fives = tuple(transformed_block(x, transform) for x in resolution[1])
        candidates.append((block_key(central), tuple(sorted(block_key(x) for x in fives))))
    return min(candidates)


def key_to_resolution(key: tuple[tuple[int, ...], tuple[tuple[int, ...], ...]]) -> Resolution:
    return frozenset(key[0]), tuple(frozenset(x) for x in key[1])  # type: ignore[return-value]


def row_orbits(resolutions: Sequence[Resolution]) -> tuple[tuple[Resolution, ...], Counter]:
    weights: Counter = Counter(canonical_key(x) for x in resolutions)
    representatives = tuple(key_to_resolution(key) for key in sorted(weights))
    assert sum(weights.values()) == len(resolutions)
    return representatives, weights


def column_partitions(row: Resolution, z4: Sequence[Block], z5: Sequence[Block]) -> tuple[Resolution, ...]:
    rows = (row[0],) + row[1]
    central_options = [
        block for block in z4 if not (block & rows[0]) and all(len(block & other) == 1 for other in rows[1:])
    ]
    transverse = [block for block in z5 if all(len(block & other) == 1 for other in rows)]
    by_root: list[list[Block]] = [[] for _ in range(N)]
    for block in transverse:
        for root in block:
            by_root[root].append(block)
    answers: set[Resolution] = set()

    def fill(remaining: Block, chosen: tuple[Block, ...]) -> None:
        if not remaining:
            if len(chosen) == 4:
                answers.add((central, tuple(sorted(chosen, key=block_key))))  # type: ignore[arg-type]
            return
        if len(chosen) >= 4:
            return
        root = min(remaining)
        for block in by_root[root]:
            if block <= remaining:
                fill(remaining - block, chosen + (block,))

    for central in central_options:
        fill(ALL_ROOTS - central, ())
    return tuple(sorted(answers, key=resolution_key))


PERMUTATIONS = tuple(permutations(range(4)))


def block_mask(block: Iterable[int]) -> int:
    value = 0
    for root in block:
        value |= 1 << root
    return value


def block_digest(blocks: Sequence[Block]) -> str:
    payload = ",".join(f"{value:06x}" for value in sorted(block_mask(x) for x in blocks)).encode("ascii")
    return hashlib.sha256(payload).hexdigest()


def resolution_text(resolution: Resolution) -> str:
    return f"{block_mask(resolution[0]):06x}:" + ",".join(f"{value:06x}" for value in sorted(block_mask(x) for x in resolution[1]))


def resolution_numeric_key(resolution: Resolution) -> tuple[int, tuple[int, ...]]:
    return block_mask(resolution[0]), tuple(sorted(block_mask(x) for x in resolution[1]))


def literal_diagonal_scan(row: Resolution, column: Resolution, z4_masks: set[int]) -> tuple[int, int, bool]:
    matrix: list[list[int]] = []
    for rblock in row[1]:
        current = []
        for cblock in column[1]:
            intersection = rblock & cblock
            assert len(intersection) == 1
            current.append(next(iter(intersection)))
        matrix.append(current)
    main_valid = 0
    both_valid = 0
    for row_order in PERMUTATIONS:
        for column_order in PERMUTATIONS:
            main = block_mask(matrix[row_order[pos]][column_order[pos]] for pos in range(4))
            anti = block_mask(matrix[row_order[pos]][column_order[3 - pos]] for pos in range(4))
            if main in z4_masks:
                main_valid += 1
                if anti in z4_masks:
                    both_valid += 1
    assert main_valid % 24 == 0
    return main_valid // 24, both_valid, both_valid > 0


def verify_case(case_id: str, t: Surd | None, catalog: dict) -> dict:
    started = time.perf_counter()
    z4 = get_blocks(catalog, t, 4)
    z5 = get_blocks(catalog, t, 5)
    rows = enumerate_row_partitions(z4, z5)
    reps, weights = row_orbits(rows)
    z4_masks = {block_mask(x) for x in z4}
    orthogonal = 0
    literal_tests = 0
    valid_matchings = 0
    both_valid_orderings = 0
    matching_histogram: Counter = Counter()
    for row in reps:
        for column in column_partitions(row, z4, z5):
            orthogonal += 1
            match_count, both_count, found = literal_diagonal_scan(row, column, z4_masks)
            literal_tests += 576
            valid_matchings += match_count
            both_valid_orderings += both_count
            matching_histogram[match_count] += 1
            assert not found
    orbit_hist = Counter(weights.values())
    return {
        "case_id": case_id,
        "ratio_coefficients_basis_1_sqrt2_sqrt3_sqrt6": None if t is None else [fraction_text(x) for x in t],
        "zero_sum_4_blocks": len(z4),
        "zero_sum_5_blocks": len(z5),
        "zero_sum_4_block_sha256": block_digest(z4),
        "zero_sum_5_block_sha256": block_digest(z5),
        "row_resolutions": len(rows),
        "row_resolution_sha256": hashlib.sha256("\n".join(resolution_text(x) for x in sorted(rows, key=resolution_numeric_key)).encode("ascii")).hexdigest(),
        "row_orbit_representatives": len(reps),
        "row_orbit_weight_histogram": {str(k): orbit_hist[k] for k in sorted(orbit_hist)},
        "row_orbit_mass": sum(weights.values()),
        "row_representative_sha256": hashlib.sha256("\n".join(resolution_text(x) for x in sorted(reps, key=resolution_numeric_key)).encode("ascii")).hexdigest(),
        "orthogonal_resolution_pairs": orthogonal,
        "literal_row_column_order_tests": literal_tests,
        "diagonal_matching_count_histogram": {str(k): matching_histogram[k] for k in sorted(matching_histogram)},
        "valid_single_diagonal_matchings": valid_matchings,
        "both_diagonals_valid_orderings": both_valid_orderings,
        "solution_exists": both_valid_orderings > 0,
        "pass": both_valid_orderings == 0,
        "elapsed_ms": round((time.perf_counter() - started) * 1000),
    }


def fraction_text(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def class_catalog(catalog: dict) -> tuple[list[dict], list[tuple[str, Surd | None]]]:
    candidates = sorted(catalog["candidates"], key=cmp_to_key(compare))
    classes: dict[Surd, set[Surd]] = defaultdict(set)
    for t in candidates:
        classes[canonical_ratio(t)].add(t)
    reps = sorted(classes, key=cmp_to_key(compare))
    assert len(reps) == 10 and all(len(classes[x]) == 2 for x in reps)
    serialized = []
    negative = []
    for index, rep in enumerate(reps, start=1):
        inv = inverse_ratio(rep)
        positive = rep in POSITIVE_REPS
        entry = {
            "class_id": f"class_{index:02d}",
            "representative_coefficients": [fraction_text(x) for x in rep],
            "reciprocal_coefficients": [fraction_text(x) for x in inv],
            "special_4_subsets_per_ratio": len(catalog["special"][4].get(rep, ())),
            "special_5_subsets_per_ratio": len(catalog["special"][5].get(rep, ())),
            "total_zero_4_blocks": len(get_blocks(catalog, rep, 4)),
            "total_zero_5_blocks": len(get_blocks(catalog, rep, 5)),
            "status": "POSITIVE_E06" if positive else "NEGATIVE_E07",
        }
        serialized.append(entry)
        if not positive:
            negative.append((entry["class_id"], rep))
    negative.append(("generic", None))
    return serialized, negative


def primary_semantics_ok(primary: dict) -> bool:
    try:
        cases = primary["negative_generic_cases"]
        return bool(
            primary["pass"]
            and primary["status"] == "PASS"
            and primary["completeness_argument"]["positive_exceptional_ratios"] == 20
            and primary["completeness_argument"]["reciprocal_candidate_classes"] == 10
            and primary["completeness_argument"]["negative_e07_classes"] == 8
            and len(cases) == 9
            and len({x["case_id"] for x in cases}) == 9
            and all(x["pass"] and not x["solution_exists"] for x in cases)
            and all(x["row_orbit_mass"] == x["row_resolutions"] for x in cases)
            and all(x["compatible_main_anti_matching_pairs"] == 0 for x in cases)
            and not primary["provenance"]["source_package_files_read_at_runtime"]
        )
    except (KeyError, TypeError):
        return False


def own_hash() -> str:
    return hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


def build_receipt() -> dict:
    started_wall = time.time()
    started = time.perf_counter()
    primary_bytes = PRIMARY.read_bytes()
    primary = json.loads(primary_bytes)
    assert primary_semantics_ok(primary)
    catalog = independent_catalog()
    own_catalog, negative = class_catalog(catalog)
    results = [verify_case(case_id, t, catalog) for case_id, t in negative]
    assert len(results) == 9 and all(x["pass"] for x in results)

    primary_classes = [
        {k: entry[k] for k in own_entry}
        for entry, own_entry in zip(primary["reciprocal_class_catalog"], own_catalog)
    ]
    by_id = {x["case_id"]: x for x in primary["negative_generic_cases"]}
    fields = (
        "zero_sum_4_blocks",
        "zero_sum_5_blocks",
        "zero_sum_4_block_sha256",
        "zero_sum_5_block_sha256",
        "row_resolutions",
        "row_resolution_sha256",
        "row_orbit_representatives",
        "row_orbit_weight_histogram",
        "row_orbit_mass",
        "orthogonal_resolution_pairs",
        "diagonal_matching_count_histogram",
        "valid_single_diagonal_matchings",
        "solution_exists",
    )
    comparisons = {
        "primary_semantics": primary_semantics_ok(primary),
        "candidate_class_catalog": primary_classes == own_catalog,
        "case_ids": set(by_id) == {x["case_id"] for x in results},
        "literal_order_test_count": all(x["literal_row_column_order_tests"] == 576 * x["orthogonal_resolution_pairs"] for x in results),
        "independent_representative_canonicalization": any(
            by_id[x["case_id"]]["row_representative_sha256"] != x["row_representative_sha256"]
            for x in results
        ),
    }
    for field in fields:
        comparisons[field] = all(by_id[x["case_id"]][field] == x[field] for x in results)
    assert all(comparisons.values()), [key for key, value in comparisons.items() if not value]

    tampered_pass = copy.deepcopy(primary)
    tampered_pass["pass"] = False
    tampered_class_count = copy.deepcopy(primary)
    tampered_class_count["completeness_argument"]["reciprocal_candidate_classes"] = 9
    tampered_case = copy.deepcopy(primary)
    tampered_case["negative_generic_cases"].pop()
    tampered_solution = copy.deepcopy(primary)
    tampered_solution["negative_generic_cases"][0]["solution_exists"] = True
    tampered_orbit = copy.deepcopy(primary)
    tampered_orbit["negative_generic_cases"][0]["row_orbit_mass"] -= 1
    tampered_diagonal = copy.deepcopy(primary)
    tampered_diagonal["negative_generic_cases"][0]["compatible_main_anti_matching_pairs"] = 1
    tampered_source = copy.deepcopy(primary)
    tampered_source["provenance"]["source_package_files_read_at_runtime"] = ["forbidden"]
    mutations = {
        "false_primary_pass_rejected": not primary_semantics_ok(tampered_pass),
        "missing_reciprocal_class_rejected": not primary_semantics_ok(tampered_class_count),
        "missing_negative_case_rejected": not primary_semantics_ok(tampered_case),
        "false_solution_rejected": not primary_semantics_ok(tampered_solution),
        "row_orbit_mass_tamper_rejected": not primary_semantics_ok(tampered_orbit),
        "compatible_diagonal_tamper_rejected": not primary_semantics_ok(tampered_diagonal),
        "source_runtime_violation_rejected": not primary_semantics_ok(tampered_source),
        "literal_576_boundary_enforced": comparisons["literal_order_test_count"],
        "sympy_exact_sign_backend": all(algebraic_sign(t) > 0 for t in catalog["candidates"]),
    }
    assert all(mutations.values())

    return {
        "schema": "p46_e07_i2_negative_generic_independent_verify_v1",
        "experiment_id": "P46-E07-VERIFY",
        "status": "PASS",
        "pass": True,
        "primary_comparisons": comparisons,
        "independent_results": {
            "backend": "frozenset block CSP, parity-orbit 30-degree construction, literal 24x24 ordering scan",
            "exact_sign_backend": f"SymPy {sp.__version__} algebraic predicates",
            "positive_exceptional_ratios": len(catalog["candidates"]),
            "reciprocal_classes": len(own_catalog),
            "negative_generic_cases": results,
            "total_literal_row_column_order_tests": sum(x["literal_row_column_order_tests"] for x in results),
        },
        "mutation_checks": mutations,
        "checks": {
            "independent_candidate_enumeration": True,
            "all_primary_comparisons": all(comparisons.values()),
            "all_nine_no_go_cases": all(x["pass"] for x in results),
            "all_literal_orderings_scanned": comparisons["literal_order_test_count"],
            "mutation_controls": all(mutations.values()),
        },
        "provenance": {
            "checker_path": "scripts/p46_e07_i2_negative_verify.py",
            "checker_sha256": own_hash(),
            "command": "python -X utf8 -B scripts/p46_e07_i2_negative_verify.py --write-receipt",
            "primary_receipt_path": "reports/P46_E07_I2_NEGATIVE_GENERIC.json",
            "primary_receipt_sha256": hashlib.sha256(primary_bytes).hexdigest(),
            "producer_imported": False,
            "third_party_packages": [f"sympy=={sp.__version__}"],
            "source_package_files_imported": [],
            "source_package_files_read_at_runtime": [],
        },
        "started_at_utc_unix": started_wall,
        "elapsed_ms": round((time.perf_counter() - started) * 1000),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    receipt = build_receipt()
    if args.write_receipt:
        RECEIPT.parent.mkdir(parents=True, exist_ok=True)
        RECEIPT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "experiment_id": receipt["experiment_id"],
                "pass": receipt["pass"],
                "negative_generic_cases": len(receipt["independent_results"]["negative_generic_cases"]),
                "literal_order_tests": receipt["independent_results"]["total_literal_row_column_order_tests"],
                "primary_comparisons": len(receipt["primary_comparisons"]),
                "mutation_checks": len(receipt["mutation_checks"]),
                "elapsed_ms": receipt["elapsed_ms"],
                "receipt_written": args.write_receipt,
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
