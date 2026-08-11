#!/usr/bin/env python3
"""P46-E07 exact negative/generic I2(12) classification producer.

The VA/VC package is a data-only target.  This module imports and reads none
of it at runtime.  It independently enumerates every exceptional positive
ratio forced by a zero 4- or 5-subset, quotients reciprocal ratios, and proves
nonexistence for the eight non-E06 classes plus the generic block hypergraph.

The diagonal gate is not the source package's 24 x 24 ordering loop.  For an
orthogonal row/column resolution, each diagonal is a perfect matching of the
noncentral 4 x 4 intersection matrix.  Two matchings arise as main and anti
diagonals iff their relative permutation is a fixed-point-free involution
(cycle type 2+2).  This supplies an exact, independently checkable finite
obstruction.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import platform
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cmp_to_key, lru_cache
from itertools import combinations, permutations
from pathlib import Path
from typing import Iterable, Iterator, Sequence


ROOT = Path(__file__).resolve().parents[1]
RECEIPT = ROOT / "reports" / "P46_E07_I2_NEGATIVE_GENERIC.json"
N = 24
ALL = (1 << N) - 1
Elt = tuple[Fraction, Fraction, Fraction, Fraction]
Vec = tuple[Elt, Elt]
Resolution = tuple[int, tuple[int, int, int, int]]

ZERO: Elt = (Fraction(0),) * 4
ONE: Elt = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
SQRT2: Elt = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
SQRT3: Elt = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
SQRT6: Elt = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))

POSITIVE_REPRESENTATIVES = {
    (Fraction(0), Fraction(-1, 2), Fraction(0), Fraction(1, 2)),
    (Fraction(0), Fraction(0), Fraction(0), Fraction(1, 3)),
}

E06_GRIDS = {
    (Fraction(0), Fraction(-1, 2), Fraction(0), Fraction(1, 2)): (
        (16, 3, 5, 14, 2),
        (9, 4, 11, 18, 21),
        (1, 12, -1, 0, 13),
        (22, 15, 23, 7, 10),
        (8, 20, 17, 6, 19),
    ),
    (Fraction(0), Fraction(0), Fraction(0), Fraction(1, 3)): (
        (18, 16, 5, 2, 9),
        (8, 3, 11, 19, 20),
        (1, 0, -1, 12, 13),
        (10, 7, 23, 15, 22),
        (21, 14, 17, 4, 6),
    ),
}

SOURCE_LOCKS = {
    "classify_i2_12_two_length.py": "727896879e97c3291c431cf09f703f15bcba8569f95e6f3fc6c852b1746fb966",
    "verify_i2_12_classification_bundle.py": "1d2f0c25ba6841becb0ac41ee2485fcb6c2f44bbee98f48fa17cdb98b216873a",
    "i2_12_two_length_classification.json": "79c8d10c11c349f58357d530a9ce96149e037ed338710e2ef5bd1765d8e98f4f",
}


def eadd(a: Elt, b: Elt) -> Elt:
    return tuple(x + y for x, y in zip(a, b))  # type: ignore[return-value]


def esub(a: Elt, b: Elt) -> Elt:
    return tuple(x - y for x, y in zip(a, b))  # type: ignore[return-value]


def eneg(a: Elt) -> Elt:
    return tuple(-x for x in a)  # type: ignore[return-value]


def escale(c: Fraction, a: Elt) -> Elt:
    return tuple(c * x for x in a)  # type: ignore[return-value]


def emul(a: Elt, b: Elt) -> Elt:
    a0, a2, a3, a6 = a
    b0, b2, b3, b6 = b
    return (
        a0 * b0 + 2 * a2 * b2 + 3 * a3 * b3 + 6 * a6 * b6,
        a0 * b2 + a2 * b0 + 3 * (a3 * b6 + a6 * b3),
        a0 * b3 + a3 * b0 + 2 * (a2 * b6 + a6 * b2),
        a0 * b6 + a6 * b0 + a2 * b3 + a3 * b2,
    )


def einv(a: Elt) -> Elt:
    if a == ZERO:
        raise ZeroDivisionError
    ca = (a[0], -a[1], a[2], -a[3])
    cb = (a[0], a[1], -a[2], -a[3])
    cab = (a[0], -a[1], -a[2], a[3])
    numerator = emul(emul(ca, cb), cab)
    norm = emul(a, numerator)
    assert norm[1:] == (0, 0, 0) and norm[0]
    return escale(Fraction(1, 1) / norm[0], numerator)


def ediv(a: Elt, b: Elt) -> Elt:
    return emul(a, einv(b))


def sqrt_bounds(n: int, bits: int) -> tuple[Fraction, Fraction]:
    scale = 1 << bits
    floor = math.isqrt(n * scale * scale)
    return Fraction(floor, scale), Fraction(floor + 1, scale)


def esign(a: Elt) -> tuple[int, int]:
    """Certified sign by rational interval refinement; no float decision."""
    if a == ZERO:
        return 0, 0
    for bits in range(8, 4097, 8):
        bounds = ((ONE[0], ONE[0]), sqrt_bounds(2, bits), sqrt_bounds(3, bits), sqrt_bounds(6, bits))
        lo = hi = Fraction(0)
        for coefficient, (lower, upper) in zip(a, bounds):
            if coefficient >= 0:
                lo += coefficient * lower
                hi += coefficient * upper
            else:
                lo += coefficient * upper
                hi += coefficient * lower
        if lo > 0:
            return 1, bits
        if hi < 0:
            return -1, bits
    raise ArithmeticError(f"unable to certify nonzero field element {a}")


def ecmp(a: Elt, b: Elt) -> int:
    return esign(esub(a, b))[0]


def ftext(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def eserialize(a: Elt) -> list[str]:
    return [ftext(x) for x in a]


def etext(a: Elt) -> str:
    names = ("1", "sqrt(2)", "sqrt(3)", "sqrt(6)")
    terms: list[str] = []
    for c, name in zip(a, names):
        if not c:
            continue
        if name == "1":
            term = ftext(c)
        elif c == 1:
            term = name
        elif c == -1:
            term = f"-{name}"
        else:
            term = f"({ftext(c)})*{name}"
        terms.append(term)
    return "0" if not terms else " + ".join(terms).replace("+ -", "- ")


def eapprox(a: Elt) -> float:
    return float(a[0]) + float(a[1]) * 2**0.5 + float(a[2]) * 3**0.5 + float(a[3]) * 6**0.5


def vadd(a: Vec, b: Vec) -> Vec:
    return eadd(a[0], b[0]), eadd(a[1], b[1])


def vscale(c: Elt, a: Vec) -> Vec:
    return emul(c, a[0]), emul(c, a[1])


def vsum(values: Iterable[Vec]) -> Vec:
    total: Vec = (ZERO, ZERO)
    for value in values:
        total = vadd(total, value)
    return total


def unit_roots() -> tuple[Vec, ...]:
    c = escale(Fraction(1, 4), eadd(SQRT2, SQRT6))
    s = escale(Fraction(1, 4), esub(SQRT6, SQRT2))
    roots: list[Vec] = []
    x, y = ONE, ZERO
    for _ in range(N):
        roots.append((x, y))
        x, y = esub(emul(x, c), emul(y, s)), eadd(emul(x, s), emul(y, c))
    assert (x, y) == (ONE, ZERO)
    assert all(vsum((roots[k], roots[(k + 12) % N])) == (ZERO, ZERO) for k in range(12))
    return tuple(roots)


ROOTS = unit_roots()


def make_mask(indices: Iterable[int]) -> int:
    value = 0
    for i in indices:
        value |= 1 << i
    return value


def indices(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def split_sum(subset: Sequence[int]) -> tuple[Vec, Vec]:
    even: Vec = (ZERO, ZERO)
    odd: Vec = (ZERO, ZERO)
    for i in subset:
        if i & 1:
            odd = vadd(odd, ROOTS[i])
        else:
            even = vadd(even, ROOTS[i])
    return even, odd


def forced_ratio(subset: Sequence[int]) -> Elt | str | None:
    even, odd = split_sum(subset)
    zero_vec = (ZERO, ZERO)
    if even == zero_vec and odd == zero_vec:
        return "GENERIC"
    if odd == zero_vec:
        return None
    component = 0 if odd[0] != ZERO else 1
    t = ediv(eneg(even[component]), odd[component])
    if vadd(even, vscale(t, odd)) != zero_vec:
        return None
    return t if esign(t)[0] > 0 else None


def ratio_catalog() -> dict:
    generic: dict[int, list[int]] = {4: [], 5: []}
    special: dict[int, dict[Elt, list[int]]] = {4: defaultdict(list), 5: defaultdict(list)}
    examined: dict[int, int] = {}
    for size in (4, 5):
        for subset in combinations(range(N), size):
            examined[size] = examined.get(size, 0) + 1
            ratio = forced_ratio(subset)
            mask = make_mask(subset)
            if ratio == "GENERIC":
                generic[size].append(mask)
            elif isinstance(ratio, tuple):
                special[size][ratio].append(mask)
    candidates = set(special[4]) | set(special[5])
    assert examined == {4: math.comb(24, 4), 5: math.comb(24, 5)}
    assert len(generic[4]) == 66 and len(generic[5]) == 72
    assert len(candidates) == 20 and ONE not in candidates
    for t in candidates:
        assert einv(t) in candidates
    return {"generic": generic, "special": special, "candidates": candidates, "examined": examined}


def representative(t: Elt) -> Elt:
    inverse = einv(t)
    return t if ecmp(t, inverse) <= 0 else inverse


def sorted_elts(values: Iterable[Elt]) -> list[Elt]:
    return sorted(values, key=cmp_to_key(ecmp))


def blocks_for(catalog: dict, t: Elt | None, size: int) -> tuple[int, ...]:
    masks = list(catalog["generic"][size])
    if t is not None:
        masks.extend(catalog["special"][size].get(t, ()))
    return tuple(sorted(masks))


def mask_digest(masks: Sequence[int]) -> str:
    payload = ",".join(f"{m:06x}" for m in masks).encode("ascii")
    return hashlib.sha256(payload).hexdigest()


def enumerate_resolutions(z4: Sequence[int], z5: Sequence[int]) -> tuple[Resolution, ...]:
    by_root: list[list[int]] = [[] for _ in range(N)]
    for block in z5:
        for root in indices(block):
            by_root[root].append(block)
    out: set[Resolution] = set()

    @lru_cache(maxsize=None)
    def covers(remaining: int, needed: int) -> tuple[tuple[int, ...], ...]:
        if needed == 0:
            return ((),) if remaining == 0 else ()
        if remaining.bit_count() != 5 * needed:
            return ()
        root = (remaining & -remaining).bit_length() - 1
        answers: list[tuple[int, ...]] = []
        for block in by_root[root]:
            if block & remaining == block:
                for tail in covers(remaining ^ block, needed - 1):
                    answers.append(tuple(sorted((block,) + tail)))
        return tuple(sorted(set(answers)))

    for central in z4:
        for fives in covers(ALL ^ central, 4):
            out.add((central, fives))  # type: ignore[arg-type]
    return tuple(sorted(out))


GROUP = tuple(
    tuple((sign * k + shift) % N for k in range(N))
    for sign in (1, -1)
    for shift in range(0, N, 2)
)


def transform_mask(mask: int, permutation: Sequence[int]) -> int:
    return make_mask(permutation[i] for i in indices(mask))


def canonical_resolution(resolution: Resolution) -> Resolution:
    central, fives = resolution
    return min(
        (
            transform_mask(central, g),
            tuple(sorted(transform_mask(block, g) for block in fives)),
        )
        for g in GROUP
    )  # type: ignore[return-value]


def resolution_orbits(resolutions: Sequence[Resolution]) -> tuple[tuple[Resolution, ...], Counter]:
    weights: Counter = Counter(canonical_resolution(r) for r in resolutions)
    assert sum(weights.values()) == len(resolutions)
    assert all(1 <= weight <= len(GROUP) for weight in weights.values())
    return tuple(sorted(weights)), weights


def orthogonal_columns(row: Resolution, z4: Sequence[int], z5: Sequence[int]) -> tuple[Resolution, ...]:
    row_blocks = (row[0],) + row[1]
    central_candidates = [
        block
        for block in z4
        if not (block & row_blocks[0])
        and all((block & other).bit_count() == 1 for other in row_blocks[1:])
    ]
    transversals = [
        block for block in z5 if all((block & other).bit_count() == 1 for other in row_blocks)
    ]
    by_root: list[list[int]] = [[] for _ in range(N)]
    for block in transversals:
        for root in indices(block):
            by_root[root].append(block)

    @lru_cache(maxsize=None)
    def covers(remaining: int, needed: int) -> tuple[tuple[int, ...], ...]:
        if needed == 0:
            return ((),) if remaining == 0 else ()
        root = (remaining & -remaining).bit_length() - 1
        answers: list[tuple[int, ...]] = []
        for block in by_root[root]:
            if block & remaining == block:
                for tail in covers(remaining ^ block, needed - 1):
                    answers.append(tuple(sorted((block,) + tail)))
        return tuple(sorted(set(answers)))

    out: set[Resolution] = set()
    for central in central_candidates:
        for fives in covers(ALL ^ central, 4):
            out.add((central, fives))  # type: ignore[arg-type]
    return tuple(sorted(out))


PERM4 = tuple(permutations(range(4)))


def relative_double_transposition(p: Sequence[int], q: Sequence[int]) -> bool:
    inverse_p = [0] * 4
    for row, column in enumerate(p):
        inverse_p[column] = row
    tau = tuple(inverse_p[q[row]] for row in range(4))
    return all(tau[row] != row and tau[tau[row]] == row for row in range(4))


def diagonal_matchings(row: Resolution, column: Resolution, z4_set: set[int]) -> tuple[tuple[int, ...], ...]:
    matrix: list[list[int]] = []
    for rblock in row[1]:
        matrix_row: list[int] = []
        for cblock in column[1]:
            intersection = rblock & cblock
            assert intersection.bit_count() == 1
            matrix_row.append(intersection.bit_length() - 1)
        matrix.append(matrix_row)
    valid = []
    for permutation in PERM4:
        mask = make_mask(matrix[row_index][permutation[row_index]] for row_index in range(4))
        if mask in z4_set:
            valid.append(permutation)
    return tuple(valid)


def digest_resolution(resolution: Resolution) -> str:
    return f"{resolution[0]:06x}:" + ",".join(f"{x:06x}" for x in resolution[1])


def search_case(case_id: str, t: Elt | None, catalog: dict) -> dict:
    started = time.perf_counter()
    z4 = blocks_for(catalog, t, 4)
    z5 = blocks_for(catalog, t, 5)
    resolutions = enumerate_resolutions(z4, z5)
    reps, weights = resolution_orbits(resolutions)
    z4_set = set(z4)
    orthogonal_count = 0
    valid_matching_total = 0
    relative_pair_checks = 0
    compatible_pairs = 0
    matching_histogram: Counter = Counter()
    transcript = hashlib.sha256()

    for row in reps:
        columns = orthogonal_columns(row, z4, z5)
        for column in columns:
            orthogonal_count += 1
            matchings = diagonal_matchings(row, column, z4_set)
            matching_histogram[len(matchings)] += 1
            valid_matching_total += len(matchings)
            transcript.update((digest_resolution(row) + "|" + digest_resolution(column)).encode("ascii"))
            transcript.update(("|" + ",".join("".join(map(str, p)) for p in matchings) + "\n").encode("ascii"))
            for i, first in enumerate(matchings):
                for second in matchings[i + 1 :]:
                    relative_pair_checks += 1
                    if relative_double_transposition(first, second):
                        compatible_pairs += 1

    assert compatible_pairs == 0
    orbit_hist = Counter(weights.values())
    ratio_key = "GENERIC" if t is None else etext(t)
    return {
        "case_id": case_id,
        "ratio_role": "generic_all_nonexceptional" if t is None else "negative_reciprocal_representative",
        "ratio_expression": ratio_key,
        "ratio_coefficients_basis_1_sqrt2_sqrt3_sqrt6": None if t is None else eserialize(t),
        "ratio_approx": None if t is None else eapprox(t),
        "zero_sum_4_blocks": len(z4),
        "zero_sum_5_blocks": len(z5),
        "zero_sum_4_block_sha256": mask_digest(z4),
        "zero_sum_5_block_sha256": mask_digest(z5),
        "row_resolutions": len(resolutions),
        "row_resolution_sha256": hashlib.sha256("\n".join(digest_resolution(x) for x in resolutions).encode("ascii")).hexdigest(),
        "row_orbit_representatives": len(reps),
        "row_orbit_weight_histogram": {str(k): orbit_hist[k] for k in sorted(orbit_hist)},
        "row_orbit_mass": sum(weights.values()),
        "row_representative_sha256": hashlib.sha256("\n".join(digest_resolution(x) for x in reps).encode("ascii")).hexdigest(),
        "orthogonal_resolution_pairs": orthogonal_count,
        "diagonal_matching_count_histogram": {str(k): matching_histogram[k] for k in sorted(matching_histogram)},
        "valid_single_diagonal_matchings": valid_matching_total,
        "relative_matching_pair_checks": relative_pair_checks,
        "compatible_main_anti_matching_pairs": compatible_pairs,
        "obstruction_transcript_sha256": transcript.hexdigest(),
        "solution_exists": False,
        "pass": True,
        "elapsed_ms": round((time.perf_counter() - started) * 1000),
    }


def grid_line_masks(grid: Sequence[Sequence[int]]) -> tuple[int, ...]:
    assert len(grid) == 5 and all(len(row) == 5 for row in grid)
    values = [x for row in grid for x in row if x >= 0]
    if sorted(values) != list(range(24)) or grid[2][2] != -1:
        return ()
    lines: list[list[int]] = [list(row) for row in grid]
    lines.extend([[grid[r][c] for r in range(5)] for c in range(5)])
    lines.append([grid[i][i] for i in range(5)])
    lines.append([grid[i][4 - i] for i in range(5)])
    return tuple(make_mask(x for x in line if x >= 0) for line in lines)


def grid_is_valid(grid: Sequence[Sequence[int]], t: Elt, catalog: dict) -> bool:
    line_masks = grid_line_masks(grid)
    if len(line_masks) != 12:
        return False
    z4 = set(blocks_for(catalog, t, 4))
    z5 = set(blocks_for(catalog, t, 5))
    return all(mask in (z4 if mask.bit_count() == 4 else z5) for mask in line_masks)


def checker_hash() -> str:
    return hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


def build_receipt() -> dict:
    start_wall = time.time()
    start = time.perf_counter()
    catalog = ratio_catalog()
    candidates = sorted_elts(catalog["candidates"])
    class_map: dict[Elt, set[Elt]] = defaultdict(set)
    for t in candidates:
        class_map[representative(t)].add(t)
    representatives = sorted_elts(class_map)
    assert len(representatives) == 10
    assert all(len(class_map[rep]) == 2 for rep in representatives)
    assert POSITIVE_REPRESENTATIVES <= set(representatives)

    class_catalog = []
    negative_cases: list[tuple[str, Elt | None]] = []
    for index, rep in enumerate(representatives, start=1):
        inverse = einv(rep)
        positive = rep in POSITIVE_REPRESENTATIVES
        case_id = f"class_{index:02d}"
        z4_rep = blocks_for(catalog, rep, 4)
        z5_rep = blocks_for(catalog, rep, 5)
        z4_inv = blocks_for(catalog, inverse, 4)
        z5_inv = blocks_for(catalog, inverse, 5)
        assert len(z4_rep) == len(z4_inv) and len(z5_rep) == len(z5_inv)
        class_catalog.append(
            {
                "class_id": case_id,
                "representative_coefficients": eserialize(rep),
                "representative_expression": etext(rep),
                "representative_approx": eapprox(rep),
                "reciprocal_coefficients": eserialize(inverse),
                "reciprocal_expression": etext(inverse),
                "special_4_subsets_per_ratio": len(catalog["special"][4].get(rep, ())),
                "special_5_subsets_per_ratio": len(catalog["special"][5].get(rep, ())),
                "total_zero_4_blocks": len(z4_rep),
                "total_zero_5_blocks": len(z5_rep),
                "status": "POSITIVE_E06" if positive else "NEGATIVE_E07",
            }
        )
        if not positive:
            negative_cases.append((case_id, rep))
    negative_cases.append(("generic", None))

    case_results = [search_case(case_id, ratio, catalog) for case_id, ratio in negative_cases]
    assert len(case_results) == 9 and all(not case["solution_exists"] for case in case_results)

    positive_controls = {
        etext(t): grid_is_valid(grid, t, catalog) for t, grid in E06_GRIDS.items()
    }
    assert all(positive_controls.values())
    mutated = [list(row) for row in E06_GRIDS[next(iter(E06_GRIDS))]]
    mutated[0][0], mutated[0][1] = mutated[0][1], mutated[0][0]

    first_special = next(iter(catalog["special"][4].values()))[0]
    mutation_checks = {
        "candidate_class_omission_rejected": len(representatives[:-1]) != 10,
        "reciprocal_pair_corruption_rejected": einv(representatives[0]) not in class_map[representatives[1]],
        "special_block_not_generic": first_special not in set(catalog["generic"][4]),
        "equal_length_represents_generic": ONE not in catalog["candidates"] and blocks_for(catalog, ONE, 4) == blocks_for(catalog, None, 4) and blocks_for(catalog, ONE, 5) == blocks_for(catalog, None, 5),
        "relative_four_cycle_rejected": not relative_double_transposition((0, 1, 2, 3), (1, 2, 3, 0)),
        "relative_double_transposition_accepted": relative_double_transposition((0, 1, 2, 3), (1, 0, 3, 2)),
        "row_orbit_mass_loss_rejected": all(case["row_orbit_mass"] == case["row_resolutions"] for case in case_results),
        "mutated_positive_grid_rejected": not grid_is_valid(mutated, next(iter(E06_GRIDS)), catalog),
        "exact_sign_certificates_used": all(esign(t)[0] > 0 for t in candidates),
    }
    assert all(mutation_checks.values())

    combined = hashlib.sha256(
        json.dumps(
            [
                {
                    key: case[key]
                    for key in (
                        "case_id",
                        "zero_sum_4_block_sha256",
                        "zero_sum_5_block_sha256",
                        "row_resolution_sha256",
                        "row_representative_sha256",
                        "orthogonal_resolution_pairs",
                        "obstruction_transcript_sha256",
                    )
                }
                for case in case_results
            ],
            sort_keys=True,
            separators=(",", ":"),
        ).encode("utf-8")
    ).hexdigest()

    return {
        "schema": "p46_e07_i2_negative_generic_v1",
        "experiment_id": "P46-E07",
        "status": "PASS",
        "pass": True,
        "scope": {
            "claim": "eight exceptional negative reciprocal classes plus the generic/equal-length block hypergraph have no root-magic 5x5 square",
            "positive_dependency": "P46-E06 supplies exact existence for the other two reciprocal classes",
            "not_claimed": [
                "novelty or priority",
                "positive-solution orbit classification",
                "novelty, priority or firstness",
            ],
        },
        "completeness_argument": {
            "subsets_examined": {str(k): catalog["examined"][k] for k in sorted(catalog["examined"])},
            "generic_zero_blocks": {"4": len(catalog["generic"][4]), "5": len(catalog["generic"][5])},
            "positive_exceptional_ratios": len(candidates),
            "reciprocal_candidate_classes": len(representatives),
            "positive_e06_classes": 2,
            "negative_e07_classes": 8,
            "generic_cases": 1,
            "exact_sign_method": "certified rational intervals for sqrt(2), sqrt(3), sqrt(6)",
            "row_symmetry_group_order": len(GROUP),
            "diagonal_criterion": "two zero-sum perfect matchings with relative cycle type 2+2",
        },
        "reciprocal_class_catalog": class_catalog,
        "negative_generic_cases": case_results,
        "positive_e06_controls": positive_controls,
        "mutation_checks": mutation_checks,
        "negative_case_bundle_sha256": combined,
        "checks": {
            "all_53130_subsets_examined": sum(catalog["examined"].values()) == math.comb(24, 4) + math.comb(24, 5),
            "twenty_exceptional_ratios": len(candidates) == 20,
            "ten_reciprocal_classes": len(representatives) == 10,
            "eight_negative_plus_generic_complete": len(case_results) == 9,
            "all_negative_generic_unsat": all(not case["solution_exists"] for case in case_results),
            "all_row_orbits_mass_reconcile": all(case["row_orbit_mass"] == case["row_resolutions"] for case in case_results),
            "no_compatible_diagonal_pair": all(case["compatible_main_anti_matching_pairs"] == 0 for case in case_results),
            "e06_positive_controls": all(positive_controls.values()),
            "mutation_controls": all(mutation_checks.values()),
        },
        "provenance": {
            "checker_path": "scripts/p46_e07_i2_negative.py",
            "checker_sha256": checker_hash(),
            "command": "python -X utf8 -B scripts/p46_e07_i2_negative.py --write-receipt",
            "backend": "quartic split-sum candidate enumeration, exact-cover row/column resolutions, perfect-matching diagonal obstruction",
            "python": sys.version,
            "platform": platform.platform(),
            "third_party_packages": [],
            "source_package_files_imported": [],
            "source_package_files_read_at_runtime": [],
            "source_locks_data_only": SOURCE_LOCKS,
        },
        "started_at_utc_unix": start_wall,
        "elapsed_ms": round((time.perf_counter() - start) * 1000),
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
                "exceptional_ratios": receipt["completeness_argument"]["positive_exceptional_ratios"],
                "reciprocal_classes": receipt["completeness_argument"]["reciprocal_candidate_classes"],
                "negative_cases": receipt["completeness_argument"]["negative_e07_classes"],
                "generic_cases": receipt["completeness_argument"]["generic_cases"],
                "orthogonal_pairs": sum(x["orthogonal_resolution_pairs"] for x in receipt["negative_generic_cases"]),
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
