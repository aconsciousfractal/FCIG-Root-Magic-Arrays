#!/usr/bin/env python3
"""Exact P46-E19 classification of the positive I2(12) solution orbits.

The program is self-contained.  It reconstructs the four locked alternating-
length carriers in Q(sqrt(2),sqrt(3)), exhausts the two representatives up to
reciprocity, proves reciprocal set transport, and classifies every normalized
root-magic 5x5 square under D_12 x Gamma_5.  No earlier P46 module or source-
package implementation is imported.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import platform
import sys
import time
from collections import Counter, defaultdict
from datetime import datetime, timezone
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Iterable, Iterator, Sequence


PROJECT = Path(__file__).resolve().parents[1]
REPORT = PROJECT / "reports" / "P46_E19_S8D_I2_POSITIVE_ORBITS.json"
THEOREM_SOURCE = PROJECT / "paper" / "sections" / "05_dihedral_classification.tex"
NORMALIZATION = PROJECT / "NORMALIZATION_LOCK.md"
E06_REPORT = PROJECT / "reports" / "P46_E06_I2_POSITIVE_CASES.json"
E07_REPORT = PROJECT / "reports" / "P46_E07_I2_NEGATIVE_GENERIC.json"

N = 24
CENTER = 24
ALL = (1 << N) - 1
NONCENTRAL = (0, 1, 3, 4)
REVERSAL = (4, 3, 2, 1, 0)
ROWS = tuple(tuple(5 * row + column for column in range(5)) for row in range(5))
COLUMNS = tuple(tuple(5 * row + column for row in range(5)) for column in range(5))
DIAGONALS = (
    tuple(6 * index for index in range(5)),
    tuple(5 * index + 4 - index for index in range(5)),
)
LINES = ROWS + COLUMNS + DIAGONALS
LINE_SETS = tuple(frozenset(line) for line in LINES)
PERM4 = tuple(itertools.permutations(range(4)))

Elt = tuple[Fraction, Fraction, Fraction, Fraction]
Vec = tuple[Elt, Elt]
Resolution = tuple[int, tuple[int, int, int, int]]
Action = tuple[int, ...]

ZERO: Elt = (Fraction(0),) * 4
ONE: Elt = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
SQRT2: Elt = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
SQRT3: Elt = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
SQRT6: Elt = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))

RATIO_PAIRS = (
    {
        "pair_id": "sine_15_30",
        "low": (Fraction(0), Fraction(-1, 2), Fraction(0), Fraction(1, 2)),
        "low_expression": "(sqrt(6)-sqrt(2))/2",
        "high": (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2)),
        "high_expression": "(sqrt(6)+sqrt(2))/2",
    },
    {
        "pair_id": "sine_45_60",
        "low": (Fraction(0), Fraction(0), Fraction(0), Fraction(1, 3)),
        "low_expression": "sqrt(6)/3",
        "high": (Fraction(0), Fraction(0), Fraction(0), Fraction(1, 2)),
        "high_expression": "sqrt(6)/2",
    },
)

E06_WITNESSES = {
    "sine_15_30": (
        (16, 3, 5, 14, 2),
        (9, 4, 11, 18, 21),
        (1, 12, -1, 0, 13),
        (22, 15, 23, 7, 10),
        (8, 20, 17, 6, 19),
    ),
    "sine_45_60": (
        (18, 16, 5, 2, 9),
        (8, 3, 11, 19, 20),
        (1, 0, -1, 12, 13),
        (10, 7, 23, 15, 22),
        (21, 14, 17, 4, 6),
    ),
}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_hash(value: object) -> str:
    raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def square_set_hash(squares: Iterable[bytes]) -> str:
    digest = hashlib.sha256()
    for square in sorted(squares):
        digest.update(square)
    return digest.hexdigest()


def block_set_hash(blocks: Iterable[int]) -> str:
    return hashlib.sha256(",".join(f"{mask:06x}" for mask in sorted(blocks)).encode("ascii")).hexdigest()


def eadd(left: Elt, right: Elt) -> Elt:
    return tuple(a + b for a, b in zip(left, right))  # type: ignore[return-value]


def esub(left: Elt, right: Elt) -> Elt:
    return tuple(a - b for a, b in zip(left, right))  # type: ignore[return-value]


def escale(scalar: Fraction, value: Elt) -> Elt:
    return tuple(scalar * coefficient for coefficient in value)  # type: ignore[return-value]


def emul(left: Elt, right: Elt) -> Elt:
    a0, a2, a3, a6 = left
    b0, b2, b3, b6 = right
    return (
        a0 * b0 + 2 * a2 * b2 + 3 * a3 * b3 + 6 * a6 * b6,
        a0 * b2 + a2 * b0 + 3 * (a3 * b6 + a6 * b3),
        a0 * b3 + a3 * b0 + 2 * (a2 * b6 + a6 * b2),
        a0 * b6 + a6 * b0 + a2 * b3 + a3 * b2,
    )


def einv(value: Elt) -> Elt:
    if value == ZERO:
        raise ZeroDivisionError
    conjugates = (
        (value[0], -value[1], value[2], -value[3]),
        (value[0], value[1], -value[2], -value[3]),
        (value[0], -value[1], -value[2], value[3]),
    )
    numerator = emul(emul(conjugates[0], conjugates[1]), conjugates[2])
    norm = emul(value, numerator)
    assert norm[1:] == (0, 0, 0) and norm[0]
    return escale(Fraction(1, 1) / norm[0], numerator)


def ftext(value: Fraction) -> str:
    return str(value.numerator) if value.denominator == 1 else f"{value.numerator}/{value.denominator}"


def eserialize(value: Elt) -> list[str]:
    return [ftext(coefficient) for coefficient in value]


def vadd(left: Vec, right: Vec) -> Vec:
    return eadd(left[0], right[0]), eadd(left[1], right[1])


def vscale(scalar: Elt, value: Vec) -> Vec:
    return emul(scalar, value[0]), emul(scalar, value[1])


def vsum(values: Iterable[Vec]) -> Vec:
    total: Vec = (ZERO, ZERO)
    for value in values:
        total = vadd(total, value)
    return total


def unit_roots() -> tuple[Vec, ...]:
    cosine = escale(Fraction(1, 4), eadd(SQRT2, SQRT6))
    sine = escale(Fraction(1, 4), esub(SQRT6, SQRT2))
    roots = []
    x, y = ONE, ZERO
    for _ in range(N):
        roots.append((x, y))
        x, y = esub(emul(x, cosine), emul(y, sine)), eadd(emul(x, sine), emul(y, cosine))
    assert (x, y) == (ONE, ZERO)
    return tuple(roots)


UNIT_ROOTS = unit_roots()


def carrier(ratio: Elt) -> tuple[Vec, ...]:
    return tuple(root if exponent % 2 == 0 else vscale(ratio, root) for exponent, root in enumerate(UNIT_ROOTS))


def rotate_15(value: Vec) -> Vec:
    cosine = escale(Fraction(1, 4), eadd(SQRT2, SQRT6))
    sine = escale(Fraction(1, 4), esub(SQRT6, SQRT2))
    x, y = value
    return esub(emul(x, cosine), emul(y, sine)), eadd(emul(x, sine), emul(y, cosine))


def make_mask(indices: Iterable[int]) -> int:
    mask = 0
    for index in indices:
        mask |= 1 << index
    return mask


def mask_indices(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def transform_mask(mask: int, action: Sequence[int]) -> int:
    return make_mask(action[index] for index in mask_indices(mask))


def zero_blocks(roots: Sequence[Vec], size: int) -> tuple[int, ...]:
    zero: Vec = (ZERO, ZERO)
    return tuple(
        make_mask(subset)
        for subset in itertools.combinations(range(N), size)
        if vsum(roots[index] for index in subset) == zero
    )


def generic_block(mask: int) -> bool:
    even: Vec = (ZERO, ZERO)
    odd: Vec = (ZERO, ZERO)
    for index in mask_indices(mask):
        if index % 2:
            odd = vadd(odd, UNIT_ROOTS[index])
        else:
            even = vadd(even, UNIT_ROOTS[index])
    return even == (ZERO, ZERO) and odd == (ZERO, ZERO)


def enumerate_resolutions(z4: Sequence[int], z5: Sequence[int]) -> tuple[Resolution, ...]:
    by_root: list[list[int]] = [[] for _ in range(N)]
    for block in z5:
        for root in mask_indices(block):
            by_root[root].append(block)

    @lru_cache(maxsize=None)
    def covers(remaining: int, needed: int) -> tuple[tuple[int, ...], ...]:
        if needed == 0:
            return ((),) if remaining == 0 else ()
        if remaining.bit_count() != 5 * needed:
            return ()
        root = (remaining & -remaining).bit_length() - 1
        answers = []
        for block in by_root[root]:
            if block & remaining == block:
                for tail in covers(remaining ^ block, needed - 1):
                    answers.append(tuple(sorted((block,) + tail)))
        return tuple(sorted(set(answers)))

    output: set[Resolution] = set()
    for central in z4:
        for fives in covers(ALL ^ central, 4):
            output.add((central, fives))  # type: ignore[arg-type]
    return tuple(sorted(output))


VALUE_ACTIONS = tuple(
    (f"{'r' if sign == 1 else 's'}{amount:02d}", tuple((sign * k + 2 * amount) % N for k in range(N)))
    for sign in (1, -1)
    for amount in range(12)
)


def canonical_resolution(resolution: Resolution) -> Resolution:
    central, fives = resolution
    return min(
        (
            transform_mask(central, action),
            tuple(sorted(transform_mask(block, action) for block in fives)),
        )
        for _, action in VALUE_ACTIONS
    )  # type: ignore[return-value]


def resolution_orbits(resolutions: Sequence[Resolution]) -> tuple[tuple[Resolution, ...], Counter]:
    weights: Counter = Counter(canonical_resolution(resolution) for resolution in resolutions)
    assert sum(weights.values()) == len(resolutions)
    return tuple(sorted(weights)), weights


def orthogonal_columns(row: Resolution, z4: Sequence[int], z5: Sequence[int]) -> tuple[Resolution, ...]:
    row_blocks = (row[0],) + row[1]
    central_candidates = tuple(
        block for block in z4
        if not (block & row_blocks[0])
        and all((block & other).bit_count() == 1 for other in row_blocks[1:])
    )
    transversals = tuple(
        block for block in z5 if all((block & other).bit_count() == 1 for other in row_blocks)
    )
    by_root: list[list[int]] = [[] for _ in range(N)]
    for block in transversals:
        for root in mask_indices(block):
            by_root[root].append(block)

    @lru_cache(maxsize=None)
    def covers(remaining: int, needed: int) -> tuple[tuple[int, ...], ...]:
        if needed == 0:
            return ((),) if remaining == 0 else ()
        root = (remaining & -remaining).bit_length() - 1
        answers = []
        for block in by_root[root]:
            if block & remaining == block:
                for tail in covers(remaining ^ block, needed - 1):
                    answers.append(tuple(sorted((block,) + tail)))
        return tuple(sorted(set(answers)))

    output: set[Resolution] = set()
    for central in central_candidates:
        for fives in covers(ALL ^ central, 4):
            output.add((central, fives))  # type: ignore[arg-type]
    return tuple(sorted(output))


def positioned(resolution: Resolution, order: Sequence[int]) -> tuple[int, ...]:
    blocks = [0] * 5
    blocks[2] = resolution[0]
    for position, block_index in zip(NONCENTRAL, order):
        blocks[position] = resolution[1][block_index]
    return tuple(blocks)


def intersection_square(rows: Sequence[int], columns: Sequence[int]) -> bytes:
    values = []
    for row in range(5):
        for column in range(5):
            intersection = rows[row] & columns[column]
            if row == column == 2:
                assert intersection == 0
                values.append(CENTER)
            else:
                assert intersection.bit_count() == 1
                values.append(intersection.bit_length() - 1)
    return bytes(values)


def line_mask(square: bytes, line: Sequence[int]) -> int:
    return make_mask(square[position] for position in line if square[position] != CENTER)


def diagonal_matchings(row: Resolution, column: Resolution, z4: set[int]) -> tuple[tuple[int, ...], ...]:
    matrix = tuple(
        tuple((rblock & cblock).bit_length() - 1 for cblock in column[1])
        for rblock in row[1]
    )
    return tuple(
        permutation for permutation in PERM4
        if make_mask(matrix[i][permutation[i]] for i in range(4)) in z4
    )


def relative_tau(first: Sequence[int], second: Sequence[int]) -> tuple[int, ...]:
    inverse = [0] * 4
    for row, column in enumerate(first):
        inverse[column] = row
    return tuple(inverse[second[row]] for row in range(4))


def double_transposition(permutation: Sequence[int]) -> bool:
    return all(permutation[i] != i and permutation[permutation[i]] == i for i in range(4))


@lru_cache(maxsize=None)
def compatible_row_orders(tau: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    return tuple(
        order for order in PERM4
        if all(order[3 - slot] == tau[order[slot]] for slot in range(4))
    )


def reconstruct_squares(ratio: Elt) -> dict[str, object]:
    roots = carrier(ratio)
    z4, z5 = zero_blocks(roots, 4), zero_blocks(roots, 5)
    z4set = set(z4)
    resolutions = enumerate_resolutions(z4, z5)
    representatives, weights = resolution_orbits(resolutions)
    representative_squares: set[bytes] = set()
    orthogonal_pairs = 0
    single_matchings = 0
    compatible_ordered_matching_pairs = 0
    accepted_block_orders = 0
    matching_histogram: Counter = Counter()

    for row in representatives:
        columns = orthogonal_columns(row, z4, z5)
        orthogonal_pairs += len(columns)
        for column in columns:
            matchings = diagonal_matchings(row, column, z4set)
            matching_histogram[len(matchings)] += 1
            single_matchings += len(matchings)
            for main in matchings:
                for anti in matchings:
                    if main == anti:
                        continue
                    tau = relative_tau(main, anti)
                    if not double_transposition(tau):
                        continue
                    compatible_ordered_matching_pairs += 1
                    row_orders = compatible_row_orders(tau)
                    assert len(row_orders) == 8
                    for row_order in row_orders:
                        column_order = tuple(main[row_index] for row_index in row_order)
                        square = intersection_square(positioned(row, row_order), positioned(column, column_order))
                        assert all(line_mask(square, diagonal) in z4set for diagonal in DIAGONALS)
                        representative_squares.add(square)
                        accepted_block_orders += 1

    squares = {
        transform_values(square, action)
        for square in representative_squares
        for _, action in VALUE_ACTIONS
    }
    return {
        "roots": roots,
        "z4": z4,
        "z5": z5,
        "resolutions": resolutions,
        "resolution_representatives": representatives,
        "resolution_weights": weights,
        "orthogonal_pairs": orthogonal_pairs,
        "literal_block_order_universe": orthogonal_pairs * 24 * 24,
        "single_diagonal_matchings": single_matchings,
        "matching_histogram": matching_histogram,
        "compatible_ordered_matching_pairs": compatible_ordered_matching_pairs,
        "accepted_block_orders": accepted_block_orders,
        "representative_squares": representative_squares,
        "squares": squares,
    }


def grid_actions() -> tuple[tuple[str, Action], ...]:
    sigmas = tuple(
        permutation for permutation in itertools.permutations(range(5))
        if permutation[2] == 2
        and all(permutation[REVERSAL[i]] == REVERSAL[permutation[i]] for i in range(5))
    )
    actions = set()
    for sigma in sigmas:
        for flip in (False, True):
            tau = tuple(REVERSAL[sigma[index]] if flip else sigma[index] for index in range(5))
            for swap in (False, True):
                image = []
                for row in range(5):
                    for column in range(5):
                        new_row, new_column = sigma[row], tau[column]
                        if swap:
                            new_row, new_column = new_column, new_row
                        image.append(5 * new_row + new_column)
                actions.add(tuple(image))
    return tuple((f"g{index:02d}", action) for index, action in enumerate(sorted(actions)))


GRID_ACTIONS = grid_actions()


def valid_grid_action(action: Sequence[int]) -> bool:
    return (
        len(action) == 25
        and set(action) == set(range(25))
        and action[12] == 12
        and {frozenset(action[position] for position in line) for line in LINES} == set(LINE_SETS)
    )


def transform_values(square: bytes, action: Sequence[int]) -> bytes:
    return bytes(CENTER if value == CENTER else action[value] for value in square)


def transform_positions(square: bytes, action: Sequence[int]) -> bytes:
    output = bytearray(25)
    for old, new in enumerate(action):
        output[new] = square[old]
    return bytes(output)


def root_magic(square: bytes, z4: set[int], z5: set[int]) -> bool:
    return (
        len(square) == 25
        and square[12] == CENTER
        and sorted(value for value in square if value != CENTER) == list(range(N))
        and all(line_mask(square, line) in (z4 if len(line) == 5 and 12 in line else z5) for line in LINES)
    )


def shift_square(square: bytes, amount: int = 1) -> bytes:
    return bytes(CENTER if value == CENTER else (value + amount) % N for value in square)


def grid_from_e06(pair_id: str) -> bytes:
    return bytes(CENTER if value == -1 else value for row in E06_WITNESSES[pair_id] for value in row)


def structural_profile(square: bytes) -> tuple[tuple[int, int, int], tuple[tuple[int, int], ...]]:
    masks = tuple(line_mask(square, line) for line in LINES)
    generic = tuple(generic_block(mask) for mask in masks)
    row_generic = sum(generic[:5])
    column_generic = sum(generic[5:10])
    diagonal_generic = sum(generic[10:])
    parity = tuple(sorted((mask.bit_count(), sum(index % 2 for index in mask_indices(mask))) for mask in masks))
    return (min(row_generic, column_generic), max(row_generic, column_generic), diagonal_generic), parity


def orbit_classification(squares: set[bytes]) -> dict[str, object]:
    unseen = set(squares)
    records = []
    while unseen:
        seed = min(unseen)
        orbit = {
            transform_values(transform_positions(seed, grid_action), value_action)
            for _, grid_action in GRID_ACTIONS
            for _, value_action in VALUE_ACTIONS
        }
        if not orbit <= squares:
            raise AssertionError("joint action left the root-magic universe")
        unseen -= orbit
        normal = min(orbit)
        stabilizer = [
            [value_id, grid_id]
            for grid_id, grid_action in GRID_ACTIONS
            for value_id, value_action in VALUE_ACTIONS
            if transform_values(transform_positions(normal, grid_action), value_action) == normal
        ]
        generic_profile, parity_profile = structural_profile(normal)
        records.append({
            "normal_form_hex": normal.hex(),
            "normal_form_grid": [
                [-1 if value == CENTER else value for value in normal[5 * row:5 * row + 5]]
                for row in range(5)
            ],
            "orbit_size": len(orbit),
            "stabilizer_order": len(stabilizer),
            "stabilizer_elements_value_then_grid": stabilizer,
            "generic_line_profile_unordered_rows_columns_then_diagonals": list(generic_profile),
            "line_size_odd_count_multiset": [list(item) for item in parity_profile],
        })
    records.sort(key=lambda record: record["normal_form_hex"])
    manifest = "\n".join(record["normal_form_hex"] for record in records).encode("ascii")
    return {
        "orbit_count": len(records),
        "orbit_size_histogram": {str(k): v for k, v in sorted(Counter(record["orbit_size"] for record in records).items())},
        "stabilizer_order_histogram": {str(k): v for k, v in sorted(Counter(record["stabilizer_order"] for record in records).items())},
        "generic_profile_histogram": {
            str(key): value for key, value in sorted(Counter(tuple(record["generic_line_profile_unordered_rows_columns_then_diagonals"]) for record in records).items())
        },
        "normal_form_manifest_sha256": hashlib.sha256(manifest).hexdigest(),
        "normal_forms": records,
    }


def compact_case(data: dict[str, object]) -> dict[str, object]:
    z4 = data["z4"]
    z5 = data["z5"]
    resolutions = data["resolutions"]
    representatives = data["resolution_representatives"]
    weights = data["resolution_weights"]
    representative_squares = data["representative_squares"]
    squares = data["squares"]
    matching_histogram = data["matching_histogram"]
    assert isinstance(z4, tuple) and isinstance(z5, tuple)
    assert isinstance(resolutions, tuple) and isinstance(representatives, tuple)
    assert isinstance(weights, Counter) and isinstance(representative_squares, set)
    assert isinstance(squares, set) and isinstance(matching_histogram, Counter)
    return {
        "zero_sum_4_blocks": len(z4),
        "zero_sum_5_blocks": len(z5),
        "zero_sum_4_block_sha256": block_set_hash(z4),
        "zero_sum_5_block_sha256": block_set_hash(z5),
        "row_resolutions": len(resolutions),
        "row_resolution_orbits": len(representatives),
        "row_orbit_mass": sum(weights.values()),
        "row_orbit_weight_histogram": {str(k): v for k, v in sorted(Counter(weights.values()).items())},
        "representative_orthogonal_pairs": data["orthogonal_pairs"],
        "literal_24x24_block_order_universe": data["literal_block_order_universe"],
        "valid_single_diagonal_matchings": data["single_diagonal_matchings"],
        "diagonal_matching_count_histogram": {str(k): v for k, v in sorted(matching_histogram.items())},
        "compatible_ordered_diagonal_pairs": data["compatible_ordered_matching_pairs"],
        "accepted_block_orders_via_eight_realizations": data["accepted_block_orders"],
        "deduplicated_representative_squares": len(representative_squares),
        "complete_squares": len(squares),
        "complete_square_set_sha256": square_set_hash(squares),
        "value_orbits": len({min(transform_values(square, action) for _, action in VALUE_ACTIONS) for square in squares}),
    }


def build_receipt(command: str) -> dict[str, object]:
    started = datetime.now(timezone.utc).isoformat()
    clock = time.perf_counter()
    pair_results = []
    all_checks = []
    all_mutations = []

    shift_action = tuple((index + 1) % N for index in range(N))
    for pair in RATIO_PAIRS:
        pair_id = pair["pair_id"]
        low = pair["low"]
        high = pair["high"]
        assert isinstance(pair_id, str) and isinstance(low, tuple) and isinstance(high, tuple)
        low_data = reconstruct_squares(low)
        low_roots = low_data["roots"]
        low_z4 = low_data["z4"]
        low_z5 = low_data["z5"]
        low_squares = low_data["squares"]
        assert isinstance(low_roots, tuple) and isinstance(low_z4, tuple) and isinstance(low_z5, tuple)
        assert isinstance(low_squares, set)

        high_roots = carrier(high)
        high_z4, high_z5 = zero_blocks(high_roots, 4), zero_blocks(high_roots, 5)
        high_squares = {shift_square(square) for square in low_squares}
        reciprocal_pointwise = all(
            high_roots[(index + 1) % N] == vscale(einv(low), rotate_15(low_roots[index]))
            for index in range(N)
        )
        shifted_blocks_equal = (
            {transform_mask(mask, shift_action) for mask in low_z4} == set(high_z4)
            and {transform_mask(mask, shift_action) for mask in low_z5} == set(high_z5)
        )
        low_orbits = orbit_classification(low_squares)
        high_orbits = orbit_classification(high_squares)
        correspondence = []
        high_normal_by_square = {
            square: record["normal_form_hex"]
            for record in high_orbits["normal_forms"]
            for square in {
                transform_values(transform_positions(bytes.fromhex(record["normal_form_hex"]), grid_action), value_action)
                for _, grid_action in GRID_ACTIONS for _, value_action in VALUE_ACTIONS
            }
        }
        for record in low_orbits["normal_forms"]:
            shifted = shift_square(bytes.fromhex(record["normal_form_hex"]))
            correspondence.append([record["normal_form_hex"], high_normal_by_square[shifted]])
        correspondence.sort()
        witness = grid_from_e06(pair_id)

        checks = {
            "ratio_product_is_one": emul(low, high) == ONE,
            "pointwise_reciprocal_linear_transfer": reciprocal_pointwise,
            "reciprocal_zero_block_sets_equal_after_shift": shifted_blocks_equal,
            "low_row_orbit_mass_reconciles": sum(low_data["resolution_weights"].values()) == len(low_data["resolutions"]),
            "all_low_squares_root_magic": all(root_magic(square, set(low_z4), set(low_z5)) for square in low_squares),
            "all_high_squares_root_magic": all(root_magic(square, set(high_z4), set(high_z5)) for square in high_squares),
            "e06_low_witness_in_complete_universe": witness in low_squares,
            "e06_shifted_witness_in_reciprocal_universe": shift_square(witness) in high_squares,
            "joint_orbit_union_mass_low": sum(int(size) * count for size, count in low_orbits["orbit_size_histogram"].items()) == len(low_squares),
            "joint_orbit_union_mass_high": sum(int(size) * count for size, count in high_orbits["orbit_size_histogram"].items()) == len(high_squares),
            "reciprocal_orbit_count_and_stabilizers_equal": (
                low_orbits["orbit_size_histogram"] == high_orbits["orbit_size_histogram"]
                and low_orbits["stabilizer_order_histogram"] == high_orbits["stabilizer_order_histogram"]
            ),
            "reciprocal_orbit_correspondence_is_bijective": (
                len(correspondence) == len({left for left, _ in correspondence}) == len({right for _, right in correspondence})
            ),
        }
        all_checks.extend(checks.values())
        mutation_checks = {
            "unshifted_low_universe_differs_from_high": low_squares != high_squares,
            "odd_shift_is_not_fixed_ratio_value_action": shift_action not in {action for _, action in VALUE_ACTIONS},
            "parity_swapping_rotation_not_silently_admitted": all(action[index] % 2 == index % 2 for _, action in VALUE_ACTIONS for index in range(N)),
            "single_normal_form_does_not_cover_case": len(low_orbits["normal_forms"]) > 1,
            "count_only_not_used_for_reciprocity": shifted_blocks_equal and reciprocal_pointwise,
            "false_free_action_rejected_when_stabilizers_exist": pair_id != "sine_45_60" or set(low_orbits["stabilizer_order_histogram"]) == {"1", "2", "4"},
        }
        all_mutations.extend(mutation_checks.values())
        pair_results.append({
            "pair_id": pair_id,
            "low_ratio": {"expression": pair["low_expression"], "coefficients_basis_1_sqrt2_sqrt3_sqrt6": eserialize(low)},
            "high_ratio": {"expression": pair["high_expression"], "coefficients_basis_1_sqrt2_sqrt3_sqrt6": eserialize(high)},
            "low_case": compact_case(low_data),
            "high_case": {
                "zero_sum_4_blocks": len(high_z4),
                "zero_sum_5_blocks": len(high_z5),
                "zero_sum_4_block_sha256": block_set_hash(high_z4),
                "zero_sum_5_block_sha256": block_set_hash(high_z5),
                "complete_squares": len(high_squares),
                "complete_square_set_sha256": square_set_hash(high_squares),
                "completeness_bridge": "inverse exponent shift maps every high-ratio solution into the exhaustively reconstructed low-ratio universe",
            },
            "low_orbit_classification": low_orbits,
            "high_orbit_classification": high_orbits,
            "reciprocal_orbit_correspondence_sha256": canonical_hash(correspondence),
            "reciprocal_orbit_correspondence": correspondence,
            "checks": checks,
            "mutation_checks": mutation_checks,
        })

    expected = {
        "sine_15_30": {"squares": 110592, "orbits": 144, "sizes": {"768": 144}, "stabilizers": {"1": 144}},
        "sine_45_60": {"squares": 25344, "orbits": 38, "sizes": {"192": 4, "384": 4, "768": 30}, "stabilizers": {"1": 30, "2": 4, "4": 4}},
    }
    census_checks = {}
    for result in pair_results:
        target = expected[result["pair_id"]]
        low_case = result["low_case"]
        low_orbits = result["low_orbit_classification"]
        census_checks[result["pair_id"]] = (
            low_case["complete_squares"] == target["squares"]
            and low_orbits["orbit_count"] == target["orbits"]
            and low_orbits["orbit_size_histogram"] == target["sizes"]
            and low_orbits["stabilizer_order_histogram"] == target["stabilizers"]
        )
    all_checks.extend(census_checks.values())
    mutation_checks = {
        "moved_center_grid_action_rejected": not valid_grid_action(tuple([12] + list(range(1, 12)) + [0] + list(range(13, 25)))),
        "value_group_has_exact_order_24": len({action for _, action in VALUE_ACTIONS}) == 24,
        "grid_group_has_exact_order_32": len({action for _, action in GRID_ACTIONS}) == 32,
        "all_grid_actions_preserve_the_twelve_lines": all(valid_grid_action(action) for _, action in GRID_ACTIONS),
        "all_pair_mutations_reject": all(all_mutations),
    }
    checks = {
        "two_reciprocal_pairs_cover_four_ratios": len(pair_results) == 2,
        "typed_joint_group_order_768": len(VALUE_ACTIONS) * len(GRID_ACTIONS) == 768,
        "all_pair_checks": all(all_checks),
        "exact_census_targets": all(census_checks.values()),
        "mutation_controls": all(mutation_checks.values()),
    }
    passed = all(checks.values())
    elapsed_ms = int((time.perf_counter() - clock) * 1000)
    return {
        "schema": "p46.e19.s8d_i2_positive_orbits.v1",
        "project_id": "P46",
        "experiment_id": "P46-E19",
        "route_id": "S8D",
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "decision": "PASS_I2_POSITIVE_ORBIT_CLASSIFICATION" if passed else "FAIL_S8D_I2_ORBIT_GATE",
        "scope": "Complete orbit classification of normalized root-magic 5x5 squares at the four E06/E07 positive I2(12) ratios.",
        "started_utc": started,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_ms": elapsed_ms,
        "command": command,
        "environment": {
            "python": sys.version.split()[0],
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "arithmetic": "exact Q(sqrt(2),sqrt(3)) coefficients, integer masks and finite permutations",
            "random_seed": None,
            "third_party_packages": [],
        },
        "inputs": {
            "checker": "scripts/p46_e19_s8d_i2_positive_orbits.py",
            "checker_sha256": sha256(Path(__file__)),
            "theorem_source": "paper/sections/05_dihedral_classification.tex",
            "theorem_source_sha256": sha256(THEOREM_SOURCE),
            "normalization_lock": "NORMALIZATION_LOCK.md",
            "normalization_lock_sha256": sha256(NORMALIZATION),
            "e06_receipt": "reports/P46_E06_I2_POSITIVE_CASES.json",
            "e06_receipt_sha256": sha256(E06_REPORT),
            "e07_receipt": "reports/P46_E07_I2_NEGATIVE_GENERIC.json",
            "e07_receipt_sha256": sha256(E07_REPORT),
            "earlier_p46_modules_imported": [],
            "source_package_files_read_at_runtime": [],
        },
        "theorem_contract": {
            "value_group": "parity-preserving I2(12) dihedral action k -> +/-k+2a, order 24",
            "grid_group": "Gamma_5 preserving rows, columns, both diagonals and the centre, order 32",
            "joint_group_order": 768,
            "reciprocal_transport": "k -> k+1 maps the full t universe bijectively to the full 1/t universe and conjugates the fixed-ratio action",
            "classification": "144 free orbits for the sine_15_30 pair; 38 orbits with stabilizer orders 1,2,4 for the sine_45_60 pair",
        },
        "value_action_catalog": [
            {"id": action_id, "permutation": list(action)} for action_id, action in VALUE_ACTIONS
        ],
        "grid_action_catalog": [
            {"id": action_id, "permutation": list(action)} for action_id, action in GRID_ACTIONS
        ],
        "pair_results": pair_results,
        "census_checks": census_checks,
        "checks": checks,
        "mutation_checks": mutation_checks,
        "non_claims": [
            "novelty, priority or firstness",
            "a hand-only classification without an exhaustive finite step",
            "identification of the I2 value action with Aut(D4)",
            "classification for any ratio outside the four E06/E07 values",
            "classification for another grid order, another carrier or unrestricted affine extremality",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    command = "python -X utf8 -B scripts/p46_e19_s8d_i2_positive_orbits.py"
    if args.write_receipt:
        command += " --write-receipt"
    receipt = build_receipt(command)
    if args.write_receipt and receipt["pass"]:
        REPORT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({
        "experiment_id": receipt["experiment_id"],
        "decision": receipt["decision"],
        "pass": receipt["pass"],
        "pair_census": {
            result["pair_id"]: {
                "squares_per_ratio": result["low_case"]["complete_squares"],
                "joint_orbits_per_ratio": result["low_orbit_classification"]["orbit_count"],
                "orbit_sizes": result["low_orbit_classification"]["orbit_size_histogram"],
                "stabilizers": result["low_orbit_classification"]["stabilizer_order_histogram"],
            }
            for result in receipt["pair_results"]
        },
        "mutations": sum(len(result["mutation_checks"]) for result in receipt["pair_results"]) + len(receipt["mutation_checks"]),
        "receipt_written": bool(args.write_receipt and receipt["pass"]),
    }, indent=2, sort_keys=True))
    if not receipt["pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
