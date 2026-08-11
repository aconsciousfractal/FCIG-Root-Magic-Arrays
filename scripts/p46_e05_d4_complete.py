#!/usr/bin/env python3
"""Complete exact P46-E05 enumeration of D4 root-magic 5x5 squares.

The source package is data-only and is neither imported nor read at runtime.
This producer constructs the 24 D4 roots, their zero-sum blocks, the actual
root-configuration action Aut(D4), every row resolution, every row-resolution
orbit, every orthogonal column resolution over the orbit representatives, and
every diagonal-compatible representative grid.  It then expands those grids
under Aut(D4), deduplicates the labelled universe, and checks every one of the
110,592 distinct squares without a threshold or witness early exit.

Only Python's standard library and exact integer/Fraction arithmetic are used.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import platform
import sys
import time
from collections import Counter, deque
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Iterator, Sequence


PROJECT = Path(__file__).resolve().parents[1]
RECEIPT = PROJECT / "reports" / "P46_E05_D4_COMPLETE_ENUMERATION.json"
ZERO = (0, 0, 0, 0)
CENTER = 24
NONCENTRAL_POSITIONS = (0, 1, 3, 4)
EXPECTED_COUNTS = {
    "roots": 24,
    "zero_sum_4_blocks": 138,
    "zero_sum_5_blocks": 384,
    "aut_d4_order": 1152,
    "row_resolutions": 171216,
    "row_resolution_orbits": 165,
    "orthogonal_pairs_over_row_orbit_representatives": 777,
    "labelled_root_magic_squares": 110592,
}
EXPECTED_RESOLUTION_SCORE_HISTOGRAM = {
    0: 25920,
    1: 62208,
    2: 50112,
    3: 27648,
    4: 5328,
}

Vector = tuple[int, int, int, int]
Permutation = tuple[int, ...]
Resolution = tuple[int, tuple[int, int, int, int]]


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_hash(value: object) -> str:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def square_set_hash(squares: Iterable[bytes]) -> str:
    digest = hashlib.sha256()
    for square in sorted(squares):
        digest.update(square)
    return digest.hexdigest()


def root_sum(roots: Sequence[Vector], indices: Iterable[int]) -> Vector:
    total = [0, 0, 0, 0]
    for index in indices:
        root = roots[index]
        for coordinate in range(4):
            total[coordinate] += root[coordinate]
    return tuple(total)  # type: ignore[return-value]


def dot(left: Vector, right: Vector) -> int:
    return sum(a * b for a, b in zip(left, right))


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


def build_roots() -> tuple[Vector, ...]:
    roots = set()
    for first, second in itertools.combinations(range(4), 2):
        for signs in itertools.product((-1, 1), repeat=2):
            root = [0, 0, 0, 0]
            root[first], root[second] = signs
            roots.add(tuple(root))
    return tuple(sorted(roots))


ROOTS = build_roots()
ROOT_INDEX = {root: index for index, root in enumerate(ROOTS)}
ALL_ROOT_MASK = (1 << len(ROOTS)) - 1


def validate_root_carrier(roots: Sequence[Vector]) -> bool:
    root_set = set(roots)
    return (
        len(roots) == len(root_set) == 24
        and ZERO not in root_set
        and all(sum(x * x for x in root) == 2 for root in roots)
        and all(tuple(-x for x in root) in root_set for root in roots)
        and all(sum(x != 0 for x in root) == 2 for root in roots)
    )


def zero_blocks(size: int) -> tuple[int, ...]:
    return tuple(
        make_mask(indices)
        for indices in itertools.combinations(range(24), size)
        if root_sum(ROOTS, indices) == ZERO
    )


def is_primitive(mask: int) -> bool:
    indices = tuple(mask_indices(mask))
    for size in range(1, len(indices)):
        for subset in itertools.combinations(indices, size):
            if root_sum(ROOTS, subset) == ZERO:
                return False
    return True


def antipodal_pair_count(mask: int) -> int:
    indices = set(mask_indices(mask))
    return sum(ROOT_INDEX[tuple(-x for x in ROOTS[index])] in indices for index in indices) // 2


def vector_rank(indices: Sequence[int]) -> int:
    matrix = [[Fraction(x) for x in ROOTS[index]] for index in indices]
    rank = 0
    for column in range(4):
        pivot = next(
            (row for row in range(rank, len(matrix)) if matrix[row][column]),
            None,
        )
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        pivot_value = matrix[rank][column]
        matrix[rank] = [value / pivot_value for value in matrix[rank]]
        for row in range(len(matrix)):
            if row == rank or matrix[row][column] == 0:
                continue
            factor = matrix[row][column]
            matrix[row] = [
                value - factor * basis
                for value, basis in zip(matrix[row], matrix[rank])
            ]
        rank += 1
    return rank


def compose(left: Permutation, right: Permutation) -> Permutation:
    """Apply left, then right."""
    return tuple(right[left[index]] for index in range(24))


def signed_coordinate_permutations() -> set[Permutation]:
    actions: set[Permutation] = set()
    for axis_order in itertools.permutations(range(4)):
        for signs in itertools.product((-1, 1), repeat=4):
            image = []
            for root in ROOTS:
                transformed = tuple(
                    signs[row] * root[axis_order[row]] for row in range(4)
                )
                image.append(ROOT_INDEX[transformed])
            actions.add(tuple(image))
    return actions


def triality_action() -> Permutation:
    numerator = (
        (1, 1, 1, 1),
        (1, 1, -1, -1),
        (1, -1, 1, -1),
        (1, -1, -1, 1),
    )
    image = []
    for root in ROOTS:
        raw = tuple(sum(row[j] * root[j] for j in range(4)) for row in numerator)
        if any(value % 2 for value in raw):
            raise AssertionError("half-integral generator did not preserve the D4 carrier")
        image.append(ROOT_INDEX[tuple(value // 2 for value in raw)])
    return tuple(image)


def build_aut_d4() -> tuple[Permutation, ...]:
    """Generate the actual permutation action on the 24 D4 roots."""
    signed = signed_coordinate_permutations()
    identity = tuple(range(24))
    outer = triality_action()
    group = set(signed)
    queue = deque([outer])
    queued = {outer}
    while queue:
        action = queue.popleft()
        queued.discard(action)
        if action in group:
            continue
        group.add(action)
        for signed_action in signed:
            for candidate in (
                compose(action, signed_action),
                compose(signed_action, action),
            ):
                if candidate not in group and candidate not in queued:
                    queue.append(candidate)
                    queued.add(candidate)
    if identity not in group:
        raise AssertionError("Aut(D4) action lacks the identity")
    return tuple(sorted(group))


def validate_action(action: Sequence[int]) -> bool:
    if len(action) != 24 or set(action) != set(range(24)):
        return False
    return all(
        dot(ROOTS[action[i]], ROOTS[action[j]]) == dot(ROOTS[i], ROOTS[j])
        for i in range(24)
        for j in range(24)
    )


def transform_mask(mask: int, action: Sequence[int]) -> int:
    return make_mask(action[index] for index in mask_indices(mask))


def enumerate_resolutions(z4: Sequence[int], z5: Sequence[int]) -> tuple[Resolution, ...]:
    by_root: list[list[int]] = [[] for _ in range(24)]
    for block_index, block in enumerate(z5):
        for root_index in mask_indices(block):
            by_root[root_index].append(block_index)

    resolutions: list[Resolution] = []

    def covers(remaining: int, selected: tuple[int, ...]) -> Iterator[tuple[int, ...]]:
        if not remaining:
            if len(selected) == 4:
                yield tuple(sorted(selected))
            return
        if len(selected) >= 4:
            return
        options: list[int] | None = None
        for root_index in mask_indices(remaining):
            candidates = [
                block_index
                for block_index in by_root[root_index]
                if z5[block_index] & remaining == z5[block_index]
            ]
            if options is None or len(candidates) < len(options):
                options = candidates
            if not options:
                return
        assert options is not None
        for block_index in options:
            yield from covers(
                remaining ^ z5[block_index],
                selected + (block_index,),
            )

    for central_index, central in enumerate(z4):
        for cover in covers(ALL_ROOT_MASK ^ central, ()):
            resolutions.append((central_index, cover))  # type: ignore[arg-type]
    return tuple(sorted(set(resolutions)))


def transform_resolution(
    resolution: Resolution,
    action_index: int,
    map4: Sequence[Sequence[int]],
    map5: Sequence[Sequence[int]],
) -> Resolution:
    central, fives = resolution
    return (
        map4[action_index][central],
        tuple(sorted(map5[action_index][index] for index in fives)),
    )  # type: ignore[return-value]


def resolution_orbits(
    resolutions: Sequence[Resolution],
    map4: Sequence[Sequence[int]],
    map5: Sequence[Sequence[int]],
) -> tuple[tuple[Resolution, int], ...]:
    universe = set(resolutions)
    unseen = set(resolutions)
    records: list[tuple[Resolution, int]] = []
    while unseen:
        representative = min(unseen)
        orbit = {
            transform_resolution(representative, action_index, map4, map5)
            for action_index in range(len(map4))
        }
        if not orbit <= universe:
            raise AssertionError("Aut(D4) failed to preserve the resolution universe")
        unseen -= orbit
        records.append((representative, len(orbit)))
    return tuple(records)


def resolution_score(
    resolution: Resolution,
    primitive4: Sequence[bool],
    primitive5: Sequence[bool],
) -> int:
    central, fives = resolution
    return int(primitive4[central]) + sum(int(primitive5[index]) for index in fives)


def orthogonal_columns(
    row_resolution: Resolution,
    z4: Sequence[int],
    z5: Sequence[int],
) -> tuple[Resolution, ...]:
    row_central, row_fives = row_resolution
    row_blocks = (z4[row_central],) + tuple(z5[index] for index in row_fives)
    central_candidates = tuple(
        index
        for index, block in enumerate(z4)
        if not (block & row_blocks[0])
        and all((block & row_block).bit_count() == 1 for row_block in row_blocks[1:])
    )
    transversal_fives = tuple(
        index
        for index, block in enumerate(z5)
        if all((block & row_block).bit_count() == 1 for row_block in row_blocks)
    )
    by_root: list[list[int]] = [[] for _ in range(24)]
    for block_index in transversal_fives:
        for root_index in mask_indices(z5[block_index]):
            by_root[root_index].append(block_index)

    output: set[Resolution] = set()

    def cover(remaining: int, selected: tuple[int, ...]) -> None:
        if not remaining:
            if len(selected) == 4:
                output.add((central_index, tuple(sorted(selected))))  # type: ignore[arg-type]
            return
        if len(selected) >= 4:
            return
        options: list[int] | None = None
        for root_index in mask_indices(remaining):
            candidates = [
                block_index
                for block_index in by_root[root_index]
                if z5[block_index] & remaining == z5[block_index]
            ]
            if options is None or len(candidates) < len(options):
                options = candidates
            if not options:
                return
        assert options is not None
        for block_index in options:
            cover(remaining ^ z5[block_index], selected + (block_index,))

    for central_index in central_candidates:
        cover(ALL_ROOT_MASK ^ z4[central_index], ())
    return tuple(sorted(output))


def blocks_in_position_order(
    resolution: Resolution,
    order: Sequence[int],
    z4: Sequence[int],
    z5: Sequence[int],
) -> tuple[int, ...]:
    blocks = [0] * 5
    blocks[2] = z4[resolution[0]]
    for position, block_index in zip(NONCENTRAL_POSITIONS, order):
        blocks[position] = z5[block_index]
    return tuple(blocks)


def grid_from_blocks(row_blocks: Sequence[int], column_blocks: Sequence[int]) -> bytes:
    cells = []
    for row in range(5):
        for column in range(5):
            intersection = row_blocks[row] & column_blocks[column]
            if row == column == 2:
                if intersection:
                    raise AssertionError("central row and column blocks intersect")
                cells.append(CENTER)
            else:
                if intersection.bit_count() != 1:
                    raise AssertionError("orthogonal blocks do not define singleton cells")
                cells.append((intersection & -intersection).bit_length() - 1)
    return bytes(cells)


def line_indices() -> tuple[tuple[int, ...], ...]:
    rows = tuple(tuple(5 * row + column for column in range(5)) for row in range(5))
    columns = tuple(tuple(5 * row + column for row in range(5)) for column in range(5))
    diagonals = (
        tuple(5 * index + index for index in range(5)),
        tuple(5 * index + (4 - index) for index in range(5)),
    )
    return rows + columns + diagonals


PRESCRIBED_LINES = line_indices()


def line_mask(square: bytes, positions: Sequence[int]) -> int:
    return make_mask(square[position] for position in positions if square[position] != CENTER)


def square_primitive_profile(
    square: bytes,
    primitive4_masks: set[int],
    primitive5_masks: set[int],
) -> tuple[int, int, int]:
    primitive = []
    for positions in PRESCRIBED_LINES:
        mask = line_mask(square, positions)
        primitive.append(mask in (primitive4_masks if mask.bit_count() == 4 else primitive5_masks))
    return sum(primitive[:5]), sum(primitive[5:10]), sum(primitive[10:])


def square_is_root_magic(square: bytes, z4_set: set[int], z5_set: set[int]) -> bool:
    if len(square) != 25 or square[12] != CENTER:
        return False
    values = [value for value in square if value != CENTER]
    if len(values) != 24 or set(values) != set(range(24)):
        return False
    for positions in PRESCRIBED_LINES:
        indices = [square[position] for position in positions if square[position] != CENTER]
        mask = make_mask(indices)
        expected = z4_set if len(indices) == 4 else z5_set
        if mask not in expected or root_sum(ROOTS, indices) != ZERO:
            return False
    return True


def transform_square(square: bytes, action: Sequence[int]) -> bytes:
    return bytes(CENTER if value == CENTER else action[value] for value in square)


def pair_line_capacity_check() -> dict[str, object]:
    pair_multiplicities: Counter[tuple[int, int]] = Counter()
    for positions in PRESCRIBED_LINES:
        for left, right in itertools.combinations(positions, 2):
            pair_multiplicities[tuple(sorted((left, right)))] += 1
    maximum = max(pair_multiplicities.values())
    baseline_pair_demand = 4 * 2 + 8
    demand_by_primitive_count = {
        primitive_count: baseline_pair_demand
        - 2 * min(primitive_count, 4)
        - max(primitive_count - 4, 0)
        for primitive_count in range(13)
    }
    lower_bound = min(
        primitive_count
        for primitive_count, demand in demand_by_primitive_count.items()
        if demand <= 12
    )
    return {
        "distinct_root_antipodal_pairs": 12,
        "maximum_prescribed_lines_through_two_distinct_cells": maximum,
        "all_nonprimitive_pair_demand": baseline_pair_demand,
        "available_pair_capacity": 12,
        "minimum_primitive_lines_for_pair_demand_at_most_capacity": lower_bound,
        "demand_for_zero_or_one_primitive_lines": {
            "0": demand_by_primitive_count[0],
            "1": demand_by_primitive_count[1],
        },
        "pass": maximum == 1 and lower_bound == 2,
    }


def run_enumeration() -> dict[str, object]:
    started_at = utc_now()
    start = time.perf_counter()

    z4 = zero_blocks(4)
    z5 = zero_blocks(5)
    z4_set, z5_set = set(z4), set(z5)
    index4 = {mask: index for index, mask in enumerate(z4)}
    index5 = {mask: index for index, mask in enumerate(z5)}
    primitive4 = tuple(is_primitive(mask) for mask in z4)
    primitive5 = tuple(is_primitive(mask) for mask in z5)
    primitive4_masks = {mask for mask, primitive in zip(z4, primitive4) if primitive}
    primitive5_masks = {mask for mask, primitive in zip(z5, primitive5) if primitive}

    structural4 = Counter(
        (primitive4[index], antipodal_pair_count(mask), vector_rank(tuple(mask_indices(mask))))
        for index, mask in enumerate(z4)
    )
    structural5 = Counter(
        (primitive5[index], antipodal_pair_count(mask), vector_rank(tuple(mask_indices(mask))))
        for index, mask in enumerate(z5)
    )

    aut_d4 = build_aut_d4()
    map4 = tuple(
        tuple(index4[transform_mask(mask, action)] for mask in z4)
        for action in aut_d4
    )
    map5 = tuple(
        tuple(index5[transform_mask(mask, action)] for mask in z5)
        for action in aut_d4
    )

    resolutions = enumerate_resolutions(z4, z5)
    resolution_set = set(resolutions)
    orbit_records = resolution_orbits(resolutions, map4, map5)
    resolution_score_histogram = Counter(
        resolution_score(resolution, primitive4, primitive5)
        for resolution in resolutions
    )

    representative_squares: list[bytes] = []
    representative_profiles: Counter[tuple[int, int, int]] = Counter()
    viable_orbits: list[dict[str, object]] = []
    orthogonal_representative_pairs = 0
    ordered_orthogonal_pairs = 0
    order_pairs_tested = 0

    for orbit_index, (row_resolution, orbit_size) in enumerate(orbit_records):
        columns = orthogonal_columns(row_resolution, z4, z5)
        orthogonal_representative_pairs += len(columns)
        ordered_orthogonal_pairs += orbit_size * len(columns)
        local_squares: set[bytes] = set()
        local_profiles: Counter[tuple[int, int, int]] = Counter()
        for column_resolution in columns:
            for row_order in itertools.permutations(row_resolution[1]):
                row_blocks = blocks_in_position_order(row_resolution, row_order, z4, z5)
                for column_order in itertools.permutations(column_resolution[1]):
                    order_pairs_tested += 1
                    column_blocks = blocks_in_position_order(
                        column_resolution, column_order, z4, z5
                    )
                    square = grid_from_blocks(row_blocks, column_blocks)
                    diagonal_masks = (
                        line_mask(square, PRESCRIBED_LINES[10]),
                        line_mask(square, PRESCRIBED_LINES[11]),
                    )
                    if diagonal_masks[0] not in z4_set or diagonal_masks[1] not in z4_set:
                        continue
                    if square in local_squares:
                        raise AssertionError("duplicate representative square")
                    local_squares.add(square)
                    profile = square_primitive_profile(
                        square, primitive4_masks, primitive5_masks
                    )
                    local_profiles[profile] += 1
        representative_squares.extend(sorted(local_squares))
        representative_profiles.update(local_profiles)
        if local_squares:
            viable_orbits.append(
                {
                    "row_orbit_index": orbit_index,
                    "row_resolution": [row_resolution[0], list(row_resolution[1])],
                    "row_orbit_size": orbit_size,
                    "row_stabilizer_order": len(aut_d4) // orbit_size,
                    "orthogonal_column_resolutions": len(columns),
                    "representative_root_magic_squares": len(local_squares),
                    "representative_primitive_profile_histogram": {
                        "/".join(map(str, profile)): count
                        for profile, count in sorted(local_profiles.items())
                    },
                    "weighted_labelled_squares": orbit_size * len(local_squares),
                }
            )

    expanded_squares = {
        transform_square(square, action)
        for square in representative_squares
        for action in aut_d4
    }
    weighted_square_count = sum(
        int(record["weighted_labelled_squares"]) for record in viable_orbits
    )

    primitive_count_histogram: Counter[int] = Counter()
    primitive_profile_histogram: Counter[tuple[int, int, int]] = Counter()
    row_resolution_failures = 0
    root_magic_failures = 0
    for square in sorted(expanded_squares):
        if not square_is_root_magic(square, z4_set, z5_set):
            root_magic_failures += 1
            continue
        central_mask = line_mask(square, PRESCRIBED_LINES[2])
        row_resolution = (
            index4[central_mask],
            tuple(
                sorted(
                    index5[line_mask(square, PRESCRIBED_LINES[row])]
                    for row in NONCENTRAL_POSITIONS
                )
            ),
        )
        if row_resolution not in resolution_set:
            row_resolution_failures += 1
        profile = square_primitive_profile(square, primitive4_masks, primitive5_masks)
        primitive_profile_histogram[profile] += 1
        primitive_count_histogram[sum(profile)] += 1

    analytic_lower_lemma = pair_line_capacity_check()

    duplicate_grid = bytearray(next(iter(expanded_squares)))
    duplicate_grid[0] = duplicate_grid[1]
    moved_center = bytearray(next(iter(expanded_squares)))
    moved_center[12], moved_center[0] = moved_center[0], moved_center[12]
    broken_action = list(aut_d4[0])
    broken_action[-1] = broken_action[0]
    mutated_roots = list(ROOTS)
    mutated_roots[-1] = (7, 7, 0, 0)
    mutation_checks = {
        "mutated_root_carrier_rejected": not validate_root_carrier(mutated_roots),
        "duplicate_root_grid_rejected": not square_is_root_magic(
            bytes(duplicate_grid), z4_set, z5_set
        ),
        "moved_zero_rejected": not square_is_root_magic(bytes(moved_center), z4_set, z5_set),
        "nonpermutation_action_rejected": not validate_action(broken_action),
        "missing_four_block_breaks_frozen_count": len(z4[:-1]) != EXPECTED_COUNTS["zero_sum_4_blocks"],
    }

    counts = {
        "roots": len(ROOTS),
        "zero_sum_4_blocks": len(z4),
        "zero_sum_5_blocks": len(z5),
        "aut_d4_order": len(aut_d4),
        "row_resolutions": len(resolutions),
        "row_resolution_orbits": len(orbit_records),
        "orthogonal_pairs_over_row_orbit_representatives": orthogonal_representative_pairs,
        "labelled_root_magic_squares": len(expanded_squares),
    }
    checks = {
        "canonical_d4_carrier": validate_root_carrier(ROOTS),
        "frozen_reconciliation_counts": counts == EXPECTED_COUNTS,
        "primitive_four_block_split_72_66": Counter(primitive4) == Counter({True: 72, False: 66}),
        "primitive_five_block_split_96_288": Counter(primitive5) == Counter({True: 96, False: 288}),
        "four_block_structure": structural4
        == Counter({(True, 0, 3): 72, (False, 2, 2): 66}),
        "five_block_structure": structural5
        == Counter({(True, 0, 4): 96, (False, 1, 3): 288}),
        "all_aut_d4_actions_are_root_isometries": all(validate_action(action) for action in aut_d4),
        "resolution_orbit_mass_is_171216": sum(size for _, size in orbit_records) == len(resolutions),
        "resolution_score_histogram": dict(resolution_score_histogram)
        == EXPECTED_RESOLUTION_SCORE_HISTOGRAM,
        "all_165_row_orbits_processed": len(orbit_records) == 165,
        "all_777_representative_orthogonal_pairs_processed": orthogonal_representative_pairs == 777,
        "all_447552_block_order_pairs_processed": order_pairs_tested == 777 * 24 * 24,
        "representative_square_count_160": len(representative_squares) == 160,
        "exactly_four_viable_row_orbits": len(viable_orbits) == 4,
        "orbit_weight_and_expansion_agree": weighted_square_count == len(expanded_squares),
        "all_110592_distinct_squares_scanned": sum(primitive_count_histogram.values()) == 110592,
        "no_root_magic_failures": root_magic_failures == 0,
        "all_expanded_rows_map_to_resolution_universe": row_resolution_failures == 0,
        "primitive_spectrum_is_constant_three": primitive_count_histogram == Counter({3: 110592}),
        "analytic_pair_incidence_lower_bound_is_two": bool(analytic_lower_lemma["pass"]),
        "mutation_controls": all(mutation_checks.values()),
    }

    completed_at = utc_now()
    elapsed_ms = round((time.perf_counter() - start) * 1000)
    results = {
        "reconciliation_counts_in_required_order": [
            counts["roots"],
            counts["zero_sum_4_blocks"],
            counts["zero_sum_5_blocks"],
            counts["aut_d4_order"],
            counts["row_resolutions"],
            counts["row_resolution_orbits"],
            counts["orthogonal_pairs_over_row_orbit_representatives"],
            counts["labelled_root_magic_squares"],
        ],
        "counts": counts,
        "primitive_zero_block_counts": {
            "size_4": {"primitive": 72, "nonprimitive": 66},
            "size_5": {"primitive": 96, "nonprimitive": 288},
        },
        "zero_block_orbit_sizes_under_aut_d4": {
            "size_4": sorted(
                Counter(
                    min(map4[action_index][index] for action_index in range(len(aut_d4)))
                    for index in range(len(z4))
                ).values()
            ),
            "size_5": sorted(
                Counter(
                    min(map5[action_index][index] for action_index in range(len(aut_d4)))
                    for index in range(len(z5))
                ).values()
            ),
        },
        "row_resolution_score_histogram": {
            str(score): count for score, count in sorted(resolution_score_histogram.items())
        },
        "row_resolution_orbit_size_histogram": {
            str(size): count
            for size, count in sorted(Counter(size for _, size in orbit_records).items())
        },
        "ordered_orthogonal_row_column_resolution_pairs": ordered_orthogonal_pairs,
        "representative_block_order_pairs_tested": order_pairs_tested,
        "representative_root_magic_squares": len(representative_squares),
        "viable_row_orbits": viable_orbits,
        "aut_d4_expansions_attempted": len(representative_squares) * len(aut_d4),
        "distinct_labelled_squares_scanned": sum(primitive_count_histogram.values()),
        "primitive_line_count_histogram": {
            str(score): count for score, count in sorted(primitive_count_histogram.items())
        },
        "primitive_profile_order": ["rows", "columns", "two_diagonals"],
        "primitive_profile_histogram": [
            {"profile": list(profile), "count": count}
            for profile, count in sorted(primitive_profile_histogram.items())
        ],
        "labelled_square_set_sha256": square_set_hash(expanded_squares),
        "aut_d4_action_set_sha256": canonical_hash([list(action) for action in aut_d4]),
        "analytic_lower_lemma": analytic_lower_lemma,
        "early_exit": {
            "used": False,
            "threshold": None,
            "row_orbits_processed": len(orbit_records),
            "representative_orthogonal_pairs_processed": orthogonal_representative_pairs,
            "representative_block_order_pairs_processed": order_pairs_tested,
            "distinct_squares_processed": sum(primitive_count_histogram.values()),
        },
    }
    return {
        "schema": "p46.e05.d4_complete_enumeration.v1",
        "experiment_id": "P46-E05",
        "status": "PASS" if all(checks.values()) else "FAIL",
        "evidence_class": "exact finite enumeration",
        "scope": "All normalized D4 root-magic 5x5 squares with the unique zero fixed at the centre, reconstructed from all row-resolution orbits and explicitly scanned after Aut(D4) expansion.",
        "non_claims": [
            "No agent-approved claim promotion or public theorem.",
            "No novelty, priority or firstness conclusion.",
            "No D4 affine extremal Z value or histogram; 110592 is the diagonally filtered root-magic universe, not the complete two-full-direction universe for P46-E08.",
            "No identification with another action follows merely from the shared group order 1152.",
            "No triality-design terminology is licensed by this computation.",
        ],
        "command": "python -X utf8 -B scripts/p46_e05_d4_complete.py --write-receipt",
        "started_at_utc": started_at,
        "completed_at_utc": completed_at,
        "elapsed_ms": elapsed_ms,
        "environment": {
            "python": sys.version,
            "platform": platform.platform(),
            "random_seed": None,
            "third_party_packages": [],
        },
        "implementation_boundary": {
            "source_package_imports": [],
            "source_package_files_read_at_runtime": [],
            "root_generation": "canonical vectors plus/minus e_i plus/minus e_j",
            "aut_d4_generation": "full signed-coordinate subgroup plus an exact half-Hadamard carrier isometry, closed as root permutations",
            "resolution_backend": "integer bitmasks and minimum-option exact cover",
            "completeness_bridge": "all row-resolution orbits, all representative orthogonal columns and 24x24 block orders, followed by explicit Aut(D4) expansion and deduplicated scan",
            "checker_sha256": sha256_file(Path(__file__)),
            "independent_verifier": "scripts/p46_e05_d4_verify.py",
        },
        "terminology_lock": {
            "action_name": "Aut(D4) on the 24 signed D4 roots",
            "carrier": "24 roots plus a distinguished zero cell",
            "not_inferred_from_order": ["an action is not determined by its group order"],
            "primitive": "nonempty zero-sum root subset with no proper nonempty zero-sum subset",
        },
        "results": results,
        "mutation_checks": mutation_checks,
        "checks": checks,
        "pass": all(checks.values()),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    payload = run_enumeration()
    if args.write_receipt:
        RECEIPT.parent.mkdir(parents=True, exist_ok=True)
        RECEIPT.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "experiment_id": payload["experiment_id"],
                "pass": payload["pass"],
                "elapsed_ms": payload["elapsed_ms"],
                "counts": payload["results"]["reconciliation_counts_in_required_order"],
                "representative_squares": payload["results"]["representative_root_magic_squares"],
                "primitive_spectrum": payload["results"]["primitive_line_count_histogram"],
                "receipt_written": args.write_receipt,
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0 if payload["pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
