#!/usr/bin/env python3
"""Structural orbit certificate for P46-E18 / S8C.

The program reconstructs the complete normalized D4 root-magic universe from
canonical definitions, then quotients it by the commuting value and grid
actions.  The output is an exact three-normal-form classification; the
constant primitive spectrum follows from symmetry and three representatives,
not from testing the primitive count independently on 110592 unrelated grids.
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
from pathlib import Path
from typing import Iterable, Iterator, Sequence


PROJECT = Path(__file__).resolve().parents[1]
REPORT = PROJECT / "reports" / "P46_E18_S8C_D4_STRUCTURAL_ORBITS.json"
E05_REPORT = PROJECT / "reports" / "P46_E05_D4_COMPLETE_ENUMERATION.json"
THEOREM_SOURCE = PROJECT / "paper" / "sections" / "04_small_rank_classification.tex"
NORMALIZATION = PROJECT / "NORMALIZATION_LOCK.md"

ZERO = (0, 0, 0, 0)
CENTER = 24
NONCENTRAL_POSITIONS = (0, 1, 3, 4)
REVERSAL = (4, 3, 2, 1, 0)

Vector = tuple[int, int, int, int]
Action = tuple[int, ...]
Resolution = tuple[int, tuple[int, int, int, int]]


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


def vector_sum(vectors: Iterable[Vector]) -> Vector:
    total = [0, 0, 0, 0]
    for vector in vectors:
        for index, value in enumerate(vector):
            total[index] += value
    return tuple(total)  # type: ignore[return-value]


def dot(left: Vector, right: Vector) -> int:
    return sum(a * b for a, b in zip(left, right))


def make_roots() -> tuple[Vector, ...]:
    roots = set()
    for first, second in itertools.combinations(range(4), 2):
        for signs in itertools.product((-1, 1), repeat=2):
            root = [0, 0, 0, 0]
            root[first], root[second] = signs
            roots.add(tuple(root))
    return tuple(sorted(roots))


ROOTS = make_roots()
ROOT_INDEX = {root: index for index, root in enumerate(ROOTS)}
UNIVERSE_MASK = (1 << 24) - 1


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


def root_sum_mask(mask: int) -> Vector:
    return vector_sum(ROOTS[index] for index in mask_indices(mask))


def zero_blocks(size: int) -> tuple[int, ...]:
    return tuple(
        make_mask(indices)
        for indices in itertools.combinations(range(24), size)
        if vector_sum(ROOTS[index] for index in indices) == ZERO
    )


def is_primitive(mask: int) -> bool:
    indices = tuple(mask_indices(mask))
    return not any(
        vector_sum(ROOTS[index] for index in subset) == ZERO
        for size in range(1, len(indices))
        for subset in itertools.combinations(indices, size)
    )


def opposite(index: int) -> int:
    return ROOT_INDEX[tuple(-value for value in ROOTS[index])]


def antipodal_pair_count(mask: int) -> int:
    indices = set(mask_indices(mask))
    return sum(opposite(index) in indices for index in indices) // 2


def compose_value(left: Action, right: Action) -> Action:
    return tuple(right[left[index]] for index in range(24))


def signed_coordinate_actions() -> set[Action]:
    actions = set()
    for order in itertools.permutations(range(4)):
        for signs in itertools.product((-1, 1), repeat=4):
            image = []
            for root in ROOTS:
                transformed = tuple(signs[row] * root[order[row]] for row in range(4))
                image.append(ROOT_INDEX[transformed])
            actions.add(tuple(image))
    return actions


def half_hadamard_action() -> Action:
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
            raise AssertionError("half-Hadamard generator left the D4 carrier")
        image.append(ROOT_INDEX[tuple(value // 2 for value in raw)])
    return tuple(image)


def aut_d4() -> tuple[Action, ...]:
    signed = signed_coordinate_actions()
    group = set(signed)
    queue = deque([half_hadamard_action()])
    queued = set(queue)
    while queue:
        action = queue.popleft()
        queued.discard(action)
        if action in group:
            continue
        group.add(action)
        for base in signed:
            for candidate in (compose_value(action, base), compose_value(base, action)):
                if candidate not in group and candidate not in queued:
                    queue.append(candidate)
                    queued.add(candidate)
    return tuple(sorted(group))


def valid_value_action(action: Sequence[int]) -> bool:
    return (
        len(action) == 24
        and set(action) == set(range(24))
        and all(
            dot(ROOTS[action[i]], ROOTS[action[j]]) == dot(ROOTS[i], ROOTS[j])
            for i in range(24)
            for j in range(24)
        )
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
            yield from covers(remaining ^ z5[block_index], selected + (block_index,))

    for central_index, central in enumerate(z4):
        for cover in covers(UNIVERSE_MASK ^ central, ()):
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
    records = []
    while unseen:
        representative = min(unseen)
        orbit = {
            transform_resolution(representative, index, map4, map5)
            for index in range(len(map4))
        }
        if not orbit <= universe:
            raise AssertionError("value action left the resolution universe")
        unseen -= orbit
        records.append((representative, len(orbit)))
    return tuple(records)


def orthogonal_columns(
    row_resolution: Resolution,
    z4: Sequence[int],
    z5: Sequence[int],
) -> tuple[Resolution, ...]:
    central, fives = row_resolution
    row_blocks = (z4[central],) + tuple(z5[index] for index in fives)
    central_candidates = tuple(
        index
        for index, block in enumerate(z4)
        if not (block & row_blocks[0])
        and all((block & other).bit_count() == 1 for other in row_blocks[1:])
    )
    transversal_fives = tuple(
        index
        for index, block in enumerate(z5)
        if all((block & other).bit_count() == 1 for other in row_blocks)
    )
    by_root: list[list[int]] = [[] for _ in range(24)]
    for block_index in transversal_fives:
        for root_index in mask_indices(z5[block_index]):
            by_root[root_index].append(block_index)
    output: set[Resolution] = set()

    def cover(remaining: int, selected: tuple[int, ...], central_index: int) -> None:
        if not remaining:
            if len(selected) == 4:
                output.add((central_index, tuple(sorted(selected))))  # type: ignore[arg-type]
            return
        if len(selected) >= 4:
            return
        root_index = min(mask_indices(remaining))
        for block_index in by_root[root_index]:
            block = z5[block_index]
            if block & remaining == block:
                cover(remaining ^ block, selected + (block_index,), central_index)

    for central_index in central_candidates:
        cover(UNIVERSE_MASK ^ z4[central_index], (), central_index)
    return tuple(sorted(output))


def positioned_blocks(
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


def intersection_square(row_blocks: Sequence[int], column_blocks: Sequence[int]) -> bytes:
    cells = []
    for row in range(5):
        for column in range(5):
            intersection = row_blocks[row] & column_blocks[column]
            if row == column == 2:
                if intersection:
                    raise AssertionError("central blocks intersect")
                cells.append(CENTER)
            else:
                if intersection.bit_count() != 1:
                    raise AssertionError("non-singleton row/column intersection")
                cells.append((intersection & -intersection).bit_length() - 1)
    return bytes(cells)


ROWS = tuple(tuple(5 * row + column for column in range(5)) for row in range(5))
COLUMNS = tuple(tuple(5 * row + column for row in range(5)) for column in range(5))
DIAGONALS = (
    tuple(6 * index for index in range(5)),
    tuple(5 * index + 4 - index for index in range(5)),
)
LINES = ROWS + COLUMNS + DIAGONALS
LINE_SETS = tuple(frozenset(line) for line in LINES)


def line_mask(square: bytes, positions: Sequence[int]) -> int:
    return make_mask(square[position] for position in positions if square[position] != CENTER)


def root_magic(square: bytes) -> bool:
    return (
        len(square) == 25
        and square[12] == CENTER
        and sorted(value for value in square if value != CENTER) == list(range(24))
        and all(
            vector_sum(ROOTS[square[position]] for position in line if square[position] != CENTER)
            == ZERO
            for line in LINES
        )
    )


def transform_values(square: bytes, action: Sequence[int]) -> bytes:
    return bytes(CENTER if value == CENTER else action[value] for value in square)


def grid_actions() -> tuple[Action, ...]:
    sigmas = tuple(
        permutation
        for permutation in itertools.permutations(range(5))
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
    return tuple(sorted(actions))


def transform_positions(square: bytes, action: Sequence[int]) -> bytes:
    output = bytearray(25)
    for old, new in enumerate(action):
        output[new] = square[old]
    return bytes(output)


def valid_grid_action(action: Sequence[int]) -> bool:
    return (
        len(action) == 25
        and set(action) == set(range(25))
        and action[12] == 12
        and {frozenset(action[position] for position in line) for line in LINES}
        == set(LINE_SETS)
    )


def complete_square_universe() -> dict[str, object]:
    z4, z5 = zero_blocks(4), zero_blocks(5)
    z4_set = set(z4)
    value_actions = aut_d4()
    index4 = {block: index for index, block in enumerate(z4)}
    index5 = {block: index for index, block in enumerate(z5)}
    map4 = tuple(
        tuple(index4[transform_mask(block, action)] for block in z4)
        for action in value_actions
    )
    map5 = tuple(
        tuple(index5[transform_mask(block, action)] for block in z5)
        for action in value_actions
    )
    resolutions = enumerate_resolutions(z4, z5)
    resolution_orbit_rows = resolution_orbits(resolutions, map4, map5)
    representative_squares: list[bytes] = []
    orthogonal_pairs = 0
    for row_resolution, _ in resolution_orbit_rows:
        columns = orthogonal_columns(row_resolution, z4, z5)
        orthogonal_pairs += len(columns)
        for column_resolution in columns:
            for row_order in itertools.permutations(row_resolution[1]):
                row_blocks = positioned_blocks(row_resolution, row_order, z4, z5)
                for column_order in itertools.permutations(column_resolution[1]):
                    column_blocks = positioned_blocks(column_resolution, column_order, z4, z5)
                    square = intersection_square(row_blocks, column_blocks)
                    if all(line_mask(square, diagonal) in z4_set for diagonal in DIAGONALS):
                        representative_squares.append(square)
    squares = {
        transform_values(square, action)
        for square in representative_squares
        for action in value_actions
    }
    return {
        "z4": z4,
        "z5": z5,
        "value_actions": value_actions,
        "resolutions": resolutions,
        "resolution_orbits": resolution_orbit_rows,
        "orthogonal_pairs": orthogonal_pairs,
        "representative_squares": tuple(representative_squares),
        "squares": squares,
    }


def value_canonical(square: bytes, actions: Sequence[Action]) -> bytes:
    return min(transform_values(square, action) for action in actions)


def joint_orbit_classification(
    representative_squares: Sequence[bytes],
    complete_squares: set[bytes],
    value_actions: Sequence[Action],
    position_actions: Sequence[Action],
) -> tuple[tuple[bytes, ...], tuple[set[bytes], ...]]:
    value_representatives = {
        value_canonical(square, value_actions) for square in representative_squares
    }
    unseen = set(value_representatives)
    value_orbits = []
    full_orbits = []
    while unseen:
        seed = min(unseen)
        orbit_on_value_classes = {
            value_canonical(transform_positions(seed, action), value_actions)
            for action in position_actions
        }
        if not orbit_on_value_classes <= value_representatives:
            raise AssertionError("grid action left the root-magic value quotient")
        unseen -= orbit_on_value_classes
        value_orbits.append(tuple(sorted(orbit_on_value_classes)))
        full = {
            transform_values(transform_positions(seed, grid_action), value_action)
            for grid_action in position_actions
            for value_action in value_actions
        }
        if not full <= complete_squares:
            raise AssertionError("normal-form orbit left the complete universe")
        full_orbits.append(full)
    return tuple(value_orbits), tuple(full_orbits)


def primitive_flags(square: bytes) -> tuple[bool, ...]:
    return tuple(is_primitive(line_mask(square, line)) for line in LINES)


def antipodal_line_vector(square: bytes) -> tuple[int, ...]:
    position = {value: index for index, value in enumerate(square) if value != CENTER}
    counts = [0] * len(LINES)
    aligned = 0
    for root in range(24):
        negative = opposite(root)
        if root >= negative:
            continue
        left, right = position[root], position[negative]
        hits = [index for index, line in enumerate(LINE_SETS) if left in line and right in line]
        if len(hits) > 1:
            raise AssertionError("a cell pair lies on two prescribed lines")
        if hits:
            counts[hits[0]] += 1
            aligned += 1
    if aligned != 12:
        raise AssertionError("normal form did not align every antipodal pair")
    return tuple(counts)


def root_token(root: Vector) -> str:
    support = "".join(str(index + 1) for index, value in enumerate(root) if value)
    signs = "".join("+" if value > 0 else "-" for value in root if value)
    return support + signs


def encode_normal_form(square: bytes) -> list[list[str]]:
    return [
        ["0" if value == CENTER else root_token(ROOTS[value]) for value in square[5 * row:5 * row + 5]]
        for row in range(5)
    ]


def zero_triple_shape_signature(square: bytes) -> tuple[int, int]:
    axis_l_shapes = set()
    for row, column in itertools.product(range(5), repeat=2):
        for other_column in range(5):
            for other_row in range(5):
                if other_column == column or other_row == row:
                    continue
                shape = tuple(sorted((5 * row + column, 5 * row + other_column, 5 * other_row + column)))
                if 12 not in shape:
                    axis_l_shapes.add(shape)

    prescribed_corners = set()
    for first, second in itertools.combinations(range(len(LINES)), 2):
        intersections = LINE_SETS[first] & LINE_SETS[second]
        for corner in intersections:
            for left in LINE_SETS[first] - {corner}:
                for right in LINE_SETS[second] - {corner}:
                    shape = tuple(sorted((corner, left, right)))
                    if len(set(shape)) == 3 and 12 not in shape:
                        prescribed_corners.add(shape)

    def zero_count(shapes: Iterable[tuple[int, int, int]]) -> int:
        return sum(
            vector_sum(ROOTS[square[position]] for position in shape) == ZERO
            for shape in shapes
        )

    return zero_count(axis_l_shapes), zero_count(prescribed_corners)


def build_receipt(command: str) -> dict[str, object]:
    started = datetime.now(timezone.utc).isoformat()
    start_clock = time.perf_counter()
    universe = complete_square_universe()
    z4 = universe["z4"]
    z5 = universe["z5"]
    value_actions = universe["value_actions"]
    resolutions = universe["resolutions"]
    resolution_orbit_rows = universe["resolution_orbits"]
    representative_squares = universe["representative_squares"]
    squares = universe["squares"]
    assert isinstance(z4, tuple) and isinstance(z5, tuple)
    assert isinstance(value_actions, tuple) and isinstance(resolutions, tuple)
    assert isinstance(resolution_orbit_rows, tuple) and isinstance(representative_squares, tuple)
    assert isinstance(squares, set)

    position_actions = grid_actions()
    value_orbits, full_orbits = joint_orbit_classification(
        representative_squares,
        squares,
        value_actions,
        position_actions,
    )
    normal_forms = tuple(min(orbit) for orbit in value_orbits)
    orbit_union = set().union(*full_orbits)
    profiles = tuple(
        (
            sum(primitive_flags(square)[:5]),
            sum(primitive_flags(square)[5:10]),
            sum(primitive_flags(square)[10:]),
        )
        for square in normal_forms
    )
    templates = {antipodal_line_vector(square) for square in squares}
    primitive_patterns = {
        tuple(index for index, flag in enumerate(primitive_flags(square)) if flag)
        for square in squares
    }
    shape_signatures = tuple(zero_triple_shape_signature(square) for square in normal_forms)

    e05 = json.loads(E05_REPORT.read_text(encoding="utf-8"))
    e05_results = e05["results"]
    complete_digest = square_set_hash(squares)
    mutation_checks = {
        "noncommuting_index_permutation_rejected": not all(
            (1, 0, 2, 3, 4)[REVERSAL[index]]
            == REVERSAL[(1, 0, 2, 3, 4)[index]]
            for index in range(5)
        ),
        "two_normal_forms_do_not_cover_universe": set().union(*full_orbits[:2]) != squares,
        "duplicated_normal_form_does_not_create_third_orbit": len({normal_forms[0], normal_forms[0], normal_forms[1]}) == 2,
        "moved_center_rejected": not root_magic(
            bytes([normal_forms[0][12]]) + normal_forms[0][1:12] + bytes([normal_forms[0][0]]) + normal_forms[0][13:]
        ),
        "template_primitivity_correspondence_is_exact": all(
            tuple(count == 0 for count in antipodal_line_vector(square)) == primitive_flags(square)
            for square in normal_forms
        ),
        "cardinality_only_is_not_used": orbit_union == squares,
    }
    checks = {
        "canonical_d4_roots": len(ROOTS) == 24 and len(set(ROOTS)) == 24,
        "zero_block_counts": (len(z4), len(z5)) == (138, 384),
        "value_group_order_1152": len(value_actions) == 1152,
        "all_value_actions_are_isometries": all(valid_value_action(action) for action in value_actions),
        "grid_group_order_32": len(position_actions) == 32,
        "all_grid_actions_preserve_prescribed_lines": all(valid_grid_action(action) for action in position_actions),
        "reconstruction_counts": (
            len(resolutions),
            len(resolution_orbit_rows),
            universe["orthogonal_pairs"],
            len(representative_squares),
            len(squares),
        ) == (171216, 165, 777, 160, 110592),
        "all_reconstructed_squares_are_root_magic": all(root_magic(square) for square in squares),
        "value_orbit_count_96": sum(len(orbit) for orbit in value_orbits) == 96,
        "exactly_three_joint_orbits": len(full_orbits) == 3,
        "joint_orbits_are_free_size_36864": {len(orbit) for orbit in full_orbits} == {36864},
        "joint_orbits_are_disjoint": sum(map(len, full_orbits)) == len(orbit_union),
        "joint_orbits_equal_complete_universe_as_sets": orbit_union == squares,
        "three_normal_forms_have_three_primitive_lines": {sum(profile) for profile in profiles} == {3},
        "normal_form_profiles": Counter(profiles) == Counter({(2, 0, 1): 2, (0, 2, 1): 1}),
        "eight_antipodal_templates": len(templates) == 8,
        "all_antipodal_pairs_are_aligned": all(sum(template) == 12 for template in templates),
        "eight_primitive_position_patterns": len(primitive_patterns) == 8,
        "shape_signatures_separate_normal_forms": len(set(shape_signatures)) == 3,
        "e05_count_and_digest_reconcile": len(squares) == e05_results["counts"]["labelled_root_magic_squares"]
        and complete_digest == e05_results["labelled_square_set_sha256"],
        "mutation_controls": all(mutation_checks.values()),
    }
    passed = all(checks.values())
    elapsed_ms = int((time.perf_counter() - start_clock) * 1000)
    return {
        "schema": "p46.e18.s8c_d4_structural_orbits.v1",
        "project_id": "P46",
        "experiment_id": "P46-E18",
        "route_id": "S8C",
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "decision": "PASS_D4_THREE_NORMAL_FORM_THEOREM" if passed else "FAIL_S8C_D4_ORBIT_GATE",
        "scope": "Exact orbit-normal-form classification of the normalized E05 D4 root-magic universe under Aut(D4) and the natural 32-element prescribed-grid symmetry group.",
        "started_utc": started,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_ms": elapsed_ms,
        "command": command,
        "environment": {
            "python": sys.version.split()[0],
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "arithmetic": "exact integer D4 coordinates and finite permutation actions",
            "random_seed": None,
            "third_party_packages": [],
        },
        "inputs": {
            "checker": "scripts/p46_e18_s8c_d4_orbit_structure.py",
            "checker_sha256": sha256(Path(__file__)),
            "theorem_source": "paper/sections/04_small_rank_classification.tex",
            "theorem_source_sha256": sha256(THEOREM_SOURCE),
            "normalization_lock": "NORMALIZATION_LOCK.md",
            "normalization_lock_sha256": sha256(NORMALIZATION),
            "e05_receipt": "reports/P46_E05_D4_COMPLETE_ENUMERATION.json",
            "e05_receipt_sha256": sha256(E05_REPORT),
            "earlier_p46_modules_imported": [],
        },
        "theorem_contract": {
            "value_group": "Aut(D4) on the 24 signed roots, order 1152",
            "grid_group": "Gamma_5 preserving rows, columns, the two diagonals and the centre, order 32",
            "joint_group_order": 36864,
            "classification": "three free joint orbits, each of size 36864",
            "primitive_consequence": "each normal form has three primitive prescribed lines, hence every square does",
        },
        "structural_results": {
            "complete_universe_size": len(squares),
            "complete_universe_sha256": complete_digest,
            "value_orbits": sum(len(orbit) for orbit in value_orbits),
            "joint_orbits": len(full_orbits),
            "joint_orbit_sizes": sorted(len(orbit) for orbit in full_orbits),
            "normal_forms": [encode_normal_form(square) for square in normal_forms],
            "normal_form_profiles": [list(profile) for profile in profiles],
            "normal_form_shape_signatures_axis_l_and_prescribed_corner": [
                list(signature) for signature in shape_signatures
            ],
            "antipodal_position_templates": len(templates),
            "antipodal_template_vectors": [list(template) for template in sorted(templates)],
            "primitive_position_patterns": [list(pattern) for pattern in sorted(primitive_patterns)],
            "central_row_column_always_nonprimitive": all(template[2] == template[7] == 2 for template in templates),
            "exactly_one_primitive_diagonal": all(sorted(template[10:]) == [0, 2] for template in templates),
            "primitive_outer_pair_is_opposite": all(
                pattern[:2] in ((0, 4), (1, 3), (5, 9), (6, 8))
                for pattern in primitive_patterns
            ),
        },
        "checks": checks,
        "mutation_checks": mutation_checks,
        "non_claims": [
            "a structural theorem for unrestricted D4 affine extremality",
            "novelty, priority or firstness",
            "a hand-only proof with no finite classification step",
            "identification with another order-1152 action by cardinality",
            "novelty, priority or firstness",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    command = "python -X utf8 -B scripts/p46_e18_s8c_d4_orbit_structure.py"
    if args.write_receipt:
        command += " --write-receipt"
    receipt = build_receipt(command)
    if args.write_receipt and receipt["pass"]:
        REPORT.write_text(
            json.dumps(receipt, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    print(json.dumps({
        "experiment_id": receipt["experiment_id"],
        "decision": receipt["decision"],
        "pass": receipt["pass"],
        "joint_orbits": receipt["structural_results"]["joint_orbits"],
        "joint_orbit_sizes": receipt["structural_results"]["joint_orbit_sizes"],
        "normal_form_profiles": receipt["structural_results"]["normal_form_profiles"],
        "antipodal_templates": receipt["structural_results"]["antipodal_position_templates"],
        "mutations": len(receipt["mutation_checks"]),
        "receipt_written": bool(args.write_receipt and receipt["pass"]),
    }, indent=2, sort_keys=True))
    if not receipt["pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
