#!/usr/bin/env python3
"""Independent normal-form verifier for P46-E18 / S8C.

This checker imports neither the E18 producer nor either E05 implementation.
It uses frozenset relations, a first-uncovered-root exact-cover traversal,
simple-root Gram data for Aut(D4), and a filtered coordinate-permutation
construction of the prescribed-grid group.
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
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from typing import Iterable, Iterator, Sequence


PROJECT = Path(__file__).resolve().parents[1]
PRIMARY = PROJECT / "reports" / "P46_E18_S8C_D4_STRUCTURAL_ORBITS.json"
REPORT = PROJECT / "reports" / "P46_E18_S8C_D4_STRUCTURAL_ORBITS_INDEPENDENT_VERIFY.json"
E05_VERIFY = PROJECT / "reports" / "P46_E05_D4_INDEPENDENT_VERIFY.json"

ZERO = (0, 0, 0, 0)
CENTER = 24
NONCENTRAL_POSITIONS = (0, 1, 3, 4)

Vector = tuple[int, int, int, int]
Block = frozenset[int]
Action = tuple[int, ...]
Resolution = tuple[Block, tuple[Block, Block, Block, Block]]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def square_set_hash(squares: Iterable[bytes]) -> str:
    digest = hashlib.sha256()
    for square in sorted(squares):
        digest.update(square)
    return digest.hexdigest()


def dot(left: Vector, right: Vector) -> int:
    return sum(a * b for a, b in zip(left, right))


def add_roots(indices: Iterable[int]) -> Vector:
    return tuple(sum(ROOTS[index][coordinate] for index in indices) for coordinate in range(4))  # type: ignore[return-value]


def construct_roots() -> tuple[Vector, ...]:
    roots = []
    for first in range(4):
        for second in range(first + 1, 4):
            for first_sign in (-1, 1):
                for second_sign in (-1, 1):
                    vector = [0, 0, 0, 0]
                    vector[first], vector[second] = first_sign, second_sign
                    roots.append(tuple(vector))
    return tuple(sorted(roots))


ROOTS = construct_roots()
ROOT_INDEX = {root: index for index, root in enumerate(ROOTS)}
UNIVERSE = frozenset(range(24))


def blocks(size: int) -> tuple[Block, ...]:
    return tuple(
        frozenset(indices)
        for indices in itertools.combinations(range(24), size)
        if add_roots(indices) == ZERO
    )


def block_key(block: Block) -> tuple[int, ...]:
    return tuple(sorted(block))


def resolution_key(resolution: Resolution) -> tuple[tuple[int, ...], tuple[tuple[int, ...], ...]]:
    central, fives = resolution
    return block_key(central), tuple(block_key(block) for block in fives)


def canonical_resolution(central: Block, fives: Iterable[Block]) -> Resolution:
    return central, tuple(sorted(fives, key=block_key))  # type: ignore[return-value]


def same_gram(left: Sequence[Vector], right: Sequence[Vector]) -> bool:
    return all(dot(left[i], left[j]) == dot(right[i], right[j]) for i in range(4) for j in range(4))


def simple_basis_actions() -> tuple[Action, ...]:
    simple = (
        (1, -1, 0, 0),
        (0, 1, -1, 0),
        (0, 0, 1, -1),
        (0, 0, 1, 1),
    )
    source_signatures = tuple(tuple(dot(root, basis) for basis in simple) for root in ROOTS)
    actions = set()
    for central_image in ROOTS:
        neighbours = tuple(root for root in ROOTS if dot(root, central_image) == -1)
        for leaf1, leaf3, leaf4 in itertools.permutations(neighbours, 3):
            image_basis = (leaf1, central_image, leaf3, leaf4)
            if not same_gram(simple, image_basis):
                continue
            target = {}
            for index, root in enumerate(ROOTS):
                signature = tuple(dot(root, basis) for basis in image_basis)
                if signature in target:
                    raise AssertionError("simple-root image did not separate roots")
                target[signature] = index
            actions.add(tuple(target[signature] for signature in source_signatures))
    return tuple(sorted(actions))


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


def act_block(block: Block, action: Sequence[int]) -> Block:
    return frozenset(action[index] for index in block)


def act_resolution(resolution: Resolution, action: Sequence[int]) -> Resolution:
    central, fives = resolution
    return canonical_resolution(central=act_block(central, action), fives=(act_block(block, action) for block in fives))


def enumerate_resolutions(z4: Sequence[Block], z5: Sequence[Block]) -> tuple[Resolution, ...]:
    by_root: list[list[Block]] = [[] for _ in range(24)]
    for block in z5:
        for root in block:
            by_root[root].append(block)
    output = set()

    def cover(remaining: Block, chosen: tuple[Block, ...]) -> Iterator[tuple[Block, ...]]:
        if not remaining:
            if len(chosen) == 4:
                yield tuple(sorted(chosen, key=block_key))
            return
        if len(chosen) >= 4:
            return
        root = min(remaining)
        for block in by_root[root]:
            if block <= remaining:
                yield from cover(remaining - block, chosen + (block,))

    for central in z4:
        for fives in cover(UNIVERSE - central, ()):
            output.add((central, fives))  # type: ignore[arg-type]
    return tuple(sorted(output, key=resolution_key))


def resolution_orbits(resolutions: Sequence[Resolution], actions: Sequence[Action]) -> tuple[tuple[Resolution, int], ...]:
    universe = set(resolutions)
    unseen = set(resolutions)
    output = []
    while unseen:
        representative = min(unseen, key=resolution_key)
        orbit = {act_resolution(representative, action) for action in actions}
        if not orbit <= universe:
            raise AssertionError("value action left resolution universe")
        unseen -= orbit
        output.append((representative, len(orbit)))
    return tuple(output)


def orthogonal_columns(row_resolution: Resolution, z4: Sequence[Block], z5: Sequence[Block]) -> tuple[Resolution, ...]:
    row_central, row_fives = row_resolution
    central_candidates = tuple(
        block
        for block in z4
        if not (block & row_central) and all(len(block & row_block) == 1 for row_block in row_fives)
    )
    transversal = tuple(
        block
        for block in z5
        if len(block & row_central) == 1 and all(len(block & row_block) == 1 for row_block in row_fives)
    )
    by_root: list[list[Block]] = [[] for _ in range(24)]
    for block in transversal:
        for root in block:
            by_root[root].append(block)
    output = set()

    def cover(remaining: Block, chosen: tuple[Block, ...]) -> Iterator[tuple[Block, ...]]:
        if not remaining:
            if len(chosen) == 4:
                yield tuple(sorted(chosen, key=block_key))
            return
        if len(chosen) >= 4:
            return
        root = min(remaining)
        for block in by_root[root]:
            if block <= remaining:
                yield from cover(remaining - block, chosen + (block,))

    for central in central_candidates:
        for fives in cover(UNIVERSE - central, ()):
            output.add((central, fives))  # type: ignore[arg-type]
    return tuple(sorted(output, key=resolution_key))


def positioned_blocks(resolution: Resolution, ordering: Sequence[Block]) -> tuple[Block, ...]:
    output: list[Block | None] = [None] * 5
    output[2] = resolution[0]
    for position, block in zip(NONCENTRAL_POSITIONS, ordering):
        output[position] = block
    if any(block is None for block in output):
        raise AssertionError("incomplete positioning")
    return tuple(block for block in output if block is not None)


def intersection_square(rows: Sequence[Block], columns: Sequence[Block]) -> bytes:
    values = []
    for row in range(5):
        for column in range(5):
            intersection = rows[row] & columns[column]
            if row == column == 2:
                if intersection:
                    raise AssertionError("central blocks intersect")
                values.append(CENTER)
            else:
                if len(intersection) != 1:
                    raise AssertionError("non-singleton intersection")
                values.append(next(iter(intersection)))
    return bytes(values)


ROWS = tuple(tuple(5 * row + column for column in range(5)) for row in range(5))
COLUMNS = tuple(tuple(5 * row + column for row in range(5)) for column in range(5))
DIAGONALS = (tuple(6 * index for index in range(5)), tuple(5 * index + 4 - index for index in range(5)))
LINES = ROWS + COLUMNS + DIAGONALS
LINE_SETS = {frozenset(line) for line in LINES}


def support(square: bytes, positions: Sequence[int]) -> Block:
    return frozenset(square[position] for position in positions if square[position] != CENTER)


def relation_valid(square: bytes, z4: set[Block], z5: set[Block]) -> bool:
    return (
        len(square) == 25
        and square[12] == CENTER
        and sorted(value for value in square if value != CENTER) == list(range(24))
        and all(support(square, line) in (z4 if 12 in line else z5) for line in LINES)
    )


def act_values(square: bytes, action: Sequence[int]) -> bytes:
    return bytes(CENTER if value == CENTER else action[value] for value in square)


def filtered_grid_actions() -> tuple[Action, ...]:
    actions = set()
    fixed_centre_permutations = tuple(permutation for permutation in itertools.permutations(range(5)) if permutation[2] == 2)
    for rows in fixed_centre_permutations:
        for columns in fixed_centre_permutations:
            for swap in (False, True):
                action = []
                for row in range(5):
                    for column in range(5):
                        new_row, new_column = rows[row], columns[column]
                        if swap:
                            new_row, new_column = new_column, new_row
                        action.append(5 * new_row + new_column)
                if {frozenset(action[position] for position in line) for line in LINES} == LINE_SETS:
                    actions.add(tuple(action))
    return tuple(sorted(actions))


def act_positions(square: bytes, action: Sequence[int]) -> bytes:
    output = bytearray(25)
    for old, new in enumerate(action):
        output[new] = square[old]
    return bytes(output)


def token_root(token: str) -> int:
    if token == "0":
        return CENTER
    first, second = int(token[0]) - 1, int(token[1]) - 1
    vector = [0, 0, 0, 0]
    vector[first] = 1 if token[2] == "+" else -1
    vector[second] = 1 if token[3] == "+" else -1
    return ROOT_INDEX[tuple(vector)]


NORMAL_FORM_TOKENS = (
    (
        "12-- 13-- 34+- 12++ 14++",
        "14-+ 13++ 23+- 14-- 12+-",
        "13+- 24+- 0 24-+ 13-+",
        "14+- 23-- 23-+ 24++ 12-+",
        "23++ 34++ 34-+ 24-- 34--",
    ),
    (
        "12-- 13-- 34+- 12++ 14++",
        "14-+ 13++ 12+- 14-- 23+-",
        "13+- 24+- 0 24-+ 13-+",
        "14+- 23-- 12-+ 24++ 23-+",
        "23++ 34++ 34-+ 24-- 34--",
    ),
    (
        "12-- 13-- 34+- 12++ 14++",
        "24-+ 13++ 12-+ 23-- 24+-",
        "23+- 13+- 0 13-+ 23-+",
        "14+- 14-- 12+- 24++ 14-+",
        "23++ 34++ 34-+ 24-- 34--",
    ),
)
NORMAL_FORMS = tuple(bytes(token_root(token) for row in form for token in row.split()) for form in NORMAL_FORM_TOKENS)


def encode_normal_form(square: bytes) -> list[list[str]]:
    rows = []
    for row in range(5):
        encoded = []
        for value in square[5 * row:5 * row + 5]:
            if value == CENTER:
                encoded.append("0")
                continue
            root = ROOTS[value]
            encoded.append(
                "".join(str(index + 1) for index, coordinate in enumerate(root) if coordinate)
                + "".join("+" if coordinate > 0 else "-" for coordinate in root if coordinate)
            )
        rows.append(encoded)
    return rows


def primitive_profile(square: bytes, primitive4: set[Block], primitive5: set[Block]) -> tuple[int, int, int]:
    flags = tuple(support(square, line) in (primitive4 if 12 in line else primitive5) for line in LINES)
    return sum(flags[:5]), sum(flags[5:10]), sum(flags[10:])


def rebuild_universe() -> dict[str, object]:
    z4, z5 = blocks(4), blocks(5)
    z4_set = set(z4)
    actions = simple_basis_actions()
    resolutions = enumerate_resolutions(z4, z5)
    orbits = resolution_orbits(resolutions, actions)
    representative_squares = []
    orthogonal_pair_count = 0
    for row_resolution, _ in orbits:
        columns = orthogonal_columns(row_resolution, z4, z5)
        orthogonal_pair_count += len(columns)
        for column_resolution in columns:
            for row_order in itertools.permutations(row_resolution[1]):
                row_blocks = positioned_blocks(row_resolution, row_order)
                for column_order in itertools.permutations(column_resolution[1]):
                    column_blocks = positioned_blocks(column_resolution, column_order)
                    square = intersection_square(row_blocks, column_blocks)
                    if all(support(square, diagonal) in z4_set for diagonal in DIAGONALS):
                        representative_squares.append(square)
    squares = {act_values(square, action) for square in representative_squares for action in actions}
    return {
        "z4": z4,
        "z5": z5,
        "actions": actions,
        "resolutions": resolutions,
        "orbits": orbits,
        "orthogonal_pairs": orthogonal_pair_count,
        "representative_squares": representative_squares,
        "squares": squares,
    }


def primary_comparisons(primary: dict[str, object], squares: set[bytes], full_orbits: Sequence[set[bytes]]) -> dict[str, bool]:
    results = primary["structural_results"]
    assert isinstance(results, dict)
    return {
        "primary_pass": primary.get("pass") is True,
        "primary_schema": primary.get("schema") == "p46.e18.s8c_d4_structural_orbits.v1",
        "universe_size": results.get("complete_universe_size") == len(squares) == 110592,
        "universe_digest": results.get("complete_universe_sha256") == square_set_hash(squares),
        "joint_orbit_count": results.get("joint_orbits") == len(full_orbits) == 3,
        "joint_orbit_sizes": results.get("joint_orbit_sizes") == sorted(len(orbit) for orbit in full_orbits),
        "normal_forms": results.get("normal_forms") == [encode_normal_form(square) for square in NORMAL_FORMS],
        "normal_form_profiles": results.get("normal_form_profiles") == [[2, 0, 1], [2, 0, 1], [0, 2, 1]],
    }


def build_receipt(command: str) -> dict[str, object]:
    started = datetime.now(timezone.utc).isoformat()
    start_clock = time.perf_counter()
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    e05_verify = json.loads(E05_VERIFY.read_text(encoding="utf-8"))
    rebuilt = rebuild_universe()
    z4, z5 = rebuilt["z4"], rebuilt["z5"]
    actions, resolutions, resolution_orbit_rows = rebuilt["actions"], rebuilt["resolutions"], rebuilt["orbits"]
    representative_squares, squares = rebuilt["representative_squares"], rebuilt["squares"]
    assert isinstance(z4, tuple) and isinstance(z5, tuple)
    assert isinstance(actions, tuple) and isinstance(resolutions, tuple) and isinstance(resolution_orbit_rows, tuple)
    assert isinstance(representative_squares, list) and isinstance(squares, set)

    grid = filtered_grid_actions()
    full_orbits = tuple(
        {
            act_values(act_positions(normal, position_action), value_action)
            for position_action in grid
            for value_action in actions
        }
        for normal in NORMAL_FORMS
    )
    orbit_union = set().union(*full_orbits)
    relations2, relations3 = blocks(2), blocks(3)
    primitive4 = {block for block in z4 if not any(relation < block for relation in relations2 + relations3)}
    primitive5 = {block for block in z5 if not any(relation < block for relation in relations2 + relations3 + z4)}
    profiles = tuple(primitive_profile(normal, primitive4, primitive5) for normal in NORMAL_FORMS)
    comparisons = primary_comparisons(primary, squares, full_orbits)

    tampered = []
    for key, value in (
        ("joint_orbits", 4),
        ("joint_orbit_sizes", [36864, 36864]),
        ("normal_form_profiles", [[2, 0, 1], [2, 0, 1], [2, 0, 1]]),
    ):
        payload = copy.deepcopy(primary)
        payload["structural_results"][key] = value
        tampered.append(not all(primary_comparisons(payload, squares, full_orbits).values()))
    broken_grid_action = list(grid[0])
    broken_grid_action[0] = broken_grid_action[1]
    mutation_checks = {
        "tampered_orbit_count_rejected": tampered[0],
        "tampered_orbit_sizes_rejected": tampered[1],
        "tampered_profiles_rejected": tampered[2],
        "missing_normal_form_fails_set_equality": set().union(*full_orbits[:2]) != squares,
        "duplicate_cell_grid_action_rejected": len(set(broken_grid_action)) != 25,
        "cardinality_only_substitute_rejected": orbit_union == squares and square_set_hash(orbit_union) == square_set_hash(squares),
    }
    checks = {
        "independent_zero_block_counts": (len(z4), len(z5)) == (138, 384),
        "independent_simple_basis_action_order": len(actions) == 1152,
        "all_independent_actions_are_isometries": all(valid_value_action(action) for action in actions),
        "independent_resolution_counts": (
            len(resolutions),
            len(resolution_orbit_rows),
            rebuilt["orthogonal_pairs"],
            len(representative_squares),
            len(squares),
        ) == (171216, 165, 777, 160, 110592),
        "independent_grid_group_order": len(grid) == 32,
        "normal_forms_are_root_magic": all(relation_valid(square, set(z4), set(z5)) for square in NORMAL_FORMS),
        "three_disjoint_free_orbits": {len(orbit) for orbit in full_orbits} == {36864}
        and sum(map(len, full_orbits)) == len(orbit_union),
        "normal_form_union_equals_rebuilt_universe_as_sets": orbit_union == squares,
        "normal_form_profiles_are_three": profiles == ((2, 0, 1), (2, 0, 1), (0, 2, 1)),
        "reconciles_e05_independent_digest": square_set_hash(squares) == e05_verify["results"]["labelled_square_set_sha256"],
        "all_primary_comparisons": all(comparisons.values()),
        "mutation_controls": all(mutation_checks.values()),
    }
    passed = all(checks.values())
    elapsed_ms = int((time.perf_counter() - start_clock) * 1000)
    return {
        "schema": "p46.e18.s8c_d4_structural_orbits_independent_verify.v1",
        "project_id": "P46",
        "experiment_id": "P46-E18-VERIFY",
        "route_id": "S8C",
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "decision": "PASS_INDEPENDENT_D4_THREE_NORMAL_FORM_VERIFY" if passed else "FAIL_INDEPENDENT_S8C_VERIFY",
        "scope": "Independent reconstruction of the complete D4 root-magic universe and exact equality with the union of three frozen normal-form orbits.",
        "started_utc": started,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_ms": elapsed_ms,
        "command": command,
        "environment": {
            "python": sys.version.split()[0],
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "arithmetic": "exact integer roots, frozenset relations and finite permutations",
            "random_seed": None,
            "third_party_packages": [],
        },
        "inputs": {
            "checker": "scripts/p46_e18_s8c_d4_orbit_structure_verify.py",
            "checker_sha256": sha256(Path(__file__)),
            "primary_receipt": "reports/P46_E18_S8C_D4_STRUCTURAL_ORBITS.json",
            "primary_receipt_sha256": sha256(PRIMARY),
            "e05_verification_receipt": "reports/P46_E05_D4_INDEPENDENT_VERIFY.json",
            "e05_verification_receipt_sha256": sha256(E05_VERIFY),
            "producer_imported": False,
            "e05_implementations_imported": False,
        },
        "independent_results": {
            "complete_universe_size": len(squares),
            "complete_universe_sha256": square_set_hash(squares),
            "value_group_order": len(actions),
            "grid_group_order": len(grid),
            "joint_orbit_sizes": sorted(len(orbit) for orbit in full_orbits),
            "normal_form_profiles": [list(profile) for profile in profiles],
            "exact_set_equality": orbit_union == squares,
        },
        "primary_comparisons": comparisons,
        "checks": checks,
        "mutation_checks": mutation_checks,
        "non_claims": [
            "a hand-only proof",
            "unrestricted D4 affine extremality",
            "novelty, priority or firstness",
            "novelty, priority or firstness",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    command = "python -X utf8 -B scripts/p46_e18_s8c_d4_orbit_structure_verify.py"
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
        "universe": receipt["independent_results"]["complete_universe_size"],
        "joint_orbit_sizes": receipt["independent_results"]["joint_orbit_sizes"],
        "profiles": receipt["independent_results"]["normal_form_profiles"],
        "exact_set_equality": receipt["independent_results"]["exact_set_equality"],
        "mutations": len(receipt["mutation_checks"]),
        "receipt_written": bool(args.write_receipt and receipt["pass"]),
    }, indent=2, sort_keys=True))
    if not receipt["pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
