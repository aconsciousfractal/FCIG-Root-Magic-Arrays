#!/usr/bin/env python3
"""P46-E21 exact SAT certificate for the S9A D4/q=5 regime.

The search covers every direction-count profile with at least thirteen selected
zero lines and at most one full direction.  It uses exact CNF constraints and
an adaptive, exhaustive cube tree.  A conflict budget may only trigger a
partition; every terminal leaf is solved UNSAT without a budget.
"""
from __future__ import annotations

import argparse
import functools
import hashlib
import json
import itertools
import platform
import sys
import time
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT / ".s9a_solver"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver

import p46_e05_d4_complete as d4
import p46_e08_d4_restricted as affine


@functools.cache
def root_prefix_normalization() -> tuple[
    tuple[int, ...],
    tuple[tuple[int, tuple[int, ...]], ...],
    tuple[tuple[int, int, tuple[int, ...]], ...],
]:
    group = d4.build_aut_d4()
    first_stabilizer = tuple(action for action in group if action[0] == 0)

    def orbit_representatives(actions: tuple[tuple[int, ...], ...], excluded: set[int]) -> tuple[int, ...]:
        unseen = set(range(24)) - excluded
        representatives = []
        while unseen:
            representative = min(unseen)
            orbit = {action[representative] for action in actions}
            representatives.append(representative)
            unseen -= orbit
        return tuple(representatives)

    second_representatives = orbit_representatives(first_stabilizer, {0})
    third_representatives = []
    fourth_representatives = []
    for second in second_representatives:
        second_stabilizer = tuple(
            action for action in first_stabilizer if action[second] == second
        )
        third_roots = orbit_representatives(second_stabilizer, {0, second})
        third_representatives.append(
            (second, third_roots)
        )
        for third in third_roots:
            third_stabilizer = tuple(
                action
                for action in second_stabilizer
                if action[third] == third
            )
            fourth_representatives.append(
                (
                    second,
                    third,
                    orbit_representatives(
                        third_stabilizer, {0, second, third}
                    ),
                )
            )
    assert len(group) == 1152 and len(first_stabilizer) == 48
    assert second_representatives == (1, 5, 14, 23)
    assert len(fourth_representatives) == 30
    return (
        second_representatives,
        tuple(third_representatives),
        tuple(fourth_representatives),
    )


def profile_representatives() -> list[tuple[int, ...]]:
    direction_lookup = {
        affine.normalize_direction(vector): index
        for index, vector in enumerate(affine.DIRECTION_VECTORS)
    }
    direction_permutations = {
        tuple(
            direction_lookup[affine.act_direction(vector, matrix)]
            for vector in affine.DIRECTION_VECTORS
        )
        for matrix in affine.gl25()
    }
    admissible_profiles = {
        profile
        for profile in itertools.product((0, 1, 2, 3, 5), repeat=6)
        if sum(profile) >= 13 and profile.count(5) <= 1
    }
    canonical_profiles = sorted(
        {
            min(
                tuple(profile[permutation[index]] for index in range(6))
                for permutation in direction_permutations
            )
            for profile in admissible_profiles
        }
    )
    assert len(direction_permutations) == 120
    assert len(admissible_profiles) == 3492 and len(canonical_profiles) == 54
    return canonical_profiles


def build(
    profile_index: int,
    canonical_profiles: list[tuple[int, ...]],
    line_cubes: tuple[tuple[int, int], ...] = (),
) -> tuple[CNF, IDPool, dict[tuple, int]]:
    center = 12
    cells = tuple(cell for cell in range(25) if cell != center)
    pool = IDPool()
    variables: dict[tuple, int] = {}

    def var(key: tuple) -> int:
        if key not in variables:
            variables[key] = pool.id(key)
        return variables[key]

    cnf = CNF()

    def exactly_one(literals: list[int]) -> None:
        encoded = CardEnc.equals(lits=literals, bound=1, vpool=pool, encoding=EncType.seqcounter)
        cnf.extend(encoded.clauses)

    for cell in cells:
        exactly_one([var(("x", cell, root)) for root in range(24)])
    for root in range(24):
        exactly_one([var(("x", cell, root)) for cell in cells])

    # Reified coordinate signs make the line-sum automata small and strong.
    for cell in cells:
        for coordinate in range(4):
            signs = [var(("sign", cell, coordinate, sign)) for sign in (-1, 0, 1)]
            exactly_one(signs)
            for root, vector in enumerate(d4.ROOTS):
                cnf.append(
                    [
                        -var(("x", cell, root)),
                        var(("sign", cell, coordinate, vector[coordinate])),
                    ]
                )
            for sign in (-1, 0, 1):
                cnf.append(
                    [
                        -var(("sign", cell, coordinate, sign)),
                        *[
                            var(("x", cell, root))
                            for root, vector in enumerate(d4.ROOTS)
                            if vector[coordinate] == sign
                        ],
                    ]
                )

    z_literals = []
    for line_index, line in enumerate(affine.AFFINE_LINES):
        line_cells = tuple(cell for cell in line if cell != center)
        z_line = var(("z", line_index))
        z_literals.append(z_line)
        for coordinate in range(4):
            current_states = {0: var(("sum", line_index, coordinate, 0, 0))}
            cnf.append([current_states[0]])
            for step, cell in enumerate(line_cells, start=1):
                next_states = {
                    difference: var(("sum", line_index, coordinate, step, difference))
                    for difference in range(-step, step + 1)
                }
                exactly_one(list(next_states.values()))
                for difference, state_literal in current_states.items():
                    for sign in (-1, 0, 1):
                        cnf.append(
                            [
                                -state_literal,
                                -var(("sign", cell, coordinate, sign)),
                                next_states[difference + sign],
                            ]
                        )
                current_states = next_states
            cnf.append([-z_line, current_states[0]])

    cnf.extend(CardEnc.atleast(lits=z_literals, bound=13, vpool=pool, encoding=EncType.seqcounter).clauses)
    for direction in range(6):
        lines = z_literals[5 * direction:5 * direction + 5]
        for missing in range(5):
            cnf.append([-lines[index] for index in range(5) if index != missing] + [lines[missing]])
    for left in range(6):
        for right in range(left + 1, 6):
            cnf.append([
                *[-literal for literal in z_literals[5 * left:5 * left + 5]],
                *[-literal for literal in z_literals[5 * right:5 * right + 5]],
            ])
    for line_cube in line_cubes:
        cube_direction, cube_mask = line_cube
        for offset in range(5):
            literal = z_literals[5 * cube_direction + offset]
            cnf.append([literal if cube_mask & (1 << offset) else -literal])

    # GL(2,5) induces the order-120 PGL(2,5) action on the six parallel
    # directions.  Every admissible profile is equivalent to one of just 54
    # canonical profiles, so branch on those representatives rather than on
    # all 3492 ordered profiles.
    direction_lookup = {
        affine.normalize_direction(vector): index
        for index, vector in enumerate(affine.DIRECTION_VECTORS)
    }
    matrices = affine.gl25()

    line_lookup = {
        frozenset(line): index for index, line in enumerate(affine.AFFINE_LINES)
    }
    centre_point = affine.POINTS[center]
    matrix_actions = []
    for matrix in matrices:
        direction_permutation = tuple(
            direction_lookup[affine.act_direction(vector, matrix)]
            for vector in affine.DIRECTION_VECTORS
        )
        linear_centre = affine.act_point(centre_point, matrix)
        translation = tuple(
            (centre_point[coordinate] - linear_centre[coordinate]) % affine.Q
            for coordinate in range(2)
        )
        line_permutation = tuple(
            line_lookup[
                frozenset(
                    affine.POINT_INDEX[
                        affine.act_point(affine.POINTS[cell], matrix, translation)
                    ]
                    for cell in line
                )
            ]
            for line in affine.AFFINE_LINES
        )
        matrix_actions.append((direction_permutation, line_permutation))
    assert len({line_permutation for _, line_permutation in matrix_actions}) == 480

    identity_lines = tuple(range(len(z_literals)))
    profile = canonical_profiles[profile_index]
    for direction, count in enumerate(profile):
        encoded = CardEnc.equals(
            lits=z_literals[5 * direction:5 * direction + 5],
            bound=count,
            vpool=pool,
            encoding=EncType.seqcounter,
        )
        cnf.extend(encoded.clauses)
    stabilizer_actions = sorted(
        {
            line_permutation
            for direction_permutation, line_permutation in matrix_actions
            if tuple(profile[direction_permutation[index]] for index in range(6))
            == profile
        }
    )
    for action_index, line_permutation in enumerate(stabilizer_actions):
        if line_permutation == identity_lines:
            continue
        prefix_equal = var(("lex", profile_index, action_index, 0))
        cnf.append([prefix_equal])
        for position, left_literal in enumerate(z_literals):
            right_literal = z_literals[line_permutation[position]]
            cnf.append([-prefix_equal, -left_literal, right_literal])
            if position + 1 == len(z_literals):
                continue
            next_equal = var(("lex", profile_index, action_index, position + 1))
            cnf.extend(
                [
                    [-next_equal, prefix_equal],
                    [-next_equal, -left_literal, right_literal],
                    [-next_equal, left_literal, -right_literal],
                    [-prefix_equal, left_literal, right_literal, next_equal],
                    [-prefix_equal, -left_literal, -right_literal, next_equal],
                ]
            )
            prefix_equal = next_equal
    (
        second_representatives,
        third_representatives,
        fourth_representatives,
    ) = root_prefix_normalization()
    cnf.append([var(("x", 1, 0))])
    cnf.append([var(("x", 2, root)) for root in second_representatives])
    for second, representatives in third_representatives:
        cnf.append(
            [
                -var(("x", 2, second)),
                *[var(("x", 3, root)) for root in representatives],
            ]
        )
    for second, third, representatives in fourth_representatives:
        cnf.append(
            [
                -var(("x", 2, second)),
                -var(("x", 3, third)),
                *[var(("x", 4, root)) for root in representatives],
            ]
        )
    return cnf, pool, variables


REPORT = PROJECT / "reports" / "P46_E21_S9A_D4_AT_MOST_ONE_FULL_CERTIFICATE.json"
BUDGETS = (50_000, 75_000, 100_000, 150_000, 200_000)
MAX_SPLIT_DEPTH = len(BUDGETS)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_hash(value: object) -> str:
    payload = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def masks_for_count(count: int) -> tuple[int, ...]:
    return tuple(
        sum(1 << offset for offset in offsets)
        for offsets in itertools.combinations(range(5), count)
    )


def cube_assumptions(
    variables: dict[tuple, int], cubes: tuple[tuple[int, int], ...]
) -> list[int]:
    assumptions = []
    for direction, mask in cubes:
        for offset in range(5):
            literal = variables[("z", 5 * direction + offset)]
            assumptions.append(literal if mask & (1 << offset) else -literal)
    return assumptions


def formula_hash(cnf: CNF, assumptions: list[int]) -> str:
    digest = hashlib.sha256()
    digest.update(f"p cnf {cnf.nv} {len(cnf.clauses) + len(assumptions)}\n".encode())
    for clause in cnf.clauses:
        digest.update((" ".join(map(str, clause)) + " 0\n").encode())
    for literal in assumptions:
        digest.update(f"{literal} 0\n".encode())
    return digest.hexdigest()


def stats_delta(before: dict[str, int], after: dict[str, int]) -> dict[str, int]:
    return {key: after.get(key, 0) - before.get(key, 0) for key in sorted(set(before) | set(after))}


def next_split_direction(profile: tuple[int, ...], cubes: tuple[tuple[int, int], ...]) -> int | None:
    used = {direction for direction, _ in cubes}
    for count in (3, 1, 2):
        for direction, value in enumerate(profile):
            if value == count and direction not in used:
                return direction
    return None


def solve_profile_tree(
    profile_index: int,
    profiles: list[tuple[int, ...]],
    solver_name: str,
) -> dict[str, object]:
    build_started = time.perf_counter()
    cnf, pool, variables = build(profile_index, profiles, ())
    build_seconds = time.perf_counter() - build_started
    profile = profiles[profile_index]

    with Solver(name=solver_name, bootstrap_with=cnf.clauses, use_timer=True) as solver:
        def visit(cubes: tuple[tuple[int, int], ...]) -> dict[str, object]:
            depth = len(cubes)
            assumptions = cube_assumptions(variables, cubes)
            before = solver.accum_stats()
            started = time.perf_counter()
            if depth < MAX_SPLIT_DEPTH:
                budget = BUDGETS[depth]
                solver.conf_budget(budget)
                result = solver.solve_limited(
                    assumptions=assumptions, expect_interrupt=True
                )
            else:
                budget = None
                solver.conf_budget(-1)
                result = solver.solve(assumptions=assumptions)
            elapsed = time.perf_counter() - started
            delta = stats_delta(before, solver.accum_stats())
            attempt = {
                "budget_conflicts": budget,
                "result": "UNSAT" if result is False else "SAT" if result is True else "BUDGET_EXHAUSTED",
                "elapsed_s": elapsed,
                "stats": delta,
            }
            if result is False:
                return {
                    "kind": "UNSAT_LEAF",
                    "depth": depth,
                    "cubes": [list(cube) for cube in cubes],
                    "attempt": attempt,
                    "variables": pool.top,
                    "base_clauses": len(cnf.clauses),
                    "assumption_units": len(assumptions),
                    "formula_sha256": formula_hash(cnf, assumptions),
                }
            if result is True:
                raise RuntimeError(
                    f"SAT counterexample at profile {profile_index}, cubes={cubes}"
                )
            direction = next_split_direction(profile, cubes)
            if direction is None:
                raise RuntimeError("budget exhausted after all nontrivial directions were fixed")
            masks = masks_for_count(profile[direction])
            return {
                "kind": "SPLIT",
                "depth": depth,
                "cubes": [list(cube) for cube in cubes],
                "attempt": attempt,
                "split_direction": direction,
                "expected_masks": list(masks),
                "children": [
                    {"mask": mask, "node": visit((*cubes, (direction, mask)))}
                    for mask in masks
                ],
            }

        tree = visit(())
        cumulative_stats = solver.accum_stats()
    return {
        "profile_index": profile_index,
        "profile": list(profile),
        "z": sum(profile),
        "full_directions": profile.count(5),
        "build_s": build_seconds,
        "base_variables": pool.top,
        "base_clauses": len(cnf.clauses),
        "cumulative_solver_stats": cumulative_stats,
        "tree": tree,
    }


def validate_tree(
    node: dict[str, object],
    profile: tuple[int, ...],
    cubes: tuple[tuple[int, int], ...] = (),
) -> tuple[bool, list[dict[str, object]]]:
    if tuple(tuple(value) for value in node.get("cubes", [])) != cubes:
        return False, []
    if node.get("depth") != len(cubes):
        return False, []
    if node.get("kind") == "UNSAT_LEAF":
        attempt = node.get("attempt", {})
        return attempt.get("result") == "UNSAT", [node]
    if node.get("kind") != "SPLIT":
        return False, []
    direction = node.get("split_direction")
    if not isinstance(direction, int) or direction in {item[0] for item in cubes}:
        return False, []
    expected = masks_for_count(profile[direction])
    if tuple(node.get("expected_masks", [])) != expected:
        return False, []
    children = node.get("children", [])
    if tuple(child.get("mask") for child in children) != expected:
        return False, []
    valid = True
    leaves: list[dict[str, object]] = []
    for child in children:
        child_valid, child_leaves = validate_tree(
            child.get("node", {}), profile, (*cubes, (direction, child["mask"]))
        )
        valid &= child_valid
        leaves.extend(child_leaves)
    return valid, leaves


def shard_path(index: int, count: int) -> Path:
    return PROJECT / "reports" / f"P46_E21_S9A_SHARD_{index}_OF_{count}.json"


def checkpoint_path(profile_index: int) -> Path:
    return PROJECT / "tmp" / f"P46_E21_S9A_PROFILE_{profile_index}.json"


def build_shard(args: argparse.Namespace) -> dict[str, object]:
    started_utc = datetime.now(timezone.utc).isoformat()
    clock = time.perf_counter()
    profiles = profile_representatives()
    selected = [
        index for index in range(len(profiles))
        if index % args.shard_count == args.shard_index
    ]
    records = []
    (PROJECT / "tmp").mkdir(exist_ok=True)
    for position, profile_index in enumerate(selected, start=1):
        print(
            json.dumps({
                "event": "profile_start",
                "profile_index": profile_index,
                "profile": profiles[profile_index],
                "position": position,
                "total": len(selected),
            }),
            flush=True,
        )
        checkpoint = checkpoint_path(profile_index)
        if checkpoint.exists():
            saved = json.loads(checkpoint.read_text(encoding="utf-8"))
            record = saved["record"] if saved.get("solver") == args.solver and saved.get("budgets") == list(BUDGETS) else None
        else:
            record = None
        if record is None:
            record = solve_profile_tree(profile_index, profiles, args.solver)
            checkpoint.write_text(
                json.dumps({"solver": args.solver, "budgets": list(BUDGETS), "record": record}, indent=2, sort_keys=True) + "\n",
                encoding="utf-8",
                newline="\n",
            )
        valid, leaves = validate_tree(record["tree"], tuple(record["profile"]))
        if not valid:
            raise RuntimeError(f"invalid cube tree for profile {profile_index}")
        record["leaf_count"] = len(leaves)
        record["max_depth"] = max(leaf["depth"] for leaf in leaves)
        records.append(record)
        print(
            json.dumps({
                "event": "profile_complete",
                "profile_index": profile_index,
                "leaf_count": len(leaves),
                "max_depth": record["max_depth"],
                "elapsed_s": time.perf_counter() - clock,
            }),
            flush=True,
        )
    return {
        "schema": "p46.e21.s9a_d4_at_most_one_full.shard.v1",
        "project_id": "P46",
        "experiment_id": "P46-E21",
        "route_id": "S9A",
        "status": "PASS",
        "pass": True,
        "solver": args.solver,
        "shard_index": args.shard_index,
        "shard_count": args.shard_count,
        "started_utc": started_utc,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_s": time.perf_counter() - clock,
        "profiles": records,
    }


def merge_shards(count: int, command: str) -> dict[str, object]:
    parts = [json.loads(shard_path(index, count).read_text(encoding="utf-8")) for index in range(count)]
    profiles = profile_representatives()
    records = sorted(
        [record for part in parts for record in part["profiles"]],
        key=lambda record: record["profile_index"],
    )
    all_leaves = []
    tree_checks = []
    for record in records:
        valid, leaves = validate_tree(record["tree"], tuple(record["profile"]))
        tree_checks.append(valid)
        all_leaves.extend(leaves)
    depth_histogram = Counter(leaf["depth"] for leaf in all_leaves)
    profile_catalog = [list(profile) for profile in profiles]
    checks = {
        "d4_has_24_distinct_roots": len(d4.ROOTS) == len(set(d4.ROOTS)) == 24,
        "ag25_has_25_points_30_lines_6_directions": len(affine.POINTS) == 25 and len(affine.AFFINE_LINES) == 30 and len(affine.AFFINE_DIRECTIONS) == 6,
        "direction_action_has_order_120": len({
            tuple(
                {affine.normalize_direction(vector): index for index, vector in enumerate(affine.DIRECTION_VECTORS)}[
                    affine.act_direction(vector, matrix)
                ]
                for vector in affine.DIRECTION_VECTORS
            )
            for matrix in affine.gl25()
        }) == 120,
        "ordered_admissible_profiles_3492": sum(
            sum(value) >= 13 and value.count(5) <= 1
            for value in itertools.product((0, 1, 2, 3, 5), repeat=6)
        ) == 3492,
        "canonical_profiles_54": len(profiles) == 54,
        "all_canonical_profiles_covered_once": [record["profile_index"] for record in records] == list(range(54)),
        "profile_values_match_reconstruction": [record["profile"] for record in records] == profile_catalog,
        "every_cube_tree_is_a_complete_partition": all(tree_checks),
        "every_terminal_leaf_is_unsat": all(leaf["attempt"]["result"] == "UNSAT" for leaf in all_leaves),
        "no_terminal_leaf_used_incomplete_result": all(leaf["attempt"]["result"] != "BUDGET_EXHAUSTED" for leaf in all_leaves),
    }
    passed = all(checks.values())
    return {
        "schema": "p46.e21.s9a_d4_at_most_one_full.v1",
        "project_id": "P46",
        "experiment_id": "P46-E21",
        "route_id": "S9A",
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "decision": "PASS_EXACT_S9A_AT_MOST_ONE_FULL_DIRECTION_UPPER_BOUND_12" if passed else "FAIL_S9A_CERTIFICATE",
        "scope": "D4 root labelings of AG(2,5), zero at the centre, all 24 roots used once, at most one direction with five zero-sum lines.",
        "command": command,
        "environment": {
            "python": sys.version.split()[0],
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "python_sat": "1.8.dev24",
            "primary_solver": "cadical195",
            "random_seed": None,
        },
        "inputs": {
            "producer": "scripts/p46_e21_s9a_d4_at_most_one_full_certificate.py",
            "producer_sha256": sha256(Path(__file__)),
            "parallel_fragment_builder": "scripts/p46_e21_s9a_cube_fragment.py",
            "parallel_fragment_builder_sha256": sha256(PROJECT / "scripts" / "p46_e21_s9a_cube_fragment.py"),
            "support_engines": [
                "scripts/p46_e05_d4_complete.py",
                "scripts/p46_e08_d4_restricted.py",
            ],
            "shards": [
                {"path": str(shard_path(index, count).relative_to(PROJECT)).replace("\\", "/"), "sha256": sha256(shard_path(index, count))}
                for index in range(count)
            ],
        },
        "theorem_contract": {
            "hypothesis": "at most one full direction and Z >= 13",
            "conclusion": "no labeling exists; hence this regime has Z <= 12",
            "direction_zero_counts": [0, 1, 2, 3, 5],
            "count_four_excluded_reason": "the five parallel lines partition all labels, whose total is zero; four zero sums force the fifth",
            "ordered_profiles": 3492,
            "canonical_profiles_under_PGL2_5": 54,
            "root_symmetry": "Aut(D4) normalization on cells 1 through 4",
            "line_pattern_symmetry": "lexicographic representatives under the centred GL(2,5) stabilizer of each profile",
            "threshold_completeness": "z may select a subset of actual zero lines; every hypothetical labeling with Z>=13 supplies an admissible selection, so UNSAT is an upper-bound certificate",
        },
        "certificate_class": {
            "type": "dual-replay exact SAT search certificate",
            "cnf_encoding": "root permutation, reified coordinate signs, exact partial-sum automata, exact direction profiles, exhaustive adaptive cubes",
            "parallel_generation": "hard profiles may be assembled from an exhaustive first-level partition; the merged tree is validated identically to monolithic trees",
            "branch_policy": {"conflict_budgets": list(BUDGETS), "maximum_split_depth": MAX_SPLIT_DEPTH, "split_count_priority": [3, 1, 2]},
            "unsat_proof_log": False,
            "formal_drat_lrat_certificate": False,
            "evidence_ceiling": "computer-assisted exact theorem; independent replay required",
        },
        "results": {
            "profile_catalog": profile_catalog,
            "profile_catalog_sha256": canonical_hash(profile_catalog),
            "profile_count": len(records),
            "leaf_count": len(all_leaves),
            "leaf_depth_histogram": {str(key): value for key, value in sorted(depth_histogram.items())},
            "parallel_fragment_profiles": [
                record["profile_index"]
                for record in records
                if record.get("parallel_first_level_fragments")
            ],
            "profiles": records,
        },
        "checks": checks,
        "non_claims": [
            "unrestricted Z_D4(5) before S9B integration",
            "a hand-only proof",
            "a DRAT or LRAT formally checked UNSAT proof",
            "the universal 2q+2 formula",
            "novelty, priority or firstness",
        ],
    }


def certificate_main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shard-count", type=int, default=1)
    parser.add_argument("--shard-index", type=int, default=0)
    parser.add_argument("--solver", default="cadical195")
    parser.add_argument("--write-receipt", action="store_true")
    parser.add_argument("--merge-shards", type=int, default=0)
    args = parser.parse_args()
    if args.merge_shards:
        command = f"python -X utf8 -B scripts/p46_e21_s9a_d4_at_most_one_full_certificate.py --merge-shards {args.merge_shards} --write-receipt"
        receipt = merge_shards(args.merge_shards, command)
        if args.write_receipt and receipt["pass"]:
            REPORT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
        print(json.dumps({
            "experiment_id": receipt["experiment_id"],
            "decision": receipt["decision"],
            "pass": receipt["pass"],
            "profiles": receipt["results"]["profile_count"],
            "leaves": receipt["results"]["leaf_count"],
            "receipt_written": bool(args.write_receipt and receipt["pass"]),
        }, indent=2, sort_keys=True))
        return 0 if receipt["pass"] else 1
    if not 0 <= args.shard_index < args.shard_count:
        parser.error("shard-index must be in [0, shard-count)")
    receipt = build_shard(args)
    path = shard_path(args.shard_index, args.shard_count)
    if args.write_receipt:
        path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({
        "experiment_id": receipt["experiment_id"],
        "pass": receipt["pass"],
        "shard_index": args.shard_index,
        "profiles": len(receipt["profiles"]),
        "receipt_written": args.write_receipt,
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(certificate_main())
