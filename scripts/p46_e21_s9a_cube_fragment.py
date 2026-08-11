#!/usr/bin/env python3
"""Parallel first-level fragment builder for the P46-E21 primary certificate."""

from __future__ import annotations

import argparse
import json
import time
from pathlib import Path

import p46_e21_s9a_d4_at_most_one_full_certificate as primary
from pysat.solvers import Solver


PROJECT = Path(__file__).resolve().parents[1]


def fragment_path(profile_index: int, mask: int) -> Path:
    return PROJECT / "tmp" / f"P46_E21_S9A_FRAGMENT_{profile_index}_{mask}.json"


def solve_fragment(profile_index: int, mask: int, solver_name: str) -> dict[str, object]:
    profiles = primary.profile_representatives()
    profile = profiles[profile_index]
    direction = primary.next_split_direction(profile, ())
    if direction is None or mask not in primary.masks_for_count(profile[direction]):
        raise ValueError("mask is not a first-level child of the selected profile")
    build_started = time.perf_counter()
    cnf, pool, variables = primary.build(profile_index, profiles, ())
    build_s = time.perf_counter() - build_started

    with Solver(name=solver_name, bootstrap_with=cnf.clauses, use_timer=True) as solver:
        def visit(cubes: tuple[tuple[int, int], ...]) -> dict[str, object]:
            depth = len(cubes)
            assumptions = primary.cube_assumptions(variables, cubes)
            before = solver.accum_stats()
            started = time.perf_counter()
            if depth < primary.MAX_SPLIT_DEPTH:
                budget = primary.BUDGETS[depth]
                solver.conf_budget(budget)
                result = solver.solve_limited(assumptions=assumptions, expect_interrupt=True)
            else:
                budget = None
                solver.conf_budget(-1)
                result = solver.solve(assumptions=assumptions)
            attempt = {
                "budget_conflicts": budget,
                "result": "UNSAT" if result is False else "SAT" if result is True else "BUDGET_EXHAUSTED",
                "elapsed_s": time.perf_counter() - started,
                "stats": primary.stats_delta(before, solver.accum_stats()),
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
                    "formula_sha256": primary.formula_hash(cnf, assumptions),
                }
            if result is True:
                raise RuntimeError(f"SAT counterexample at profile {profile_index}, cubes={cubes}")
            next_direction = primary.next_split_direction(profile, cubes)
            if next_direction is None:
                raise RuntimeError("budget exhausted after all nontrivial directions were fixed")
            masks = primary.masks_for_count(profile[next_direction])
            return {
                "kind": "SPLIT",
                "depth": depth,
                "cubes": [list(cube) for cube in cubes],
                "attempt": attempt,
                "split_direction": next_direction,
                "expected_masks": list(masks),
                "children": [
                    {"mask": child_mask, "node": visit((*cubes, (next_direction, child_mask)))}
                    for child_mask in masks
                ],
            }

        tree = visit(((direction, mask),))
        stats = solver.accum_stats()
    valid, leaves = primary.validate_tree(tree, profile, ((direction, mask),))
    if not valid or any(leaf["attempt"]["result"] != "UNSAT" for leaf in leaves):
        raise RuntimeError("fragment tree failed validation")
    return {
        "schema": "p46.e21.s9a_cube_fragment.v1",
        "profile_index": profile_index,
        "profile": list(profile),
        "split_direction": direction,
        "mask": mask,
        "solver": solver_name,
        "budgets": list(primary.BUDGETS),
        "build_s": build_s,
        "base_variables": pool.top,
        "base_clauses": len(cnf.clauses),
        "cumulative_solver_stats": stats,
        "leaf_count": len(leaves),
        "tree": tree,
    }


def assemble_profile(profile_index: int, solver_name: str) -> dict[str, object]:
    profiles = primary.profile_representatives()
    profile = profiles[profile_index]
    direction = primary.next_split_direction(profile, ())
    if direction is None:
        raise ValueError("profile has no first-level split direction")
    masks = primary.masks_for_count(profile[direction])
    fragments = [json.loads(fragment_path(profile_index, mask).read_text(encoding="utf-8")) for mask in masks]
    if any(
        fragment.get("solver") != solver_name
        or fragment.get("budgets") != list(primary.BUDGETS)
        or fragment.get("profile") != list(profile)
        or fragment.get("split_direction") != direction
        or fragment.get("mask") != mask
        for fragment, mask in zip(fragments, masks)
    ):
        raise RuntimeError("fragment metadata mismatch")

    build_started = time.perf_counter()
    cnf, pool, _ = primary.build(profile_index, profiles, ())
    build_s = time.perf_counter() - build_started
    with Solver(name=solver_name, bootstrap_with=cnf.clauses, use_timer=True) as solver:
        before = solver.accum_stats()
        started = time.perf_counter()
        solver.conf_budget(primary.BUDGETS[0])
        result = solver.solve_limited(expect_interrupt=True)
        root_stats = primary.stats_delta(before, solver.accum_stats())
    if result is not None:
        raise RuntimeError("root no longer reproduces the expected budget exhaustion")
    root = {
        "kind": "SPLIT",
        "depth": 0,
        "cubes": [],
        "attempt": {
            "budget_conflicts": primary.BUDGETS[0],
            "result": "BUDGET_EXHAUSTED",
            "elapsed_s": time.perf_counter() - started,
            "stats": root_stats,
        },
        "split_direction": direction,
        "expected_masks": list(masks),
        "children": [
            {"mask": mask, "node": fragment["tree"]}
            for mask, fragment in zip(masks, fragments)
        ],
    }
    valid, leaves = primary.validate_tree(root, profile)
    if not valid or any(leaf["attempt"]["result"] != "UNSAT" for leaf in leaves):
        raise RuntimeError("assembled profile tree failed validation")
    keys = set(root_stats)
    for fragment in fragments:
        keys.update(fragment["cumulative_solver_stats"])
    cumulative_stats = {
        key: root_stats.get(key, 0) + sum(fragment["cumulative_solver_stats"].get(key, 0) for fragment in fragments)
        for key in sorted(keys)
    }
    record = {
        "profile_index": profile_index,
        "profile": list(profile),
        "z": sum(profile),
        "full_directions": profile.count(5),
        "build_s": build_s + sum(fragment["build_s"] for fragment in fragments),
        "base_variables": pool.top,
        "base_clauses": len(cnf.clauses),
        "cumulative_solver_stats": cumulative_stats,
        "parallel_first_level_fragments": len(fragments),
        "tree": root,
    }
    checkpoint = {
        "solver": solver_name,
        "budgets": list(primary.BUDGETS),
        "record": record,
    }
    primary.checkpoint_path(profile_index).write_text(
        json.dumps(checkpoint, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    return {"profile_index": profile_index, "leaf_count": len(leaves), "max_depth": max(leaf["depth"] for leaf in leaves)}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", type=int, required=True)
    parser.add_argument("--mask", type=int)
    parser.add_argument("--assemble", action="store_true")
    parser.add_argument("--solver", default="cadical195")
    args = parser.parse_args()
    (PROJECT / "tmp").mkdir(exist_ok=True)
    if args.assemble:
        print(json.dumps(assemble_profile(args.profile, args.solver), indent=2, sort_keys=True))
        return 0
    if args.mask is None:
        parser.error("--mask is required unless --assemble is used")
    fragment = solve_fragment(args.profile, args.mask, args.solver)
    fragment_path(args.profile, args.mask).write_text(
        json.dumps(fragment, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    print(json.dumps({"profile_index": args.profile, "mask": args.mask, "leaf_count": fragment["leaf_count"]}, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
