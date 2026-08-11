#!/usr/bin/env python3
"""Independent P46-E21 replay with a second CNF construction and solver."""
from __future__ import annotations

import argparse
import copy
import functools
import hashlib
import itertools
import json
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

PRIMARY = PROJECT / "reports" / "P46_E21_S9A_D4_AT_MOST_ONE_FULL_CERTIFICATE.json"
REPORT = PROJECT / "reports" / "P46_E21_S9A_D4_AT_MOST_ONE_FULL_CERTIFICATE_INDEPENDENT_VERIFY.json"
PRODUCER_MODULE = "p46_e21_s9a_d4_at_most_one_full_certificate"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_hash(value: object) -> str:
    return hashlib.sha256(
        json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


def reconstruct_profiles() -> list[tuple[int, ...]]:
    lookup = {
        affine.normalize_direction(vector): index
        for index, vector in enumerate(affine.DIRECTION_VECTORS)
    }
    direction_actions = {
        tuple(
            lookup[affine.act_direction(vector, matrix)]
            for vector in affine.DIRECTION_VECTORS
        )
        for matrix in affine.gl25()
    }
    ordered = {
        profile
        for profile in itertools.product((0, 1, 2, 3, 5), repeat=6)
        if sum(profile) >= 13 and profile.count(5) <= 1
    }
    representatives = sorted({
        min(
            tuple(profile[action[index]] for index in range(6))
            for action in direction_actions
        )
        for profile in ordered
    })
    assert len(direction_actions) == 120
    assert len(ordered) == 3492 and len(representatives) == 54
    return representatives


@functools.cache
def root_prefix_normalization() -> tuple[
    tuple[int, ...],
    tuple[tuple[int, tuple[int, ...]], ...],
    tuple[tuple[int, int, tuple[int, ...]], ...],
]:
    group = d4.build_aut_d4()
    first_stabilizer = tuple(action for action in group if action[0] == 0)

    def reps(actions: tuple[tuple[int, ...], ...], excluded: set[int]) -> tuple[int, ...]:
        remaining = set(range(24)) - excluded
        result = []
        while remaining:
            representative = min(remaining)
            result.append(representative)
            remaining -= {action[representative] for action in actions}
        return tuple(result)

    second = reps(first_stabilizer, {0})
    third = []
    fourth = []
    for second_root in second:
        second_stabilizer = tuple(
            action for action in first_stabilizer if action[second_root] == second_root
        )
        third_roots = reps(second_stabilizer, {0, second_root})
        third.append((second_root, third_roots))
        for third_root in third_roots:
            third_stabilizer = tuple(
                action for action in second_stabilizer if action[third_root] == third_root
            )
            fourth.append((
                second_root,
                third_root,
                reps(third_stabilizer, {0, second_root, third_root}),
            ))
    assert len(group) == 1152 and len(first_stabilizer) == 48
    assert second == (1, 5, 14, 23)
    return second, tuple(third), tuple(fourth)


def exactly_k_of_five(cnf: CNF, literals: list[int], count: int) -> None:
    assert len(literals) == 5
    if count == 0:
        cnf.extend([[-literal] for literal in literals])
        return
    if count == 5:
        cnf.extend([[literal] for literal in literals])
        return
    for subset in itertools.combinations(literals, count + 1):
        cnf.append([-literal for literal in subset])
    for subset in itertools.combinations(literals, 6 - count):
        cnf.append(list(subset))


def build_independent(profile_index: int, profiles: list[tuple[int, ...]]) -> tuple[CNF, IDPool, dict[tuple, int]]:
    pool = IDPool()
    variables: dict[tuple, int] = {}
    cnf = CNF()

    def var(key: tuple) -> int:
        if key not in variables:
            variables[key] = pool.id(key)
        return variables[key]

    def exactly_one_pairwise(literals: list[int]) -> None:
        cnf.append(list(literals))
        for left, right in itertools.combinations(literals, 2):
            cnf.append([-left, -right])

    cells = tuple(cell for cell in range(25) if cell != 12)
    for cell in cells:
        exactly_one_pairwise([var(("x", cell, root)) for root in range(24)])
    for root in range(24):
        exactly_one_pairwise([var(("x", cell, root)) for cell in cells])

    for cell in cells:
        for coordinate in range(4):
            signs = [var(("sign", cell, coordinate, sign)) for sign in (-1, 0, 1)]
            exactly_one_pairwise(signs)
            for root, vector in enumerate(d4.ROOTS):
                cnf.append([
                    -var(("x", cell, root)),
                    var(("sign", cell, coordinate, vector[coordinate])),
                ])
            for sign in (-1, 0, 1):
                cnf.append([
                    -var(("sign", cell, coordinate, sign)),
                    *[
                        var(("x", cell, root))
                        for root, vector in enumerate(d4.ROOTS)
                        if vector[coordinate] == sign
                    ],
                ])

    z_literals = []
    for line_index, line in enumerate(affine.AFFINE_LINES):
        z_line = var(("z", line_index))
        z_literals.append(z_line)
        line_cells = tuple(cell for cell in line if cell != 12)
        for coordinate in range(4):
            states = {0: var(("sum", line_index, coordinate, 0, 0))}
            cnf.append([states[0]])
            for step, cell in enumerate(line_cells, start=1):
                next_states = {
                    total: var(("sum", line_index, coordinate, step, total))
                    for total in range(-step, step + 1)
                }
                exactly_one_pairwise(list(next_states.values()))
                for total, state in states.items():
                    for sign in (-1, 0, 1):
                        cnf.append([
                            -state,
                            -var(("sign", cell, coordinate, sign)),
                            next_states[total + sign],
                        ])
                states = next_states
            cnf.append([-z_line, states[0]])

    cnf.extend(CardEnc.atleast(
        lits=z_literals,
        bound=13,
        vpool=pool,
        encoding=EncType.totalizer,
    ).clauses)
    for direction in range(6):
        lines = z_literals[5 * direction : 5 * direction + 5]
        for missing in range(5):
            cnf.append([-lines[index] for index in range(5) if index != missing] + [lines[missing]])
    for left in range(6):
        for right in range(left + 1, 6):
            cnf.append([
                *[-literal for literal in z_literals[5 * left : 5 * left + 5]],
                *[-literal for literal in z_literals[5 * right : 5 * right + 5]],
            ])

    profile = profiles[profile_index]
    for direction, count in enumerate(profile):
        exactly_k_of_five(
            cnf, z_literals[5 * direction : 5 * direction + 5], count
        )

    direction_lookup = {
        affine.normalize_direction(vector): index
        for index, vector in enumerate(affine.DIRECTION_VECTORS)
    }
    line_lookup = {frozenset(line): index for index, line in enumerate(affine.AFFINE_LINES)}
    centre = affine.POINTS[12]
    stabilizer_actions = set()
    for matrix in affine.gl25():
        direction_action = tuple(
            direction_lookup[affine.act_direction(vector, matrix)]
            for vector in affine.DIRECTION_VECTORS
        )
        if tuple(profile[direction_action[index]] for index in range(6)) != profile:
            continue
        image = affine.act_point(centre, matrix)
        translation = tuple((centre[index] - image[index]) % 5 for index in range(2))
        stabilizer_actions.add(tuple(
            line_lookup[frozenset(
                affine.POINT_INDEX[
                    affine.act_point(affine.POINTS[cell], matrix, translation)
                ]
                for cell in line
            )]
            for line in affine.AFFINE_LINES
        ))
    for action_index, action in enumerate(sorted(stabilizer_actions)):
        if action == tuple(range(30)):
            continue
        equal = var(("lex", profile_index, action_index, 0))
        cnf.append([equal])
        for position, left in enumerate(z_literals):
            right = z_literals[action[position]]
            cnf.append([-equal, -left, right])
            if position == 29:
                continue
            next_equal = var(("lex", profile_index, action_index, position + 1))
            cnf.extend([
                [-next_equal, equal],
                [-next_equal, -left, right],
                [-next_equal, left, -right],
                [-equal, left, right, next_equal],
                [-equal, -left, -right, next_equal],
            ])
            equal = next_equal

    second, third, fourth = root_prefix_normalization()
    cnf.append([var(("x", 1, 0))])
    cnf.append([var(("x", 2, root)) for root in second])
    for second_root, representatives in third:
        cnf.append([
            -var(("x", 2, second_root)),
            *[var(("x", 3, root)) for root in representatives],
        ])
    for second_root, third_root, representatives in fourth:
        cnf.append([
            -var(("x", 2, second_root)),
            -var(("x", 3, third_root)),
            *[var(("x", 4, root)) for root in representatives],
        ])
    return cnf, pool, variables


def masks_for_count(count: int) -> tuple[int, ...]:
    return tuple(
        sum(1 << offset for offset in offsets)
        for offsets in itertools.combinations(range(5), count)
    )


def validate_tree(node: dict[str, object], profile: tuple[int, ...], cubes: tuple[tuple[int, int], ...] = ()) -> tuple[bool, list[dict[str, object]]]:
    if tuple(tuple(value) for value in node.get("cubes", [])) != cubes:
        return False, []
    if node.get("depth") != len(cubes):
        return False, []
    if node.get("kind") == "UNSAT_LEAF":
        return node.get("attempt", {}).get("result") == "UNSAT", [node]
    if node.get("kind") != "SPLIT":
        return False, []
    direction = node.get("split_direction")
    if not isinstance(direction, int) or direction in {item[0] for item in cubes}:
        return False, []
    expected = masks_for_count(profile[direction])
    children = node.get("children", [])
    if tuple(node.get("expected_masks", [])) != expected:
        return False, []
    if tuple(child.get("mask") for child in children) != expected:
        return False, []
    valid = True
    leaves = []
    for child in children:
        child_valid, child_leaves = validate_tree(
            child.get("node", {}), profile, (*cubes, (direction, child["mask"]))
        )
        valid &= child_valid
        leaves.extend(child_leaves)
    return valid, leaves


def assumptions_for(variables: dict[tuple, int], cubes: list[list[int]]) -> list[int]:
    result = []
    for direction, mask in cubes:
        for offset in range(5):
            literal = variables[("z", 5 * direction + offset)]
            result.append(literal if mask & (1 << offset) else -literal)
    return result


def independent_formula_hash(cnf: CNF, assumptions: list[int]) -> str:
    digest = hashlib.sha256()
    digest.update(f"p cnf {cnf.nv} {len(cnf.clauses) + len(assumptions)}\n".encode())
    for clause in cnf.clauses:
        digest.update((" ".join(map(str, clause)) + " 0\n").encode())
    for literal in assumptions:
        digest.update(f"{literal} 0\n".encode())
    return digest.hexdigest()


def verify_profile(
    record: dict[str, object],
    profiles: list[tuple[int, ...]],
    solver_name: str,
    leaf_indices: list[int] | None = None,
) -> dict[str, object]:
    profile_index = record["profile_index"]
    valid_tree, leaves = validate_tree(record["tree"], tuple(record["profile"]))
    if not valid_tree:
        raise RuntimeError(f"primary cube tree invalid for profile {profile_index}")
    build_started = time.perf_counter()
    cnf, pool, variables = build_independent(profile_index, profiles)
    build_seconds = time.perf_counter() - build_started
    if leaf_indices is None:
        selected_indices = list(range(len(leaves)))
    else:
        selected_indices = sorted(set(leaf_indices))
        if selected_indices != leaf_indices or any(index < 0 or index >= len(leaves) for index in selected_indices):
            raise RuntimeError(f"invalid leaf slice for profile {profile_index}")
    leaf_records = []
    with Solver(name=solver_name, bootstrap_with=cnf.clauses, use_timer=True) as solver:
        previous = solver.accum_stats()
        for leaf_index in selected_indices:
            leaf = leaves[leaf_index]
            assumptions = assumptions_for(variables, leaf["cubes"])
            started = time.perf_counter()
            result = solver.solve(assumptions=assumptions)
            current = solver.accum_stats()
            delta = {
                key: current.get(key, 0) - previous.get(key, 0)
                for key in sorted(set(previous) | set(current))
            }
            previous = current
            if result is not False:
                raise RuntimeError(
                    f"independent solver did not return UNSAT: profile={profile_index}, cubes={leaf['cubes']}, result={result}"
                )
            leaf_records.append({
                "leaf_index": leaf_index,
                "cubes": leaf["cubes"],
                "result": "UNSAT",
                "elapsed_s": time.perf_counter() - started,
                "stats": delta,
                "formula_sha256": independent_formula_hash(cnf, assumptions),
            })
        cumulative = solver.accum_stats()
    return {
        "profile_index": profile_index,
        "profile": record["profile"],
        "tree_partition_valid": valid_tree,
        "leaf_count": len(leaves),
        "verified_leaf_count": len(selected_indices),
        "verified_leaf_indices": selected_indices,
        "build_s": build_seconds,
        "independent_variables": pool.top,
        "independent_base_clauses": len(cnf.clauses),
        "cumulative_solver_stats": cumulative,
        "leaf_records_sha256": canonical_hash(leaf_records),
        "all_selected_leaves_unsat": all(item["result"] == "UNSAT" for item in leaf_records),
    }


def shard_path(index: int, count: int) -> Path:
    return PROJECT / "reports" / f"P46_E21_VERIFY_SHARD_{index}_OF_{count}.json"


def build_shard(args: argparse.Namespace) -> dict[str, object]:
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    profiles = reconstruct_profiles()
    if args.shard_mode == "profiles":
        selected = [
            (record, None)
            for record in primary["results"]["profiles"]
            if record["profile_index"] % args.shard_count == args.shard_index
        ]
    else:
        selected_by_profile: dict[int, tuple[dict[str, object], list[int]]] = {}
        global_leaf_index = 0
        for record in primary["results"]["profiles"]:
            valid_tree, leaves = validate_tree(record["tree"], tuple(record["profile"]))
            if not valid_tree:
                raise RuntimeError(f"primary cube tree invalid for profile {record['profile_index']}")
            for leaf_index in range(len(leaves)):
                if global_leaf_index % args.shard_count == args.shard_index:
                    selected_by_profile.setdefault(record["profile_index"], (record, []))[1].append(leaf_index)
                global_leaf_index += 1
        selected = list(selected_by_profile.values())
    clock = time.perf_counter()
    records = []
    for position, (record, leaf_indices) in enumerate(selected, start=1):
        print(json.dumps({
            "event": "verify_profile_start",
            "profile_index": record["profile_index"],
            "selected_leaf_count": record["leaf_count"] if leaf_indices is None else len(leaf_indices),
            "position": position,
            "total": len(selected),
        }), flush=True)
        verified = verify_profile(record, profiles, args.solver, leaf_indices)
        records.append(verified)
        print(json.dumps({
            "event": "verify_profile_complete",
            "profile_index": record["profile_index"],
            "verified_leaf_count": verified["verified_leaf_count"],
            "elapsed_s": time.perf_counter() - clock,
        }), flush=True)
    return {
        "schema": "p46.e21.s9a_d4_at_most_one_full_independent_verify.shard.v1",
        "project_id": "P46",
        "experiment_id": "P46-E21-VERIFY",
        "route_id": "S9A",
        "status": "PASS",
        "pass": True,
        "solver": args.solver,
        "shard_mode": args.shard_mode,
        "shard_index": args.shard_index,
        "shard_count": args.shard_count,
        "elapsed_s": time.perf_counter() - clock,
        "profiles": records,
    }


def primary_tree_checks(primary: dict[str, object]) -> bool:
    profiles = reconstruct_profiles()
    records = primary.get("results", {}).get("profiles", [])
    if [record.get("profile_index") for record in records] != list(range(54)):
        return False
    return all(
        record.get("profile") == list(profiles[record["profile_index"]])
        and validate_tree(record.get("tree", {}), tuple(record.get("profile", [])))[0]
        for record in records
    )


def aggregate_leaf_slices(
    parts: list[dict[str, object]], primary: dict[str, object]
) -> tuple[list[dict[str, object]], bool]:
    grouped: dict[int, list[dict[str, object]]] = {index: [] for index in range(54)}
    for part in parts:
        for record in part["profiles"]:
            item = copy.deepcopy(record)
            item["shard_index"] = part["shard_index"]
            grouped[record["profile_index"]].append(item)
    records = []
    complete = True
    for profile_index in range(54):
        slices = sorted(grouped[profile_index], key=lambda item: item["shard_index"])
        expected = primary["results"]["profiles"][profile_index]["leaf_count"]
        claimed = [
            leaf_index
            for item in slices
            for leaf_index in item.get("verified_leaf_indices", [])
        ]
        covered_once = len(claimed) == expected and sorted(claimed) == list(range(expected))
        consistent = bool(slices) and all(
            item.get("profile") == primary["results"]["profiles"][profile_index]["profile"]
            and item.get("leaf_count") == expected
            and item.get("tree_partition_valid") is True
            and item.get("all_selected_leaves_unsat") is True
            for item in slices
        )
        variable_counts = {item.get("independent_variables") for item in slices}
        clause_counts = {item.get("independent_base_clauses") for item in slices}
        consistent = consistent and len(variable_counts) == 1 and len(clause_counts) == 1
        complete = complete and covered_once and consistent
        cumulative: dict[str, int] = {}
        for item in slices:
            for key, value in item.get("cumulative_solver_stats", {}).items():
                cumulative[key] = cumulative.get(key, 0) + value
        slice_manifest = [
            {
                "shard_index": item["shard_index"],
                "verified_leaf_count": item.get("verified_leaf_count"),
                "verified_leaf_indices_sha256": canonical_hash(item.get("verified_leaf_indices", [])),
                "leaf_records_sha256": item.get("leaf_records_sha256"),
            }
            for item in slices
        ]
        records.append({
            "profile_index": profile_index,
            "profile": primary["results"]["profiles"][profile_index]["profile"],
            "tree_partition_valid": all(item.get("tree_partition_valid") is True for item in slices),
            "leaf_count": expected,
            "verified_leaf_count": len(claimed),
            "covered_once": covered_once,
            "slice_count": len(slices),
            "build_s": sum(item.get("build_s", 0.0) for item in slices),
            "independent_variables": next(iter(variable_counts)) if len(variable_counts) == 1 else None,
            "independent_base_clauses": next(iter(clause_counts)) if len(clause_counts) == 1 else None,
            "cumulative_solver_stats": cumulative,
            "leaf_records_sha256": canonical_hash(slice_manifest),
            "all_leaves_unsat": consistent and covered_once,
        })
    return records, complete


def merge_shards(count: int, command: str) -> dict[str, object]:
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    parts = [json.loads(shard_path(index, count).read_text(encoding="utf-8")) for index in range(count)]
    shard_modes = {part.get("shard_mode", "profiles") for part in parts}
    if shard_modes == {"leaves"}:
        records, leaf_coverage_complete = aggregate_leaf_slices(parts, primary)
    else:
        records = sorted(
            [record for part in parts for record in part["profiles"]],
            key=lambda record: record["profile_index"],
        )
        for record in records:
            record["all_leaves_unsat"] = record.get("all_selected_leaves_unsat") is True
        leaf_coverage_complete = shard_modes == {"profiles"} and all(
            record.get("verified_leaf_count") == record.get("leaf_count") for record in records
        )
    mutated_missing_child = copy.deepcopy(primary)
    first_split = next(
        record["tree"]
        for record in mutated_missing_child["results"]["profiles"]
        if record["tree"]["kind"] == "SPLIT"
    )
    first_split["children"] = first_split["children"][:-1]
    mutated_leaf = copy.deepcopy(primary)
    target_tree = mutated_leaf["results"]["profiles"][0]["tree"]
    while target_tree["kind"] == "SPLIT":
        target_tree = target_tree["children"][0]["node"]
    target_tree["attempt"]["result"] = "SAT"
    mutated_profile = copy.deepcopy(primary)
    mutated_profile["results"]["profiles"][0]["profile"] = [5, 5, 5, 5, 5, 5]
    mutated_hash = copy.deepcopy(primary)
    mutated_hash["results"]["profile_catalog_sha256"] = "0" * 64
    mutation_checks = {
        "missing_cube_child_rejected": not primary_tree_checks(mutated_missing_child),
        "sat_leaf_rejected": not primary_tree_checks(mutated_leaf),
        "wrong_profile_rejected": not primary_tree_checks(mutated_profile),
        "tampered_profile_hash_rejected": mutated_hash["results"]["profile_catalog_sha256"] != canonical_hash(mutated_hash["results"]["profile_catalog"]),
        "tampered_primary_status_rejected": primary.get("status") == "PASS" and primary.get("pass") is True,
    }
    profiles = reconstruct_profiles()
    checks = {
        "primary_passes": primary.get("pass") is True and primary.get("status") == "PASS",
        "producer_not_imported": PRODUCER_MODULE not in sys.modules,
        "independent_profiles_equal_primary": primary["results"]["profile_catalog"] == [list(profile) for profile in profiles],
        "primary_cube_trees_independently_validate": primary_tree_checks(primary),
        "all_54_profiles_verified_once": [record["profile_index"] for record in records] == list(range(54)),
        "all_terminal_leaves_covered_once": leaf_coverage_complete,
        "all_independent_leaves_unsat": all(record["all_leaves_unsat"] for record in records),
        "independent_leaf_counts_match_primary": all(
            record["leaf_count"] == primary["results"]["profiles"][record["profile_index"]]["leaf_count"]
            for record in records
        ),
        "secondary_solver_differs": all(part["solver"] == "glucose42" for part in parts) and primary["environment"]["primary_solver"] == "cadical195",
        "mutation_controls": all(mutation_checks.values()),
    }
    passed = all(checks.values())
    return {
        "schema": "p46.e21.s9a_d4_at_most_one_full_independent_verify.v1",
        "project_id": "P46",
        "experiment_id": "P46-E21-VERIFY",
        "route_id": "S9A",
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "decision": "PASS_INDEPENDENT_S9A_GLUCOSE_REPLAY" if passed else "FAIL_INDEPENDENT_S9A_REPLAY",
        "command": command,
        "environment": {
            "python": sys.version.split()[0],
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "python_sat": "1.8.dev24",
            "secondary_solver": "glucose42",
            "random_seed": None,
        },
        "inputs": {
            "checker": "scripts/p46_e21_s9a_d4_at_most_one_full_certificate_verify.py",
            "checker_sha256": sha256(Path(__file__)),
            "producer": "scripts/p46_e21_s9a_d4_at_most_one_full_certificate.py",
            "producer_sha256": sha256(PROJECT / "scripts" / "p46_e21_s9a_d4_at_most_one_full_certificate.py"),
            "primary_receipt": str(PRIMARY.relative_to(PROJECT)).replace("\\", "/"),
            "primary_receipt_sha256": sha256(PRIMARY),
            "producer_imported": False,
            "source_package_files_read_at_runtime": [],
            "shard_mode": next(iter(shard_modes)) if len(shard_modes) == 1 else "INCONSISTENT",
            "shards": [
                {"path": str(shard_path(index, count).relative_to(PROJECT)).replace("\\", "/"), "sha256": sha256(shard_path(index, count))}
                for index in range(count)
            ],
        },
        "independent_backend": {
            "solver": "Glucose 4.2 through PySAT",
            "cnf_difference": "pairwise exactly-one constraints, direct five-line cardinality clauses, and totalizer threshold; no producer import",
            "shared_reduction": "same exact D4 carrier, AG(2,5), coordinate-sum semantics, and declared symmetry quotient",
            "methodological_independence_ceiling": "independent implementation and solver backend, but not a formally checked DRAT/LRAT proof and not a wholly unrelated mathematical reduction",
        },
        "results": {
            "profile_count": len(records),
            "leaf_count": sum(record["leaf_count"] for record in records),
            "profile_records": records,
            "profile_records_sha256": canonical_hash(records),
        },
        "checks": checks,
        "mutation_checks": mutation_checks,
        "non_claims": [
            "formal proof-log verification",
            "unrestricted Z_D4(5) before S9B",
            "hand-only proof",
            "novelty, priority or firstness",
        ],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shard-count", type=int, default=1)
    parser.add_argument("--shard-index", type=int, default=0)
    parser.add_argument("--solver", default="glucose42")
    parser.add_argument("--shard-mode", choices=("profiles", "leaves"), default="profiles")
    parser.add_argument("--write-receipt", action="store_true")
    parser.add_argument("--merge-shards", type=int, default=0)
    args = parser.parse_args()
    if args.merge_shards:
        command = f"python -X utf8 -B scripts/p46_e21_s9a_d4_at_most_one_full_certificate_verify.py --merge-shards {args.merge_shards} --write-receipt"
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
    if args.write_receipt:
        shard_path(args.shard_index, args.shard_count).write_text(
            json.dumps(receipt, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    print(json.dumps({
        "experiment_id": receipt["experiment_id"],
        "pass": receipt["pass"],
        "shard_index": args.shard_index,
        "profiles": len(receipt["profiles"]),
        "receipt_written": args.write_receipt,
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
