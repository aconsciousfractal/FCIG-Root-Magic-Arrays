#!/usr/bin/env python3
"""Independent exact verifier for the P46-E20 S8E trace theorem.

The verifier imports neither the E20 producer nor its bitmask carrier.  It
uses the E08 verifier's frozenset/simple-basis D4 backend, reconstructs the
affine lines from direction-subgroup cosets, rescans all 447,552 representative
orders, and independently rebuilds the profile and decorated-trace catalogs.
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
from fractions import Fraction
from pathlib import Path
from typing import Sequence

import p46_e08_d4_restricted_verify as base

d4 = base.d4
PROJECT = Path(__file__).resolve().parents[1]
PRIMARY = PROJECT / "reports" / "P46_E20_S8E_D4_DIRECTIONAL_PROFILES.json"
PRODUCER = PROJECT / "scripts" / "p46_e20_s8e_d4_directional_profiles.py"
REPORT = PROJECT / "reports" / "P46_E20_S8E_D4_DIRECTIONAL_PROFILES_INDEPENDENT_VERIFY.json"
TYPE_ORDER = {"P4": 0, "N4N": 1, "N4O": 2, "N5": 3, "P5": 4}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_hash(value: object) -> str:
    raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def standardized_directions() -> tuple[tuple[tuple[int, ...], ...], ...]:
    output = []
    for direction_index, lines in enumerate(base.AFFINE_DIRECTIONS):
        if direction_index == 0:
            key = lambda line: base.POINTS[line[0]][0]
        elif direction_index == 1:
            key = lambda line: base.POINTS[line[0]][1]
        else:
            slope = direction_index - 1
            key = lambda line, slope=slope: (
                base.POINTS[line[0]][1] - slope * base.POINTS[line[0]][0]
            ) % 5
        output.append(tuple(sorted(lines, key=key)))
    return tuple(output)


AFFINE_DIRECTIONS = standardized_directions()
AFFINE_LINES = tuple(line for direction in AFFINE_DIRECTIONS for line in direction)


def support(square: bytes, line: Sequence[int]) -> d4.Block:
    return frozenset(square[position] for position in line if square[position] != d4.CENTER)


def zero_line(square: bytes, line: Sequence[int], z4: set[d4.Block], z5: set[d4.Block]) -> bool:
    block = support(square, line)
    return block in (z4 if len(block) == 4 else z5)


def profile(square: bytes, z4: set[d4.Block], z5: set[d4.Block]) -> tuple[int, ...]:
    return tuple(sum(zero_line(square, line, z4, z5) for line in direction) for direction in AFFINE_DIRECTIONS)


def axis_setwise_point_actions() -> tuple[tuple[int, ...], ...]:
    actions = set()
    for swap in (False, True):
        for first, second in itertools.product(range(1, 5), repeat=2):
            image = []
            for row, column in base.POINTS:
                u, v = (row - 2) % 5, (column - 2) % 5
                target = (first * v % 5, second * u % 5) if swap else (first * u % 5, second * v % 5)
                image.append(base.POINT_INDEX[((target[0] + 2) % 5, (target[1] + 2) % 5)])
            actions.add(tuple(image))
    return tuple(sorted(actions))


def induced_line_actions(point_actions: Sequence[Sequence[int]]) -> tuple[tuple[int, ...], ...]:
    lookup = {frozenset(line): index for index, line in enumerate(AFFINE_LINES)}
    return tuple(
        tuple(lookup[frozenset(action[position] for position in line)] for line in AFFINE_LINES)
        for action in point_actions
    )


def block_maps(
    blocks: Sequence[d4.Block], actions: Sequence[d4.Action]
) -> tuple[tuple[int, ...], ...]:
    lookup = {block: index for index, block in enumerate(blocks)}
    return tuple(tuple(lookup[d4.act_block(block, action)] for block in blocks) for action in actions)


def vector_rank(indices: Sequence[int]) -> int:
    matrix = [[Fraction(value) for value in d4.ROOTS[index]] for index in indices]
    rank = 0
    for column in range(4):
        pivot = next((row for row in range(rank, len(matrix)) if matrix[row][column]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        scale = matrix[rank][column]
        matrix[rank] = [value / scale for value in matrix[rank]]
        for row in range(len(matrix)):
            if row == rank or not matrix[row][column]:
                continue
            factor = matrix[row][column]
            matrix[row] = [value - factor * basis for value, basis in zip(matrix[row], matrix[rank])]
        rank += 1
    return rank


def antipodal_pairs(block: d4.Block) -> int:
    return sum(
        d4.ROOT_INDEX[tuple(-value for value in d4.ROOTS[index])] in block
        for index in block
    ) // 2


def inner_histogram(left: d4.Block, right: d4.Block | None = None) -> dict[str, int]:
    pairs = itertools.combinations(sorted(left), 2) if right is None else itertools.product(sorted(left), sorted(right))
    values = Counter(d4.dot(d4.ROOTS[i], d4.ROOTS[j]) for i, j in pairs)
    return {str(key): values[key] for key in sorted(values)}


def block_type(block: d4.Block) -> str:
    primitive = antipodal_pairs(block) == 0
    if len(block) == 4:
        if primitive:
            return "P4"
        return "N4O" if inner_histogram(block).get("0") == 4 else "N4N"
    if len(block) == 5:
        return "P5" if primitive else "N5"
    raise AssertionError(len(block))


def block_record(block: d4.Block) -> dict[str, object]:
    indices = tuple(sorted(block))
    return {
        "type": block_type(block),
        "root_indices": list(indices),
        "size": len(indices),
        "rank": vector_rank(indices),
        "primitive": antipodal_pairs(block) == 0,
        "antipodal_pairs": antipodal_pairs(block),
        "inner_product_histogram": inner_histogram(block),
    }


def direction_offset(line_index: int) -> tuple[int, int]:
    direction = line_index // 5
    slope = direction - 1
    row, column = base.POINTS[AFFINE_LINES[line_index][0]]
    intercept = (column - slope * row) % 5
    return slope, (intercept - (2 - 2 * slope)) % 5


def relation_class(left: int, right: int) -> str:
    return "opposite" if right * pow(left, -1, 5) % 5 == 4 else "adjacent"


def support_record(lines: Sequence[int]) -> dict[str, object]:
    data = [direction_offset(line) for line in lines]
    centred = [offset == 0 for _, offset in data]
    record: dict[str, object] = {
        "line_indices": list(lines),
        "slopes": [slope for slope, _ in data],
        "offsets_from_centre_line": [offset for _, offset in data],
        "centred_flags": centred,
    }
    if len(lines) == 1:
        record["geometry"] = "centred" if centred[0] else "off_centre"
        return record
    (slope1, offset1), (slope2, offset2) = data
    if slope1 == slope2:
        record["geometry"] = "parallel"
        record["offset_relation"] = (
            "centre_plus_off_centre" if centred.count(True) == 1 else relation_class(offset1, offset2)
        )
    else:
        point = next(iter(set(AFFINE_LINES[lines[0]]) & set(AFFINE_LINES[lines[1]])))
        row, column = base.POINTS[point]
        record.update({
            "geometry": "transverse",
            "direction_relation": relation_class(slope1, slope2),
            "intersection_point": [row, column],
            "intersection_locus": "centre" if point == 12 else "coordinate_axis" if row == 2 or column == 2 else "generic",
        })
    return record


def semantic_label(lines: Sequence[int], blocks: Sequence[d4.Block]) -> str:
    if not lines:
        return "P10_EMPTY"
    geometry = support_record(lines)
    types = sorted((block_type(block) for block in blocks), key=TYPE_ORDER.__getitem__)
    if len(lines) == 1:
        locus = "CENTER" if geometry["geometry"] == "centred" else "OFFCENTER"
        return f"P11_{locus}_{types[0]}"
    if geometry["geometry"] == "transverse":
        if geometry["intersection_locus"] == "centre":
            return f"P12X_CENTER_{str(geometry['direction_relation']).upper()}_{'_'.join(types)}"
        return f"P12X_OFFCENTER_{str(geometry['intersection_locus']).upper()}_{'_'.join(types)}"
    if geometry["offset_relation"] == "centre_plus_off_centre":
        base_label = f"P12P_CENTER_OFF_{'_'.join(types)}"
        if types == ["P4", "N5"]:
            return base_label + ("_R1" if inner_histogram(blocks[0], blocks[1]).get("-2") == 1 else "_R2")
        return base_label
    return f"P12P_OFF_OFF_{str(geometry['offset_relation']).upper()}_{'_'.join(types)}"


def orbit_key(
    extras: Sequence[tuple[int, tuple[int, int]]],
    line_actions: Sequence[Sequence[int]],
    map4: Sequence[Sequence[int]],
    map5: Sequence[Sequence[int]],
) -> tuple[object, ...]:
    if not extras:
        return ("empty",)

    def block_image(block: tuple[int, int], action_index: int) -> tuple[int, int]:
        size, index = block
        return size, (map4 if size == 4 else map5)[action_index][index]

    if len(extras) == 1:
        line, block = extras[0]
        return ("single", min(action[line] for action in line_actions), min(block_image(block, index) for index in range(len(map4))))
    left, right = sorted(extras)

    def ordered(first: tuple[int, tuple[int, int]], second: tuple[int, tuple[int, int]]) -> tuple[object, ...]:
        return (
            min((action[first[0]], action[second[0]]) for action in line_actions),
            min((block_image(first[1], index), block_image(second[1], index)) for index in range(len(map4))),
        )

    return ("pair", min(ordered(left, right), ordered(right, left)))


def direct_orbit(
    extras: Sequence[tuple[int, tuple[int, int]]],
    line_actions: Sequence[Sequence[int]],
    map4: Sequence[Sequence[int]],
    map5: Sequence[Sequence[int]],
) -> tuple[tuple[tuple[int, tuple[int, int]], ...], int]:
    original = tuple(sorted(extras))
    images = []
    stabilizer = 0
    for line_action in line_actions:
        for action_index in range(len(map4)):
            image = tuple(sorted(
                (line_action[line], (size, (map4 if size == 4 else map5)[action_index][index]))
                for line, (size, index) in extras
            ))
            images.append(image)
            stabilizer += image == original
    return min(images), stabilizer


def profile_record(value: tuple[int, ...], count: int) -> dict[str, object]:
    return {
        "profile": list(value), "z": sum(value), "extra_zero_lines": sum(value) - 10,
        "maximizer": sum(value) == 12, "normalized_labelings": count,
        "agl_orbits": count // 32, "full_restricted_labelings": count * 375,
    }


def catalog_core(catalog: Sequence[dict[str, object]]) -> list[dict[str, object]]:
    return [
        {key: value for key, value in item.items() if key != "representative_root_index_grid"}
        for item in catalog
    ]


def reconstruct() -> dict[str, object]:
    blocks4, blocks5 = d4.blocks_of_size(4), d4.blocks_of_size(5)
    z4, z5 = set(blocks4), set(blocks5)
    index4 = {block: index for index, block in enumerate(blocks4)}
    index5 = {block: index for index, block in enumerate(blocks5)}
    actions = d4.aut_d4_from_simple_basis_images()
    map4, map5 = block_maps(blocks4, actions), block_maps(blocks5, actions)
    point_actions = axis_setwise_point_actions()
    line_actions = induced_line_actions(point_actions)
    resolutions = d4.enumerate_resolutions(blocks4, blocks5)
    row_orbits = d4.resolution_orbits(resolutions, actions)

    profiles: Counter[tuple[int, ...]] = Counter()
    geometries: Counter[str] = Counter()
    traces: Counter[tuple[object, ...]] = Counter()
    trace_data: dict[tuple[object, ...], dict[str, object]] = {}
    representative_pairs = 0
    orderings = 0
    for row_resolution, orbit_size in row_orbits:
        columns = d4.orthogonal_columns(row_resolution, blocks4, blocks5)
        representative_pairs += len(columns)
        for column_resolution in columns:
            for row_order in itertools.permutations(row_resolution[1]):
                row_blocks = d4.positioned_blocks(row_resolution, row_order)
                for column_order in itertools.permutations(column_resolution[1]):
                    orderings += 1
                    column_blocks = d4.positioned_blocks(column_resolution, column_order)
                    square = d4.intersection_grid(row_blocks, column_blocks)
                    value = tuple(sorted(profile(square, z4, z5), reverse=True))
                    profiles[value] += orbit_size
                    extras = []
                    blocks = []
                    for line_index in range(10, 30):
                        line = AFFINE_LINES[line_index]
                        if zero_line(square, line, z4, z5):
                            block = support(square, line)
                            index = index4[block] if len(block) == 4 else index5[block]
                            extras.append((line_index, (len(block), index)))
                            blocks.append(block)
                    key = orbit_key(extras, line_actions, map4, map5)
                    traces[key] += orbit_size
                    if not extras:
                        geometries["no_extra_zero_lines"] += orbit_size
                    elif len(extras) == 1:
                        geometries["one_centred_line" if 12 in AFFINE_LINES[extras[0][0]] else "one_off_centre_line"] += orbit_size
                    else:
                        geometry = support_record([line for line, _ in extras])
                        size_code = "".join(str(len(block)) for block in blocks)
                        geometries[f"two_{geometry['geometry']}_{geometry.get('intersection_locus', geometry.get('offset_relation'))}_{size_code}"] += orbit_size
                    if key not in trace_data:
                        canonical, stabilizer = direct_orbit(extras, line_actions, map4, map5)
                        trace_data[key] = {
                            "trace_id": semantic_label([line for line, _ in extras], blocks),
                            "profile": list(value),
                            "support": support_record([line for line, _ in extras]) if extras else {"geometry": "empty", "line_indices": []},
                            "blocks": [block_record(block) for block in blocks],
                            "pair_cross_inner_product_histogram": inner_histogram(blocks[0], blocks[1]) if len(blocks) == 2 else None,
                            "canonical_decorated_trace": [[line, [size, index]] for line, (size, index) in canonical],
                            "trace_stabilizer_order_in_K_times_AutD4": stabilizer,
                            "trace_orbit_size_in_K_times_AutD4": 32 * len(actions) // stabilizer,
                            "representative_root_index_grid": [list(square[5 * row : 5 * row + 5]) for row in range(5)],
                        }
    catalog = []
    for key, count in traces.items():
        record = dict(trace_data[key])
        record.update({"normalized_labelings": count, "agl_orbits": count // 32, "full_restricted_labelings": count * 375})
        catalog.append(record)
    catalog.sort(key=lambda item: str(item["trace_id"]))
    return {
        "counts": {
            "roots": len(d4.ROOTS), "z4": len(blocks4), "z5": len(blocks5), "aut": len(actions),
            "resolutions": len(resolutions), "row_orbits": len(row_orbits), "representative_pairs": representative_pairs,
            "representative_orderings": orderings, "normalized_labelings": sum(profiles.values()),
        },
        "group_orders": {"K": len(point_actions), "AutD4": len(actions), "joint": len(point_actions) * len(actions)},
        "profile_catalog": [profile_record(value, profiles[value]) for value in sorted(profiles)],
        "trace_types_by_profile": [
            {"profile": list(value), "trace_orbits": count}
            for value, count in sorted(Counter(tuple(item["profile"]) for item in catalog).items())
        ],
        "geometry_histogram": dict(sorted(geometries.items())),
        "trace_catalog": catalog,
    }


def primary_comparisons(primary: dict[str, object], independent: dict[str, object]) -> dict[str, bool]:
    results = primary["structural_results"]
    catalog = independent["trace_catalog"]
    primary_catalog = results["trace_catalog"]
    return {
        "primary_passes": primary.get("pass") is True and primary.get("status") == "PASS",
        "producer_not_imported": "p46_e20_s8e_d4_directional_profiles" not in sys.modules,
        "profile_correction_equal": primary["theorem_contract"]["profile_correction"] == "E08 has four directional profile strata; exactly two, not four, are maximizers.",
        "group_orders_equal": independent["group_orders"] == {"K": 32, "AutD4": 1152, "joint": primary["theorem_contract"]["joint_trace_group_order"]},
        "profile_catalog_equal": results["profile_catalog"] == independent["profile_catalog"],
        "profile_hash_valid": results["profile_catalog_sha256"] == canonical_hash(results["profile_catalog"]),
        "trace_types_by_profile_equal": results["trace_types_by_profile"] == independent["trace_types_by_profile"],
        "geometry_histogram_equal": results["geometry_histogram"] == independent["geometry_histogram"],
        "trace_catalog_core_equal": catalog_core(primary_catalog) == catalog_core(catalog),
        "trace_catalog_hash_valid": results["trace_catalog_sha256"] == canonical_hash(primary_catalog),
        "trace_counts_equal": results["decorated_trace_orbit_count"] == len(catalog) == 15,
        "maximizer_trace_counts_equal": results["maximizer_decorated_trace_orbit_count"] == sum(sum(item["profile"]) == 12 for item in catalog) == 9,
        "normalized_mass_equal": results["normalized_labelings"] == independent["counts"]["normalized_labelings"] == 467_140_608,
        "full_mass_equal": results["full_restricted_labelings"] == 175_177_728_000,
        "all_primary_witnesses_independently_match_trace": all(
            semantic_label(
                item["support"]["line_indices"],
                [support(bytes(sum(item["representative_root_index_grid"], [])), AFFINE_LINES[index]) for index in item["support"]["line_indices"]],
            ) == item["trace_id"]
            for item in primary_catalog
        ),
        "primary_declares_no_early_exit": results["early_exit_used"] is False,
        "primary_status_passes": primary["status"] == "PASS" and primary["pass"] is True,
    }


def build_receipt(command: str) -> dict[str, object]:
    if not PRIMARY.exists():
        raise FileNotFoundError(PRIMARY)
    started = datetime.now(timezone.utc).isoformat()
    clock = time.perf_counter()
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    independent = reconstruct()
    comparisons = primary_comparisons(primary, independent)

    def mutated(path: Sequence[str], value: object) -> dict[str, object]:
        payload = copy.deepcopy(primary)
        target = payload
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        return payload

    bad_profile = mutated(("structural_results", "profile_catalog"), [])
    bad_trace_count = mutated(("structural_results", "decorated_trace_orbit_count"), 4)
    bad_max_trace = mutated(("structural_results", "maximizer_decorated_trace_orbit_count"), 2)
    bad_group = mutated(("theorem_contract", "joint_trace_group_order"), 18_432)
    bad_hash = mutated(("structural_results", "trace_catalog_sha256"), "0" * 64)
    bad_boundary = mutated(("status",), "FAIL")
    bad_early = mutated(("structural_results", "early_exit_used"), True)
    mutation_checks = {
        "missing_profile_catalog_rejected": not all(primary_comparisons(bad_profile, independent).values()),
        "profile_only_trace_collapse_rejected": not all(primary_comparisons(bad_trace_count, independent).values()),
        "wrong_maximizer_trace_count_rejected": not all(primary_comparisons(bad_max_trace, independent).values()),
        "ordered_axis_group_substitution_rejected": not all(primary_comparisons(bad_group, independent).values()),
        "tampered_trace_hash_rejected": not all(primary_comparisons(bad_hash, independent).values()),
        "automatic_claim_promotion_rejected": not all(primary_comparisons(bad_boundary, independent).values()),
        "early_exit_rejected": not all(primary_comparisons(bad_early, independent).values()),
        "four_profiles_not_confused_with_four_maximizers": sum(item["maximizer"] for item in independent["profile_catalog"]) == 2,
    }
    checks = {
        "independent_carrier_and_universe_counts": independent["counts"] == {
            "roots": 24, "z4": 138, "z5": 384, "aut": 1152, "resolutions": 171216,
            "row_orbits": 165, "representative_pairs": 777, "representative_orderings": 447552,
            "normalized_labelings": 467140608,
        },
        "independent_group_orders": independent["group_orders"] == {"K": 32, "AutD4": 1152, "joint": 36864},
        "independent_four_profiles": len(independent["profile_catalog"]) == 4,
        "independent_two_maximizer_profiles": sum(item["maximizer"] for item in independent["profile_catalog"]) == 2,
        "independent_fifteen_trace_orbits": len(independent["trace_catalog"]) == 15,
        "independent_nine_maximizer_trace_orbits": sum(sum(item["profile"]) == 12 for item in independent["trace_catalog"]) == 9,
        "all_primary_comparisons": all(comparisons.values()),
        "mutation_controls": all(mutation_checks.values()),
    }
    passed = all(checks.values())
    return {
        "schema": "p46.e20.s8e_d4_directional_profiles_independent_verify.v1",
        "project_id": "P46",
        "experiment_id": "P46-E20-VERIFY",
        "route_id": "S8E",
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "decision": "PASS_INDEPENDENT_D4_DIRECTIONAL_TRACE_RECONSTRUCTION" if passed else "FAIL_INDEPENDENT_S8E_VERIFY",
        "scope": "Independent frozenset/simple-basis reconstruction of all E08 profiles and decorated zero-line trace orbits.",
        "started_utc": started,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_ms": int((time.perf_counter() - clock) * 1000),
        "command": command,
        "environment": {"python": sys.version.split()[0], "implementation": platform.python_implementation(), "platform": platform.platform(), "third_party_packages": [], "random_seed": None},
        "inputs": {
            "checker": "scripts/p46_e20_s8e_d4_directional_profiles_verify.py",
            "checker_sha256": sha256(Path(__file__)),
            "producer": "scripts/p46_e20_s8e_d4_directional_profiles.py",
            "producer_sha256": sha256(PRODUCER),
            "primary_receipt": "reports/P46_E20_S8E_D4_DIRECTIONAL_PROFILES.json",
            "primary_receipt_sha256": sha256(PRIMARY),
            "support_engine": "scripts/p46_e08_d4_restricted_verify.py",
            "support_engine_sha256": sha256(PROJECT / "scripts" / "p46_e08_d4_restricted_verify.py"),
            "producer_imported": False,
            "source_package_files_read_at_runtime": [],
        },
        "backend": "frozenset zero blocks; Aut(D4) from simple-basis Gram images; affine lines from subgroup cosets; independent weighted scan",
        "independent_results": {
            "counts": independent["counts"],
            "group_orders": independent["group_orders"],
            "profile_catalog": independent["profile_catalog"],
            "trace_types_by_profile": independent["trace_types_by_profile"],
            "geometry_histogram": independent["geometry_histogram"],
            "trace_catalog_core": catalog_core(independent["trace_catalog"]),
            "trace_catalog_core_sha256": canonical_hash(catalog_core(independent["trace_catalog"])),
        },
        "primary_comparisons": comparisons,
        "checks": checks,
        "mutation_checks": mutation_checks,
        "non_claims": ["unrestricted Z_D4(5)", "complete-square orbit counts", "novelty or automatic claim promotion"],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    command = "python -X utf8 -B scripts/p46_e20_s8e_d4_directional_profiles_verify.py"
    if args.write_receipt:
        command += " --write-receipt"
    receipt = build_receipt(command)
    if args.write_receipt and receipt["pass"]:
        REPORT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({"experiment_id": receipt["experiment_id"], "decision": receipt["decision"], "pass": receipt["pass"], "comparisons": sum(receipt["primary_comparisons"].values()), "mutations": sum(receipt["mutation_checks"].values()), "receipt_written": bool(args.write_receipt and receipt["pass"])}, indent=2, sort_keys=True))
    if not receipt["pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
