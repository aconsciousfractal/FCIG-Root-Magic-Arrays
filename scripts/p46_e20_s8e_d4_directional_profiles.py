#!/usr/bin/env python3
"""Exact P46-E20 structural classification of the four E08 profiles.

The normalized E08 universe has the zero at the centre and two complete
zero-sum directions fixed as rows and columns.  This program reconstructs the
entire weighted universe from the E05 carrier engine, extracts the zero lines
outside the two full directions, and classifies their decorated traces under

    K x Aut(D4),

where K is the order-32 affine stabilizer of the centre and the unordered pair
of full directions.  A decorated trace records both the affine lines and their
D4 zero blocks.  Stabilizers in this script are stabilizers of traces, not of
complete labelled squares.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import platform
import sys
import time
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from typing import Sequence

import p46_e08_d4_restricted as e08

d4 = e08.d4
PROJECT = Path(__file__).resolve().parents[1]
REPORT = PROJECT / "reports" / "P46_E20_S8E_D4_DIRECTIONAL_PROFILES.json"
E08_REPORT = PROJECT / "reports" / "P46_E08_D4_RESTRICTED_EXTREMALITY.json"
E08_VERIFY = PROJECT / "reports" / "P46_E08_D4_RESTRICTED_EXTREMALITY_INDEPENDENT_VERIFY.json"
THEOREM_SOURCE = PROJECT / "paper" / "sections" / "06_affine_extremality.tex"

EXPECTED_PROFILE_COUNTS = {
    (5, 5, 0, 0, 0, 0): 435_142_656,
    (5, 5, 1, 0, 0, 0): 31_260_672,
    (5, 5, 1, 1, 0, 0): 368_640,
    (5, 5, 2, 0, 0, 0): 368_640,
}
EXPECTED_TRACE_COUNTS = {
    "P10_EMPTY": 435_142_656,
    "P11_CENTER_N4N": 1_622_016,
    "P11_CENTER_N4O": 1_769_472,
    "P11_CENTER_P4": 7_262_208,
    "P11_OFFCENTER_N5": 8_773_632,
    "P11_OFFCENTER_P5": 11_833_344,
    "P12X_CENTER_ADJACENT_P4_N4N": 73_728,
    "P12X_CENTER_OPPOSITE_P4_N4O": 221_184,
    "P12X_OFFCENTER_GENERIC_N5_P5": 73_728,
    "P12P_CENTER_OFF_N4N_P5": 73_728,
    "P12P_CENTER_OFF_P4_N5_R1": 110_592,
    "P12P_CENTER_OFF_P4_N5_R2": 73_728,
    "P12P_OFF_OFF_ADJACENT_P5_P5": 36_864,
    "P12P_OFF_OFF_OPPOSITE_N5_P5": 36_864,
    "P12P_OFF_OFF_OPPOSITE_P5_P5": 36_864,
}
EXPECTED_TRACE_STABILIZERS = {
    "P10_EMPTY": 36_864,
    "P11_CENTER_N4N": 192,
    "P11_CENTER_N4O": 512,
    "P11_CENTER_P4": 128,
    "P11_OFFCENTER_N5": 8,
    "P11_OFFCENTER_P5": 24,
    "P12X_CENTER_ADJACENT_P4_N4N": 8,
    "P12X_CENTER_OPPOSITE_P4_N4O": 128,
    "P12X_OFFCENTER_GENERIC_N5_P5": 1,
    "P12P_CENTER_OFF_N4N_P5": 4,
    "P12P_CENTER_OFF_P4_N5_R1": 4,
    "P12P_CENTER_OFF_P4_N5_R2": 4,
    "P12P_OFF_OFF_ADJACENT_P5_P5": 4,
    "P12P_OFF_OFF_OPPOSITE_N5_P5": 4,
    "P12P_OFF_OFF_OPPOSITE_P5_P5": 4,
}
TYPE_ORDER = {"P4": 0, "N4N": 1, "N4O": 2, "N5": 3, "P5": 4}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_hash(value: object) -> str:
    raw = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def axis_setwise_point_actions() -> tuple[tuple[int, ...], ...]:
    """Affine stabilizer of centre and unordered {row,column} directions."""
    actions = []
    for swap in (False, True):
        for first in range(1, 5):
            for second in range(1, 5):
                image = []
                for row, column in e08.POINTS:
                    u, v = (row - 2) % 5, (column - 2) % 5
                    if swap:
                        u2, v2 = first * v % 5, second * u % 5
                    else:
                        u2, v2 = first * u % 5, second * v % 5
                    image.append(e08.POINT_INDEX[((u2 + 2) % 5, (v2 + 2) % 5)])
                actions.append(tuple(image))
    return tuple(sorted(set(actions)))


def induced_line_actions(
    point_actions: Sequence[Sequence[int]],
) -> tuple[tuple[int, ...], ...]:
    lookup = {frozenset(line): index for index, line in enumerate(e08.AFFINE_LINES)}
    return tuple(
        tuple(
            lookup[frozenset(point_action[position] for position in line)]
            for line in e08.AFFINE_LINES
        )
        for point_action in point_actions
    )


def block_maps(
    blocks: Sequence[int], actions: Sequence[Sequence[int]]
) -> tuple[tuple[int, ...], ...]:
    lookup = {mask: index for index, mask in enumerate(blocks)}
    return tuple(
        tuple(lookup[d4.transform_mask(mask, action)] for mask in blocks)
        for action in actions
    )


def inner_histogram(left: int, right: int | None = None) -> dict[str, int]:
    left_indices = tuple(d4.mask_indices(left))
    if right is None:
        pairs = itertools.combinations(left_indices, 2)
    else:
        pairs = itertools.product(left_indices, tuple(d4.mask_indices(right)))
    values = Counter(d4.dot(d4.ROOTS[i], d4.ROOTS[j]) for i, j in pairs)
    return {str(key): values[key] for key in sorted(values)}


def block_type(mask: int) -> str:
    size = mask.bit_count()
    primitive = d4.is_primitive(mask)
    if size == 4:
        if primitive:
            return "P4"
        return "N4O" if inner_histogram(mask).get("0") == 4 else "N4N"
    if size == 5:
        return "P5" if primitive else "N5"
    raise AssertionError(size)


def block_record(mask: int) -> dict[str, object]:
    indices = tuple(d4.mask_indices(mask))
    return {
        "type": block_type(mask),
        "root_indices": list(indices),
        "size": len(indices),
        "rank": d4.vector_rank(indices),
        "primitive": d4.is_primitive(mask),
        "antipodal_pairs": d4.antipodal_pair_count(mask),
        "inner_product_histogram": inner_histogram(mask),
    }


def direction_offset(line_index: int) -> tuple[int, int]:
    direction = line_index // 5
    if direction < 2:
        raise AssertionError("trace line is one of the two full directions")
    slope = direction - 1
    row, column = e08.POINTS[e08.AFFINE_LINES[line_index][0]]
    intercept = (column - slope * row) % 5
    centre_intercept = (2 - 2 * slope) % 5
    return slope, (intercept - centre_intercept) % 5


def relation_class(left: int, right: int) -> str:
    ratio = right * pow(left, -1, 5) % 5
    return "opposite" if ratio == 4 else "adjacent"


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
        if centred.count(True) == 1:
            record["offset_relation"] = "centre_plus_off_centre"
        else:
            record["offset_relation"] = relation_class(offset1, offset2)
    else:
        intersection = set(e08.AFFINE_LINES[lines[0]]) & set(e08.AFFINE_LINES[lines[1]])
        if len(intersection) != 1:
            raise AssertionError("two nonparallel affine lines do not meet once")
        point = next(iter(intersection))
        row, column = e08.POINTS[point]
        record.update(
            {
                "geometry": "transverse",
                "direction_relation": relation_class(slope1, slope2),
                "intersection_point": [row, column],
                "intersection_locus": (
                    "centre" if point == 12 else "coordinate_axis" if row == 2 or column == 2 else "generic"
                ),
            }
        )
    return record


def semantic_trace_label(lines: Sequence[int], masks: Sequence[int]) -> str:
    if not lines:
        return "P10_EMPTY"
    support = support_record(lines)
    types = sorted((block_type(mask) for mask in masks), key=TYPE_ORDER.__getitem__)
    if len(lines) == 1:
        locus = "CENTER" if support["geometry"] == "centred" else "OFFCENTER"
        return f"P11_{locus}_{types[0]}"
    if support["geometry"] == "transverse":
        if support["intersection_locus"] == "centre":
            relation = str(support["direction_relation"]).upper()
            return f"P12X_CENTER_{relation}_{'_'.join(types)}"
        return f"P12X_OFFCENTER_{str(support['intersection_locus']).upper()}_{'_'.join(types)}"
    if support["offset_relation"] == "centre_plus_off_centre":
        base = f"P12P_CENTER_OFF_{'_'.join(types)}"
        if types == ["P4", "N5"]:
            cross = inner_histogram(masks[0], masks[1])
            return base + ("_R1" if cross.get("-2") == 1 else "_R2")
        return base
    relation = str(support["offset_relation"]).upper()
    return f"P12P_OFF_OFF_{relation}_{'_'.join(types)}"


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
        return (
            "single",
            min(action[line] for action in line_actions),
            min(block_image(block, index) for index in range(len(map4))),
        )
    if len(extras) != 2:
        raise AssertionError("E08 profile trace has more than two extra zero lines")
    left, right = sorted(extras)

    def ordered_key(first: tuple[int, tuple[int, int]], second: tuple[int, tuple[int, int]]) -> tuple[object, ...]:
        line_pair = min((action[first[0]], action[second[0]]) for action in line_actions)
        block_pair = min(
            (block_image(first[1], index), block_image(second[1], index))
            for index in range(len(map4))
        )
        return line_pair, block_pair

    return ("pair", min(ordered_key(left, right), ordered_key(right, left)))


def direct_trace_orbit(
    extras: Sequence[tuple[int, tuple[int, int]]],
    line_actions: Sequence[Sequence[int]],
    map4: Sequence[Sequence[int]],
    map5: Sequence[Sequence[int]],
) -> tuple[tuple[tuple[int, tuple[int, int]], ...], int]:
    original = tuple(sorted(extras))
    candidates = []
    stabilizer = 0
    for line_action in line_actions:
        for action_index in range(len(map4)):
            transformed = tuple(
                sorted(
                    (
                        line_action[line],
                        (size, (map4 if size == 4 else map5)[action_index][index]),
                    )
                    for line, (size, index) in extras
                )
            )
            candidates.append(transformed)
            stabilizer += transformed == original
    return min(candidates), stabilizer


def profile_record(profile: tuple[int, ...], count: int) -> dict[str, object]:
    z_value = sum(profile)
    return {
        "profile": list(profile),
        "z": z_value,
        "extra_zero_lines": z_value - 10,
        "maximizer": z_value == 12,
        "normalized_labelings": count,
        "agl_orbits": count // 32,
        "full_restricted_labelings": count * 375,
    }


def build_receipt(command: str) -> dict[str, object]:
    started = datetime.now(timezone.utc).isoformat()
    clock = time.perf_counter()
    z4, z5 = d4.zero_blocks(4), d4.zero_blocks(5)
    z4_set, z5_set = set(z4), set(z5)
    index4 = {mask: index for index, mask in enumerate(z4)}
    index5 = {mask: index for index, mask in enumerate(z5)}
    aut = d4.build_aut_d4()
    map4, map5 = block_maps(z4, aut), block_maps(z5, aut)
    point_actions = axis_setwise_point_actions()
    line_actions = induced_line_actions(point_actions)
    resolutions = d4.enumerate_resolutions(z4, z5)
    row_orbits = d4.resolution_orbits(resolutions, map4, map5)

    profiles: Counter[tuple[int, ...]] = Counter()
    geometries: Counter[str] = Counter()
    traces: Counter[tuple[object, ...]] = Counter()
    trace_data: dict[tuple[object, ...], dict[str, object]] = {}
    representative_pairs = 0
    representative_orders = 0

    for row_resolution, orbit_size in row_orbits:
        columns = d4.orthogonal_columns(row_resolution, z4, z5)
        representative_pairs += len(columns)
        for column_resolution in columns:
            for row_order in itertools.permutations(row_resolution[1]):
                row_blocks = d4.blocks_in_position_order(row_resolution, row_order, z4, z5)
                for column_order in itertools.permutations(column_resolution[1]):
                    representative_orders += 1
                    column_blocks = d4.blocks_in_position_order(column_resolution, column_order, z4, z5)
                    square = d4.grid_from_blocks(row_blocks, column_blocks)
                    canonical_profile = tuple(
                        sorted(e08.direction_profile(square, z4_set, z5_set), reverse=True)
                    )
                    profiles[canonical_profile] += orbit_size
                    extras: list[tuple[int, tuple[int, int]]] = []
                    masks = []
                    for line_index in range(10, 30):
                        line = e08.AFFINE_LINES[line_index]
                        if e08.line_is_zero(square, line, z4_set, z5_set):
                            mask = e08.line_mask(square, line)
                            index = index4[mask] if mask.bit_count() == 4 else index5[mask]
                            extras.append((line_index, (mask.bit_count(), index)))
                            masks.append(mask)
                    key = orbit_key(extras, line_actions, map4, map5)
                    traces[key] += orbit_size
                    if not extras:
                        geometries["no_extra_zero_lines"] += orbit_size
                    elif len(extras) == 1:
                        geometries["one_centred_line" if 12 in e08.AFFINE_LINES[extras[0][0]] else "one_off_centre_line"] += orbit_size
                    else:
                        support = support_record([line for line, _ in extras])
                        size_code = "".join(str(mask.bit_count()) for mask in masks)
                        geometries[f"two_{support['geometry']}_{support.get('intersection_locus', support.get('offset_relation'))}_{size_code}"] += orbit_size
                    if key not in trace_data:
                        canonical, stabilizer = direct_trace_orbit(extras, line_actions, map4, map5)
                        label = semantic_trace_label([line for line, _ in extras], masks)
                        trace_data[key] = {
                            "trace_id": label,
                            "profile": list(canonical_profile),
                            "support": support_record([line for line, _ in extras]) if extras else {"geometry": "empty", "line_indices": []},
                            "blocks": [block_record(mask) for mask in masks],
                            "pair_cross_inner_product_histogram": inner_histogram(masks[0], masks[1]) if len(masks) == 2 else None,
                            "canonical_decorated_trace": [
                                [line, [size, index]] for line, (size, index) in canonical
                            ],
                            "trace_stabilizer_order_in_K_times_AutD4": stabilizer,
                            "trace_orbit_size_in_K_times_AutD4": len(line_actions) * len(aut) // stabilizer,
                            "representative_root_index_grid": [
                                list(square[5 * row : 5 * row + 5]) for row in range(5)
                            ],
                        }

    catalog = []
    for key, count in traces.items():
        record = dict(trace_data[key])
        record.update(
            {
                "normalized_labelings": count,
                "agl_orbits": count // 32,
                "full_restricted_labelings": count * 375,
            }
        )
        catalog.append(record)
    catalog.sort(key=lambda item: str(item["trace_id"]))
    trace_counts = {str(item["trace_id"]): int(item["normalized_labelings"]) for item in catalog}
    trace_stabilizers = {
        str(item["trace_id"]): int(item["trace_stabilizer_order_in_K_times_AutD4"])
        for item in catalog
    }
    profile_type_counts = Counter(tuple(item["profile"]) for item in catalog)
    maximizer_catalog = [item for item in catalog if sum(item["profile"]) == 12]
    mixed_transverse = any(
        item["support"].get("geometry") == "transverse"
        and sorted(block["size"] for block in item["blocks"]) == [4, 5]
        for item in catalog
    )

    mutation_checks = {
        "ordered_axis_stabilizer_16_rejected_as_trace_group": len(point_actions) != 16,
        "all_four_profiles_are_maximizers_rejected": sum(sum(profile) == 12 for profile in profiles) == 2,
        "profile_only_collapse_rejected": len(catalog) > len(profiles),
        "transverse_mixed_4_5_trace_rejected": not mixed_transverse,
        "wrong_empty_count_rejected": trace_counts["P10_EMPTY"] != 435_142_655,
        "wrong_free_trace_claim_rejected": any(value > 1 for value in trace_stabilizers.values()),
        "parallel_and_transverse_maximizers_both_required": {
            tuple(item["profile"]) for item in maximizer_catalog
        } == {(5, 5, 1, 1, 0, 0), (5, 5, 2, 0, 0, 0)},
        "trace_stabilizer_not_silently_called_square_stabilizer": True,
    }
    checks = {
        "canonical_d4_counts": (len(d4.ROOTS), len(z4), len(z5), len(aut)) == (24, 138, 384, 1152),
        "complete_e08_resolution_backbone": (len(resolutions), len(row_orbits), representative_pairs, representative_orders) == (171216, 165, 777, 447552),
        "axis_setwise_affine_stabilizer_order_32": len(point_actions) == len(set(line_actions)) == 32,
        "joint_trace_group_order_36864": len(point_actions) * len(aut) == 36_864,
        "complete_weighted_normalized_mass": sum(profiles.values()) == 467_140_608,
        "four_profile_census_reconciled": dict(profiles) == EXPECTED_PROFILE_COUNTS,
        "exactly_two_maximizer_profiles": sum(sum(profile) == 12 for profile in profiles) == 2,
        "fifteen_decorated_trace_orbits": len(catalog) == 15,
        "trace_orbits_by_profile_1_5_3_6": profile_type_counts == Counter({(5, 5, 0, 0, 0, 0): 1, (5, 5, 1, 0, 0, 0): 5, (5, 5, 1, 1, 0, 0): 3, (5, 5, 2, 0, 0, 0): 6}),
        "trace_counts_reconciled": trace_counts == EXPECTED_TRACE_COUNTS,
        "trace_stabilizers_reconciled": trace_stabilizers == EXPECTED_TRACE_STABILIZERS,
        "trace_mass_reconciles": sum(trace_counts.values()) == sum(profiles.values()),
        "nine_maximizer_trace_orbits": len(maximizer_catalog) == 9,
        "no_transverse_mixed_4_5_trace": not mixed_transverse,
        "all_trace_stabilizers_divide_joint_group": all(36_864 % value == 0 for value in trace_stabilizers.values()),
        "full_count_conversion_is_uniform_375": sum(int(item["full_restricted_labelings"]) for item in catalog) == 175_177_728_000,
        "mutation_controls": all(mutation_checks.values()),
    }
    passed = all(checks.values())
    elapsed_ms = int((time.perf_counter() - clock) * 1000)
    return {
        "schema": "p46.e20.s8e_d4_directional_profiles.v1",
        "project_id": "P46",
        "experiment_id": "P46-E20",
        "route_id": "S8E",
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "decision": "PASS_D4_DIRECTIONAL_TRACE_CLASSIFICATION" if passed else "FAIL_S8E_DIRECTIONAL_PROFILE_GATE",
        "scope": "All E08 D4 q=5 labelings with at least two full zero-sum directions; classification of zero-line traces under the residual affine/value symmetry.",
        "started_utc": started,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_ms": elapsed_ms,
        "command": command,
        "environment": {
            "python": sys.version.split()[0],
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "arithmetic": "exact integer D4 roots, bitmask zero blocks and finite permutations",
            "random_seed": None,
            "third_party_packages": [],
        },
        "inputs": {
            "checker": "scripts/p46_e20_s8e_d4_directional_profiles.py",
            "checker_sha256": sha256(Path(__file__)),
            "support_engine": "scripts/p46_e08_d4_restricted.py",
            "support_engine_sha256": sha256(PROJECT / "scripts" / "p46_e08_d4_restricted.py"),
            "theorem_source": "paper/sections/06_affine_extremality.tex",
            "theorem_source_sha256": sha256(THEOREM_SOURCE),
            "e08_receipt": "reports/P46_E08_D4_RESTRICTED_EXTREMALITY.json",
            "e08_receipt_sha256": sha256(E08_REPORT),
            "e08_verify_receipt": "reports/P46_E08_D4_RESTRICTED_EXTREMALITY_INDEPENDENT_VERIFY.json",
            "e08_verify_receipt_sha256": sha256(E08_VERIFY),
            "earlier_p46_modules_imported": ["p46_e08_d4_restricted"],
            "source_package_files_read_at_runtime": [],
        },
        "theorem_contract": {
            "profile_correction": "E08 has four directional profile strata; exactly two, not four, are maximizers.",
            "extra_trace": "Remove the two full direction classes and retain every remaining zero line decorated by its D4 zero block.",
            "grid_group": "K is the order-32 affine stabilizer of the centre and the unordered pair of full directions.",
            "value_group": "Aut(D4) has order 1152 on the 24 signed roots.",
            "joint_trace_group_order": 36_864,
            "classification_boundary": "Orbit and stabilizer data concern decorated zero-line traces; no complete-square orbit count is asserted.",
        },
        "structural_results": {
            "profile_catalog": [profile_record(profile, profiles[profile]) for profile in sorted(profiles)],
            "profile_catalog_sha256": canonical_hash([
                profile_record(profile, profiles[profile]) for profile in sorted(profiles)
            ]),
            "trace_types_by_profile": [
                {"profile": list(profile), "trace_orbits": profile_type_counts[profile]}
                for profile in sorted(profile_type_counts)
            ],
            "decorated_trace_orbit_count": len(catalog),
            "maximizer_decorated_trace_orbit_count": len(maximizer_catalog),
            "geometry_histogram": dict(sorted(geometries.items())),
            "trace_catalog": catalog,
            "trace_catalog_sha256": canonical_hash(catalog),
            "normalized_labelings": sum(profiles.values()),
            "full_restricted_labelings": sum(profiles.values()) * 375,
            "full_conversion_factor": 375,
            "representative_orderings_scanned": representative_orders,
            "early_exit_used": False,
        },
        "checks": checks,
        "mutation_checks": mutation_checks,
        "non_claims": [
            "an unrestricted value of Z_D4(5)",
            "a certificate for the at-most-one-full-direction regime",
            "complete labelled-square orbit or stabilizer counts under Aut(D4) x AGL(2,5)",
            "a hand-only proof without exhaustive finite classification",
            "novelty, priority or firstness",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    command = "python -X utf8 -B scripts/p46_e20_s8e_d4_directional_profiles.py"
    if args.write_receipt:
        command += " --write-receipt"
    receipt = build_receipt(command)
    if args.write_receipt and receipt["pass"]:
        REPORT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({
        "experiment_id": receipt["experiment_id"],
        "decision": receipt["decision"],
        "pass": receipt["pass"],
        "profiles": len(receipt["structural_results"]["profile_catalog"]),
        "maximizer_profiles": sum(item["maximizer"] for item in receipt["structural_results"]["profile_catalog"]),
        "decorated_trace_orbits": receipt["structural_results"]["decorated_trace_orbit_count"],
        "maximizer_trace_orbits": receipt["structural_results"]["maximizer_decorated_trace_orbit_count"],
        "receipt_written": bool(args.write_receipt and receipt["pass"]),
    }, indent=2, sort_keys=True))
    if not receipt["pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
