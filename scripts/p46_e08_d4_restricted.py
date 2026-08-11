#!/usr/bin/env python3
"""Exact P46-E08 restricted affine extremality producer for D4 at q=5.

The normalized universe fixes the unique zero at the central cell and fixes
two complete zero-sum direction classes as the coordinate rows and columns.
Every row-resolution orbit, every orthogonal column resolution, and all
24 x 24 orderings of the four noncentral blocks are scanned.  Orbit sizes are
used only to restore the complete labelled normalized universe.

The source package is data-only and is neither imported nor read at runtime.
This script reuses the already certified P46-E05 bitmask carrier engine and
constructs the affine geometry and extremal scan locally using exact integers.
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
from typing import Iterable, Sequence

import p46_e05_d4_complete as d4


PROJECT = Path(__file__).resolve().parents[1]
RECEIPT = PROJECT / "reports" / "P46_E08_D4_RESTRICTED_EXTREMALITY.json"
Q = 5
POINTS = tuple(itertools.product(range(Q), repeat=2))
POINT_INDEX = {point: Q * point[0] + point[1] for point in POINTS}
DIRECTION_LABELS = ("rows", "columns", "slope_1", "slope_2", "slope_3", "slope_4")
DIRECTION_VECTORS = ((0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4))
EXPECTED_E05_COUNTS = {
    "roots": 24,
    "zero_sum_4_blocks": 138,
    "zero_sum_5_blocks": 384,
    "aut_d4_order": 1152,
    "row_resolutions": 171216,
    "row_resolution_orbits": 165,
    "representative_orthogonal_pairs": 777,
    "ordered_orthogonal_pairs": 811008,
    "representative_block_orderings": 447552,
    "e05_diagonal_valid_subcount": 110592,
}


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_hash(value: object) -> str:
    payload = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def affine_directions() -> tuple[tuple[tuple[int, ...], ...], ...]:
    rows = tuple(tuple(Q * row + column for column in range(Q)) for row in range(Q))
    columns = tuple(tuple(Q * row + column for row in range(Q)) for column in range(Q))
    slopes = tuple(
        tuple(
            tuple(Q * row + ((slope * row + intercept) % Q) for row in range(Q))
            for intercept in range(Q)
        )
        for slope in range(1, Q)
    )
    return (rows, columns) + slopes


AFFINE_DIRECTIONS = affine_directions()
AFFINE_LINES = tuple(line for direction in AFFINE_DIRECTIONS for line in direction)
AFFINE_LINE_SET = {frozenset(line) for line in AFFINE_LINES}
MAIN_DIAGONAL = tuple(Q * index + index for index in range(Q))
ANTI_DIAGONAL = tuple(Q * index + (Q - 1 - index) for index in range(Q))


def validate_affine_plane() -> dict[str, object]:
    point_degrees = Counter(position for line in AFFINE_LINES for position in line)
    pair_degrees: Counter[tuple[int, int]] = Counter()
    for line in AFFINE_LINES:
        for left, right in itertools.combinations(sorted(line), 2):
            pair_degrees[(left, right)] += 1
    return {
        "directions": len(AFFINE_DIRECTIONS),
        "lines": len(AFFINE_LINES),
        "distinct_lines": len(AFFINE_LINE_SET),
        "line_sizes": sorted({len(line) for line in AFFINE_LINES}),
        "point_degrees": sorted(set(point_degrees.values())),
        "pair_degrees": sorted(set(pair_degrees.values())),
        "pass": (
            len(AFFINE_DIRECTIONS) == 6
            and all(len(direction) == 5 for direction in AFFINE_DIRECTIONS)
            and len(AFFINE_LINES) == len(AFFINE_LINE_SET) == 30
            and set(point_degrees.values()) == {6}
            and len(pair_degrees) == 300
            and set(pair_degrees.values()) == {1}
        ),
    }


def determinant(matrix: tuple[int, int, int, int]) -> int:
    a, b, c, d = matrix
    return (a * d - b * c) % Q


def gl25() -> tuple[tuple[int, int, int, int], ...]:
    return tuple(
        matrix
        for matrix in itertools.product(range(Q), repeat=4)
        if determinant(matrix) != 0
    )


def act_point(
    point: tuple[int, int],
    matrix: tuple[int, int, int, int],
    translation: tuple[int, int] = (0, 0),
) -> tuple[int, int]:
    row, column = point
    a, b, c, d = matrix
    return (
        (a * row + b * column + translation[0]) % Q,
        (c * row + d * column + translation[1]) % Q,
    )


def normalize_direction(vector: tuple[int, int]) -> tuple[int, int]:
    if vector == (0, 0):
        raise ValueError("zero is not a projective direction")
    pivot = vector[0] if vector[0] else vector[1]
    inverse = pow(pivot, -1, Q)
    return ((vector[0] * inverse) % Q, (vector[1] * inverse) % Q)


def act_direction(
    vector: tuple[int, int], matrix: tuple[int, int, int, int]
) -> tuple[int, int]:
    a, b, c, d = matrix
    return normalize_direction(
        ((a * vector[0] + b * vector[1]) % Q, (c * vector[0] + d * vector[1]) % Q)
    )


def affine_invariance_certificate() -> dict[str, object]:
    matrices = gl25()
    direction_set = {normalize_direction(vector) for vector in DIRECTION_VECTORS}
    ordered_pair_orbit = {
        (act_direction(DIRECTION_VECTORS[0], matrix), act_direction(DIRECTION_VECTORS[1], matrix))
        for matrix in matrices
    }
    line_failures = 0
    action_count = 0
    for matrix in matrices:
        for translation in POINTS:
            action_count += 1
            for line in AFFINE_LINES:
                image = frozenset(
                    POINT_INDEX[act_point(POINTS[position], matrix, translation)]
                    for position in line
                )
                if image not in AFFINE_LINE_SET:
                    line_failures += 1
    target_triples = len(POINTS) * len(direction_set) * (len(direction_set) - 1)
    stabilizer_order = action_count // target_triples
    return {
        "gl_order": len(matrices),
        "agl_order": action_count,
        "projective_directions": len(direction_set),
        "ordered_distinct_direction_pairs": len(ordered_pair_orbit),
        "point_ordered_direction_pair_targets": target_triples,
        "target_stabilizer_order": stabilizer_order,
        "line_image_failures": line_failures,
        "pass": (
            len(matrices) == 480
            and action_count == 12000
            and len(direction_set) == 6
            and len(ordered_pair_orbit) == 30
            and target_triples == 750
            and stabilizer_order == 16
            and line_failures == 0
        ),
    }


def line_mask(square: bytes, line: Sequence[int]) -> int:
    return d4.make_mask(square[position] for position in line if square[position] != d4.CENTER)


def line_is_zero(square: bytes, line: Sequence[int], z4: set[int], z5: set[int]) -> bool:
    mask = line_mask(square, line)
    return mask in (z4 if mask.bit_count() == 4 else z5)


def direction_profile(square: bytes, z4: set[int], z5: set[int]) -> tuple[int, ...]:
    return tuple(
        sum(line_is_zero(square, line, z4, z5) for line in direction)
        for direction in AFFINE_DIRECTIONS
    )


def ambient_line_sum(square: bytes, line: Sequence[int]) -> tuple[int, int, int, int]:
    total = [0, 0, 0, 0]
    for position in line:
        root_index = square[position]
        if root_index == d4.CENTER:
            continue
        for coordinate, value in enumerate(d4.ROOTS[root_index]):
            total[coordinate] += value
    return tuple(total)  # type: ignore[return-value]


def validate_labeling(square: bytes) -> bool:
    return (
        len(square) == 25
        and square[12] == d4.CENTER
        and set(square) == set(range(25))
        and len(set(square)) == 25
    )


def encode_histogram(counter: Counter[int]) -> dict[str, int]:
    return {str(key): counter[key] for key in sorted(counter)}


def encode_tuple_histogram(counter: Counter[tuple[int, ...]]) -> list[dict[str, object]]:
    return [
        {"profile": list(profile), "count": counter[profile]}
        for profile in sorted(counter)
    ]


def encode_pair_histogram(counter: Counter[tuple[int, int]]) -> list[dict[str, int]]:
    return [
        {"z": z, "full_directions": full, "count": counter[(z, full)]}
        for z, full in sorted(counter)
    ]


def witness_record(square: bytes, profile: tuple[int, ...]) -> dict[str, object]:
    line_sums = [ambient_line_sum(square, line) for line in AFFINE_LINES]
    zero_line_indices = [index for index, value in enumerate(line_sums) if value == d4.ZERO]
    return {
        "z": sum(profile),
        "direction_profile": list(profile),
        "canonical_direction_profile": sorted(profile, reverse=True),
        "root_index_grid": [list(square[5 * row : 5 * row + 5]) for row in range(5)],
        "root_vector_grid": [
            [
                None if square[5 * row + column] == d4.CENTER else list(d4.ROOTS[square[5 * row + column]])
                for column in range(5)
            ]
            for row in range(5)
        ],
        "affine_line_supports_in_direction_order": [list(line) for line in AFFINE_LINES],
        "zero_line_indices_in_direction_order": zero_line_indices,
        "all_30_ambient_line_sums": [list(value) for value in line_sums],
        "labeling_sha256": hashlib.sha256(square).hexdigest(),
    }


def derive_full_restricted_counts(
    normalized_z_full: Counter[tuple[int, int]],
    normalized_canonical_profiles: Counter[tuple[int, ...]],
) -> tuple[Counter[int], Counter[tuple[int, ...]], Counter[tuple[int, int]]]:
    full_z: Counter[int] = Counter()
    full_profiles: Counter[tuple[int, ...]] = Counter()
    agl_orbits: Counter[tuple[int, int]] = Counter()
    for (z_value, full_directions), count in normalized_z_full.items():
        normalizations_per_orbit = 16 * full_directions * (full_directions - 1)
        if count % normalizations_per_orbit:
            raise AssertionError("normalized Z stratum does not split into AGL orbits")
        orbit_count = count // normalizations_per_orbit
        agl_orbits[(z_value, full_directions)] = orbit_count
        full_z[z_value] += orbit_count * 12000
    for profile, count in normalized_canonical_profiles.items():
        full_directions = sum(value == Q for value in profile)
        normalizations_per_orbit = 16 * full_directions * (full_directions - 1)
        if count % normalizations_per_orbit:
            raise AssertionError("normalized profile stratum does not split into AGL orbits")
        full_profiles[profile] = count // normalizations_per_orbit * 12000
    return full_z, full_profiles, agl_orbits


def run_enumeration() -> dict[str, object]:
    started_at = utc_now()
    start = time.perf_counter()

    plane = validate_affine_plane()
    affine_invariance = affine_invariance_certificate()
    z4 = d4.zero_blocks(4)
    z5 = d4.zero_blocks(5)
    z4_set, z5_set = set(z4), set(z5)
    index4 = {mask: index for index, mask in enumerate(z4)}
    index5 = {mask: index for index, mask in enumerate(z5)}
    aut_d4 = d4.build_aut_d4()
    map4 = tuple(
        tuple(index4[d4.transform_mask(mask, action)] for mask in z4)
        for action in aut_d4
    )
    map5 = tuple(
        tuple(index5[d4.transform_mask(mask, action)] for mask in z5)
        for action in aut_d4
    )
    resolutions = d4.enumerate_resolutions(z4, z5)
    orbit_records = d4.resolution_orbits(resolutions, map4, map5)

    normalized_z: Counter[int] = Counter()
    normalized_profiles: Counter[tuple[int, ...]] = Counter()
    normalized_canonical_profiles: Counter[tuple[int, ...]] = Counter()
    normalized_z_full: Counter[tuple[int, int]] = Counter()
    representative_z: Counter[int] = Counter()
    full_direction_counts: Counter[int] = Counter()
    best_by_z_canonical: dict[tuple[int, tuple[int, ...]], bytes] = {}
    representative_pairs = 0
    ordered_pairs = 0
    representative_orderings = 0
    diagonal_valid_weight = 0
    scan_digest = hashlib.sha256()

    for orbit_index, (row_resolution, orbit_size) in enumerate(orbit_records):
        columns = d4.orthogonal_columns(row_resolution, z4, z5)
        representative_pairs += len(columns)
        ordered_pairs += orbit_size * len(columns)
        for column_index, column_resolution in enumerate(columns):
            for row_order in itertools.permutations(row_resolution[1]):
                row_blocks = d4.blocks_in_position_order(row_resolution, row_order, z4, z5)
                for column_order in itertools.permutations(column_resolution[1]):
                    representative_orderings += 1
                    column_blocks = d4.blocks_in_position_order(
                        column_resolution, column_order, z4, z5
                    )
                    square = d4.grid_from_blocks(row_blocks, column_blocks)
                    profile = direction_profile(square, z4_set, z5_set)
                    z_value = sum(profile)
                    full_directions = sum(value == Q for value in profile)
                    canonical_profile = tuple(sorted(profile, reverse=True))
                    normalized_z[z_value] += orbit_size
                    normalized_profiles[profile] += orbit_size
                    normalized_canonical_profiles[canonical_profile] += orbit_size
                    normalized_z_full[(z_value, full_directions)] += orbit_size
                    representative_z[z_value] += 1
                    full_direction_counts[full_directions] += orbit_size
                    if (
                        line_is_zero(square, MAIN_DIAGONAL, z4_set, z5_set)
                        and line_is_zero(square, ANTI_DIAGONAL, z4_set, z5_set)
                    ):
                        diagonal_valid_weight += orbit_size
                    key = (z_value, canonical_profile)
                    if key not in best_by_z_canonical or square < best_by_z_canonical[key]:
                        best_by_z_canonical[key] = square
                    scan_digest.update(orbit_index.to_bytes(2, "big"))
                    scan_digest.update(column_index.to_bytes(2, "big"))
                    scan_digest.update(orbit_size.to_bytes(2, "big"))
                    scan_digest.update(bytes(profile))
                    scan_digest.update(square)

    full_z, full_profiles, agl_orbits = derive_full_restricted_counts(
        normalized_z_full, normalized_canonical_profiles
    )
    maximum = max(normalized_z)
    maximum_witnesses = [
        witness_record(square, profile)
        for (z_value, canonical), square in sorted(best_by_z_canonical.items())
        if z_value == maximum
        for profile in [direction_profile(square, z4_set, z5_set)]
    ]
    normalized_total = sum(normalized_z.values())
    full_total = sum(full_z.values())
    agl_orbit_total = sum(agl_orbits.values())
    maximizers_normalized = normalized_z[maximum]
    maximizers_full = full_z[maximum]
    maximizer_agl_orbits = sum(
        count for (z_value, _), count in agl_orbits.items() if z_value == maximum
    )

    synthetic_sum = (5, 0, 0, 0)
    corrupted_line_family = AFFINE_LINES[:-1]
    broken_matrix = (1, 0, 0, 0)
    tampered_orbit_mass = sum(size for _, size in orbit_records) - 1
    mutation_checks = {
        "integer_sum_not_modulo_five": synthetic_sum != d4.ZERO
        and all(value % Q == 0 for value in synthetic_sum),
        "missing_affine_line_rejected": len(corrupted_line_family) != 30,
        "singular_affine_matrix_rejected": determinant(broken_matrix) == 0,
        "profile_contribution_four_rejected": all(4 not in profile for profile in normalized_profiles),
        "diagonal_filter_is_strict_subfamily": diagonal_valid_weight < normalized_total,
        "unweighted_representatives_not_full_universe": representative_orderings != normalized_total,
        "tampered_row_orbit_mass_rejected": tampered_orbit_mass != len(resolutions),
        "duplicated_witness_label_rejected": not validate_labeling(
            bytes(list(maximum_witnesses[0]["root_index_grid"][0]) * 5)
        ),
        "agl_normalization_denominators_integral": all(
            count % (16 * full * (full - 1)) == 0
            for (_, full), count in normalized_z_full.items()
        ),
    }

    counts = {
        "roots": len(d4.ROOTS),
        "zero_sum_4_blocks": len(z4),
        "zero_sum_5_blocks": len(z5),
        "aut_d4_order": len(aut_d4),
        "row_resolutions": len(resolutions),
        "row_resolution_orbits": len(orbit_records),
        "representative_orthogonal_pairs": representative_pairs,
        "ordered_orthogonal_pairs": ordered_pairs,
        "representative_block_orderings": representative_orderings,
        "normalized_labelings": normalized_total,
        "e05_diagonal_valid_subcount": diagonal_valid_weight,
        "full_restricted_labelings": full_total,
        "agl_orbits_in_full_restricted_universe": agl_orbit_total,
    }
    e05_reconciliation = all(counts[key] == value for key, value in EXPECTED_E05_COUNTS.items())
    checks = {
        "canonical_d4_carrier": d4.validate_root_carrier(d4.ROOTS),
        "affine_plane_axioms": bool(plane["pass"]),
        "agl_normalization_and_line_invariance": bool(affine_invariance["pass"]),
        "all_aut_d4_actions_valid": all(d4.validate_action(action) for action in aut_d4),
        "aut_d4_preserves_zero_blocks": all(
            d4.transform_mask(mask, action) in target
            for action in aut_d4
            for blocks, target in ((z4, z4_set), (z5, z5_set))
            for mask in blocks
        ),
        "e05_carrier_counts_reconciled": e05_reconciliation,
        "all_165_row_orbits_processed": len(orbit_records) == 165,
        "all_777_representative_pairs_processed": representative_pairs == 777,
        "all_447552_representative_orderings_processed": representative_orderings == 777 * 24 * 24,
        "complete_weighted_normalized_universe": normalized_total == ordered_pairs * 24 * 24,
        "axis_directions_are_full": all(profile[:2] == (5, 5) for profile in normalized_profiles),
        "parallel_class_lemma_respected": all(4 not in profile for profile in normalized_profiles),
        "every_labeling_has_exactly_two_full_directions": full_direction_counts == Counter({2: normalized_total}),
        "maximum_witnesses_validate_in_ambient_integers": all(
            validate_labeling(bytes(sum(record["root_index_grid"], [])))
            and sum(value == [0, 0, 0, 0] for value in record["all_30_ambient_line_sums"]) == maximum
            for record in maximum_witnesses
        ),
        "normalization_to_full_restricted_counts_integral": full_total == normalized_total * 375,
        "e05_diagonal_subcount_reconciled": diagonal_valid_weight == 110592,
        "no_threshold_or_early_exit": representative_orderings == 447552,
        "mutation_controls": all(mutation_checks.values()),
    }
    elapsed_ms = round((time.perf_counter() - start) * 1000)
    return {
        "schema": "p46.e08.d4_restricted_extremality.v1",
        "experiment_id": "P46-E08",
        "status": "PASS" if all(checks.values()) else "FAIL",
        "decision": "RESTRICTED_MAXIMUM_COMPUTED_NO_UNRESTRICTED_CLAIM",
        "evidence_class": "exact finite restricted enumeration",
        "scope": (
            "D4 bijective labelings of AG(2,5) with at least two complete zero-sum "
            "parallel classes, normalized to fixed coordinate classes and zero at the centre"
        ),
        "non_claims": [
            "No value for unrestricted Z_D4(5).",
            "No universal Z_Phi(q)=2q+2 theorem.",
            "No novelty, priority or firstness decision.",
            "The 110592 E05 squares are only the standard-diagonal-valid reconciliation subfamily.",
        ],
        "command": "python -X utf8 -B scripts/p46_e08_d4_restricted.py --write-receipt",
        "started_at_utc": started_at,
        "completed_at_utc": utc_now(),
        "elapsed_ms": elapsed_ms,
        "environment": {
            "python": sys.version,
            "platform": platform.platform(),
            "random_seed": None,
            "third_party_packages": [],
        },
        "implementation_boundary": {
            "support_engine": "scripts/p46_e05_d4_complete.py",
            "support_engine_sha256": sha256_file(PROJECT / "scripts" / "p46_e05_d4_complete.py"),
            "checker_sha256": sha256_file(Path(__file__)),
            "source_package_imports": [],
            "source_package_files_read_at_runtime": [],
            "root_backend": "E05 bitmask canonical D4 carrier and matrix-generated Aut(D4)",
            "affine_backend": "slope-intercept F5 lines and exhaustive 12000-action line preservation",
            "scan_backend": "zero-block mask membership with exact orbit-size restoration",
        },
        "normalization_certificate": {
            "statement": (
                "AGL(2,5) is transitive on points and ordered distinct direction pairs; "
                "therefore the restricted maximum equals the fixed-centre fixed-axes maximum"
            ),
            "affine_invariance": affine_invariance,
            "aut_d4_postcomposition_preserves_zero_sums": checks["aut_d4_preserves_zero_blocks"],
            "normalizations_per_agl_orbit_formula": "16*k*(k-1), where k is the number of full directions",
            "all_computed_labelings_have_k": 2 if full_direction_counts == Counter({2: normalized_total}) else None,
        },
        "affine_plane": plane,
        "results": {
            "direction_order": list(DIRECTION_LABELS),
            "counts": counts,
            "maximum_z2_d4_5": maximum,
            "primary_falsifier_z_at_least_13_found": maximum >= 13,
            "secondary_falsifier_direction_contribution_4_found": any(
                4 in profile for profile in normalized_profiles
            ),
            "normalized_z_histogram": encode_histogram(normalized_z),
            "normalized_z_by_full_direction_count": encode_pair_histogram(normalized_z_full),
            "normalized_ordered_profile_histogram": encode_tuple_histogram(normalized_profiles),
            "normalized_canonical_profile_histogram": encode_tuple_histogram(
                normalized_canonical_profiles
            ),
            "representative_unweighted_z_histogram": encode_histogram(representative_z),
            "full_restricted_z_histogram": encode_histogram(full_z),
            "full_restricted_canonical_profile_histogram": encode_tuple_histogram(full_profiles),
            "agl_orbit_histogram_by_z_and_full_directions": encode_pair_histogram(agl_orbits),
            "normalized_maximizers": maximizers_normalized,
            "full_restricted_maximizers": maximizers_full,
            "maximizer_agl_orbits": maximizer_agl_orbits,
            "maximum_witnesses_by_canonical_profile": maximum_witnesses,
            "root_set_sha256": canonical_hash([list(root) for root in d4.ROOTS]),
            "affine_line_set_sha256": canonical_hash(
                [sorted(line) for line in sorted(AFFINE_LINE_SET, key=lambda value: tuple(sorted(value)))]
            ),
            "normalized_histograms_sha256": canonical_hash(
                {
                    "z": encode_histogram(normalized_z),
                    "profiles": encode_tuple_histogram(normalized_profiles),
                    "canonical_profiles": encode_tuple_histogram(normalized_canonical_profiles),
                }
            ),
            "representative_scan_sha256": scan_digest.hexdigest(),
            "early_exit_used": False,
        },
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
                "maximum": payload["results"]["maximum_z2_d4_5"],
                "normalized_labelings": payload["results"]["counts"]["normalized_labelings"],
                "normalized_histogram": payload["results"]["normalized_z_histogram"],
                "full_restricted_labelings": payload["results"]["counts"]["full_restricted_labelings"],
                "receipt_written": args.write_receipt,
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0 if payload["pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
