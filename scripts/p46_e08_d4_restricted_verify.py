#!/usr/bin/env python3
"""Independent exact verifier for P46-E08 restricted D4 extremality.

This checker imports neither the E08 producer nor the data-only source package.
It reuses the structurally independent P46-E05 frozenset engine, whose D4
actions arise from simple-basis Gram images, and constructs AG(2,5) as cosets
of projective direction subgroups.  It independently scans every one of the
777 representative orthogonal pairs and all 24 x 24 block orderings, restores
the complete labelled universe by row-orbit weights, and compares the exact
histograms and witnesses with the primary receipt.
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
from typing import Sequence

import p46_e05_d4_verify as d4


PROJECT = Path(__file__).resolve().parents[1]
PRIMARY = PROJECT / "reports" / "P46_E08_D4_RESTRICTED_EXTREMALITY.json"
PRODUCER = PROJECT / "scripts" / "p46_e08_d4_restricted.py"
VERIFY_RECEIPT = PROJECT / "reports" / "P46_E08_D4_RESTRICTED_EXTREMALITY_INDEPENDENT_VERIFY.json"
Q = 5
POINTS = tuple(itertools.product(range(Q), repeat=2))
POINT_INDEX = {point: Q * point[0] + point[1] for point in POINTS}
DIRECTION_VECTORS = ((0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4))
DIRECTION_LABELS = ("rows", "columns", "slope_1", "slope_2", "slope_3", "slope_4")
MAIN_DIAGONAL = tuple(Q * index + index for index in range(Q))
ANTI_DIAGONAL = tuple(Q * index + (Q - 1 - index) for index in range(Q))


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_hash(value: object) -> str:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def direction_cosets(vector: tuple[int, int]) -> tuple[tuple[int, ...], ...]:
    subgroup = {
        ((scalar * vector[0]) % Q, (scalar * vector[1]) % Q)
        for scalar in range(Q)
    }
    unseen = set(POINTS)
    lines = []
    while unseen:
        base = min(unseen)
        line_points = {
            ((base[0] + shift[0]) % Q, (base[1] + shift[1]) % Q)
            for shift in subgroup
        }
        unseen -= line_points
        lines.append(tuple(sorted(POINT_INDEX[point] for point in line_points)))
    return tuple(sorted(lines))


AFFINE_DIRECTIONS = tuple(direction_cosets(vector) for vector in DIRECTION_VECTORS)
AFFINE_LINES = tuple(line for direction in AFFINE_DIRECTIONS for line in direction)
AFFINE_LINE_SET = {frozenset(line) for line in AFFINE_LINES}


def validate_affine_plane() -> dict[str, object]:
    pairs: Counter[tuple[int, int]] = Counter()
    incidences = Counter(position for line in AFFINE_LINES for position in line)
    for line in AFFINE_LINES:
        for pair in itertools.combinations(sorted(line), 2):
            pairs[pair] += 1
    return {
        "direction_partition_sizes": [len(direction) for direction in AFFINE_DIRECTIONS],
        "line_count": len(AFFINE_LINES),
        "distinct_line_count": len(AFFINE_LINE_SET),
        "point_incidence_values": sorted(set(incidences.values())),
        "pair_incidence_values": sorted(set(pairs.values())),
        "pass": (
            [len(direction) for direction in AFFINE_DIRECTIONS] == [5] * 6
            and len(AFFINE_LINES) == len(AFFINE_LINE_SET) == 30
            and set(incidences.values()) == {6}
            and len(pairs) == 300
            and set(pairs.values()) == {1}
        ),
    }


def determinant(matrix: tuple[int, int, int, int]) -> int:
    return (matrix[0] * matrix[3] - matrix[1] * matrix[2]) % Q


def normalize_projective(vector: tuple[int, int]) -> tuple[int, int]:
    nonzero = next(value for value in vector if value)
    inverse = pow(nonzero, Q - 2, Q)
    return tuple((value * inverse) % Q for value in vector)  # type: ignore[return-value]


def matrix_direction(
    matrix: tuple[int, int, int, int], vector: tuple[int, int]
) -> tuple[int, int]:
    a, b, c, d = matrix
    return normalize_projective(
        ((a * vector[0] + b * vector[1]) % Q, (c * vector[0] + d * vector[1]) % Q)
    )


def independent_normalization_check() -> dict[str, object]:
    matrices = tuple(
        matrix
        for matrix in itertools.product(range(Q), repeat=4)
        if determinant(matrix)
    )
    direction_set = {normalize_projective(vector) for vector in DIRECTION_VECTORS}
    pair_orbit = {
        (matrix_direction(matrix, DIRECTION_VECTORS[0]), matrix_direction(matrix, DIRECTION_VECTORS[1]))
        for matrix in matrices
    }
    generator_matrices = ((1, 1, 0, 1), (0, 1, 1, 0), (2, 0, 0, 1))
    translations = ((0, 0), (1, 0), (0, 1))
    preservation_failures = 0
    for matrix in generator_matrices:
        for translation in translations:
            for line in AFFINE_LINES:
                image = set()
                for position in line:
                    row, column = POINTS[position]
                    a, b, c, d = matrix
                    target = (
                        (a * row + b * column + translation[0]) % Q,
                        (c * row + d * column + translation[1]) % Q,
                    )
                    image.add(POINT_INDEX[target])
                if frozenset(image) not in AFFINE_LINE_SET:
                    preservation_failures += 1
    return {
        "gl_order": len(matrices),
        "projective_direction_count": len(direction_set),
        "ordered_pair_orbit_size": len(pair_orbit),
        "point_ordered_pair_target_count": 25 * len(pair_orbit),
        "target_stabilizer_order": 12000 // (25 * len(pair_orbit)),
        "generator_translation_line_failures": preservation_failures,
        "pass": (
            len(matrices) == 480
            and len(direction_set) == 6
            and len(pair_orbit) == 30
            and 25 * len(pair_orbit) == 750
            and 12000 // (25 * len(pair_orbit)) == 16
            and preservation_failures == 0
        ),
    }


def support(square: bytes, line: Sequence[int]) -> d4.Block:
    return frozenset(square[position] for position in line if square[position] != d4.CENTER)


def zero_line(square: bytes, line: Sequence[int], z4: set[d4.Block], z5: set[d4.Block]) -> bool:
    block = support(square, line)
    return block in (z4 if len(block) == 4 else z5)


def profile(square: bytes, z4: set[d4.Block], z5: set[d4.Block]) -> tuple[int, ...]:
    return tuple(
        sum(zero_line(square, line, z4, z5) for line in direction)
        for direction in AFFINE_DIRECTIONS
    )


def ambient_sum(square: bytes, line: Sequence[int]) -> d4.Vector:
    return d4.add_roots(
        tuple(square[position] for position in line if square[position] != d4.CENTER),
        d4.ROOTS,
    )


def valid_labeling(square: bytes) -> bool:
    return len(square) == 25 and square[12] == d4.CENTER and set(square) == set(range(25))


def encode_histogram(counter: Counter[int]) -> dict[str, int]:
    return {str(key): counter[key] for key in sorted(counter)}


def encode_tuple_histogram(counter: Counter[tuple[int, ...]]) -> list[dict[str, object]]:
    return [
        {"profile": list(key), "count": counter[key]}
        for key in sorted(counter)
    ]


def encode_pair_histogram(counter: Counter[tuple[int, int]]) -> list[dict[str, int]]:
    return [
        {"z": z_value, "full_directions": full, "count": counter[(z_value, full)]}
        for z_value, full in sorted(counter)
    ]


def derive_full_counts(
    normalized_z_full: Counter[tuple[int, int]],
    normalized_canonical: Counter[tuple[int, ...]],
) -> tuple[Counter[int], Counter[tuple[int, ...]], Counter[tuple[int, int]]]:
    full_z: Counter[int] = Counter()
    full_profiles: Counter[tuple[int, ...]] = Counter()
    agl_orbits: Counter[tuple[int, int]] = Counter()
    for (z_value, full), count in normalized_z_full.items():
        divisor = 16 * full * (full - 1)
        if count % divisor:
            raise AssertionError("nonintegral independent AGL orbit stratum")
        orbits = count // divisor
        agl_orbits[(z_value, full)] = orbits
        full_z[z_value] += orbits * 12000
    for key, count in normalized_canonical.items():
        full = sum(value == Q for value in key)
        divisor = 16 * full * (full - 1)
        if count % divisor:
            raise AssertionError("nonintegral independent canonical profile stratum")
        full_profiles[key] = count // divisor * 12000
    return full_z, full_profiles, agl_orbits


def validate_primary_witnesses(
    primary: dict[str, object], z4: set[d4.Block], z5: set[d4.Block], maximum: int
) -> tuple[bool, list[str]]:
    failures = []
    records = primary["results"]["maximum_witnesses_by_canonical_profile"]
    for index, record in enumerate(records):
        flat = bytes(value for row in record["root_index_grid"] for value in row)
        computed_profile = profile(flat, z4, z5)
        direct_by_support = {
            tuple(sorted(line)): ambient_sum(flat, line) for line in AFFINE_LINES
        }
        primary_supports = [
            tuple(sorted(line)) for line in record["affine_line_supports_in_direction_order"]
        ]
        primary_sums = [tuple(value) for value in record["all_30_ambient_line_sums"]]
        if not valid_labeling(flat):
            failures.append(f"witness_{index}_not_bijective")
        if computed_profile != tuple(record["direction_profile"]):
            failures.append(f"witness_{index}_profile")
        if sum(computed_profile) != maximum:
            failures.append(f"witness_{index}_maximum")
        if sum(value == d4.ZERO for value in direct_by_support.values()) != maximum:
            failures.append(f"witness_{index}_ambient_sums")
        if set(primary_supports) != set(direct_by_support):
            failures.append(f"witness_{index}_line_supports")
        if any(direct_by_support.get(line) != value for line, value in zip(primary_supports, primary_sums)):
            failures.append(f"witness_{index}_transcript")
        if [i for i, value in enumerate(primary_sums) if value == d4.ZERO] != record[
            "zero_line_indices_in_direction_order"
        ]:
            failures.append(f"witness_{index}_zero_line_indices")
    return not failures and bool(records), failures


def compare_primary(
    primary: dict[str, object],
    counts: dict[str, int],
    normalized_z: Counter[int],
    normalized_z_full: Counter[tuple[int, int]],
    ordered_profiles: Counter[tuple[int, ...]],
    canonical_profiles: Counter[tuple[int, ...]],
    representative_z: Counter[int],
    full_z: Counter[int],
    full_profiles: Counter[tuple[int, ...]],
    agl_orbits: Counter[tuple[int, int]],
    maximum: int,
    witness_pass: bool,
    root_digest: str,
    line_digest: str,
    histogram_digest: str,
) -> dict[str, bool]:
    results = primary["results"]
    return {
        "primary_passes": primary["pass"] is True and primary["status"] == "PASS",
        "primary_source_runtime_isolated": (
            primary["implementation_boundary"]["source_package_imports"] == []
            and primary["implementation_boundary"]["source_package_files_read_at_runtime"] == []
        ),
        "direction_order_equal": results["direction_order"] == list(DIRECTION_LABELS),
        "counts_equal": results["counts"] == counts,
        "maximum_equal": results["maximum_z2_d4_5"] == maximum,
        "falsifier_flags_equal": (
            results["primary_falsifier_z_at_least_13_found"] == (maximum >= 13)
            and results["secondary_falsifier_direction_contribution_4_found"]
            == any(4 in key for key in ordered_profiles)
        ),
        "normalized_z_histogram_equal": results["normalized_z_histogram"] == encode_histogram(normalized_z),
        "normalized_z_full_histogram_equal": results["normalized_z_by_full_direction_count"]
        == encode_pair_histogram(normalized_z_full),
        "ordered_profile_histogram_equal": results["normalized_ordered_profile_histogram"]
        == encode_tuple_histogram(ordered_profiles),
        "canonical_profile_histogram_equal": results["normalized_canonical_profile_histogram"]
        == encode_tuple_histogram(canonical_profiles),
        "representative_histogram_equal": results["representative_unweighted_z_histogram"]
        == encode_histogram(representative_z),
        "full_restricted_z_histogram_equal": results["full_restricted_z_histogram"]
        == encode_histogram(full_z),
        "full_restricted_profile_histogram_equal": results[
            "full_restricted_canonical_profile_histogram"
        ]
        == encode_tuple_histogram(full_profiles),
        "agl_orbit_histogram_equal": results["agl_orbit_histogram_by_z_and_full_directions"]
        == encode_pair_histogram(agl_orbits),
        "normalized_maximizer_count_equal": results["normalized_maximizers"] == normalized_z[maximum],
        "full_maximizer_count_equal": results["full_restricted_maximizers"] == full_z[maximum],
        "maximizer_agl_orbits_equal": results["maximizer_agl_orbits"]
        == sum(count for (z_value, _), count in agl_orbits.items() if z_value == maximum),
        "primary_witnesses_validate": witness_pass,
        "root_digest_equal": results["root_set_sha256"] == root_digest,
        "line_digest_equal": results["affine_line_set_sha256"] == line_digest,
        "histogram_digest_equal": results["normalized_histograms_sha256"] == histogram_digest,
        "no_early_exit": results["early_exit_used"] is False,
    }


def run_verification() -> dict[str, object]:
    if not PRIMARY.exists():
        raise FileNotFoundError(f"primary receipt missing: {PRIMARY}")
    started_at = utc_now()
    start = time.perf_counter()
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))

    plane = validate_affine_plane()
    normalization = independent_normalization_check()
    blocks4 = d4.blocks_of_size(4)
    blocks5 = d4.blocks_of_size(5)
    z4, z5 = set(blocks4), set(blocks5)
    actions = d4.aut_d4_from_simple_basis_images()
    resolutions = d4.enumerate_resolutions(blocks4, blocks5)
    orbits = d4.resolution_orbits(resolutions, actions)

    normalized_z: Counter[int] = Counter()
    ordered_profiles: Counter[tuple[int, ...]] = Counter()
    canonical_profiles: Counter[tuple[int, ...]] = Counter()
    normalized_z_full: Counter[tuple[int, int]] = Counter()
    representative_z: Counter[int] = Counter()
    full_direction_counts: Counter[int] = Counter()
    representative_pairs = 0
    ordered_pairs = 0
    orderings = 0
    diagonal_valid = 0
    independent_scan_digest = hashlib.sha256()

    for orbit_index, (row_resolution, orbit_size) in enumerate(orbits):
        columns = d4.orthogonal_columns(row_resolution, blocks4, blocks5)
        representative_pairs += len(columns)
        ordered_pairs += orbit_size * len(columns)
        for column_index, column_resolution in enumerate(columns):
            for row_order in itertools.permutations(row_resolution[1]):
                row_blocks = d4.positioned_blocks(row_resolution, row_order)
                for column_order in itertools.permutations(column_resolution[1]):
                    column_blocks = d4.positioned_blocks(column_resolution, column_order)
                    square = d4.intersection_grid(row_blocks, column_blocks)
                    orderings += 1
                    value = profile(square, z4, z5)
                    z_value = sum(value)
                    full = sum(item == Q for item in value)
                    canonical = tuple(sorted(value, reverse=True))
                    normalized_z[z_value] += orbit_size
                    ordered_profiles[value] += orbit_size
                    canonical_profiles[canonical] += orbit_size
                    normalized_z_full[(z_value, full)] += orbit_size
                    representative_z[z_value] += 1
                    full_direction_counts[full] += orbit_size
                    if zero_line(square, MAIN_DIAGONAL, z4, z5) and zero_line(
                        square, ANTI_DIAGONAL, z4, z5
                    ):
                        diagonal_valid += orbit_size
                    independent_scan_digest.update(orbit_index.to_bytes(2, "big"))
                    independent_scan_digest.update(column_index.to_bytes(2, "big"))
                    independent_scan_digest.update(orbit_size.to_bytes(2, "big"))
                    independent_scan_digest.update(bytes(value))
                    independent_scan_digest.update(square)

    full_z, full_profiles, agl_orbits = derive_full_counts(normalized_z_full, canonical_profiles)
    maximum = max(normalized_z)
    normalized_total = sum(normalized_z.values())
    full_total = sum(full_z.values())
    counts = {
        "roots": len(d4.ROOTS),
        "zero_sum_4_blocks": len(blocks4),
        "zero_sum_5_blocks": len(blocks5),
        "aut_d4_order": len(actions),
        "row_resolutions": len(resolutions),
        "row_resolution_orbits": len(orbits),
        "representative_orthogonal_pairs": representative_pairs,
        "ordered_orthogonal_pairs": ordered_pairs,
        "representative_block_orderings": orderings,
        "normalized_labelings": normalized_total,
        "e05_diagonal_valid_subcount": diagonal_valid,
        "full_restricted_labelings": full_total,
        "agl_orbits_in_full_restricted_universe": sum(agl_orbits.values()),
    }
    root_digest = canonical_hash([list(root) for root in d4.ROOTS])
    line_digest = canonical_hash(
        [sorted(line) for line in sorted(AFFINE_LINE_SET, key=lambda item: tuple(sorted(item)))]
    )
    histogram_digest = canonical_hash(
        {
            "z": encode_histogram(normalized_z),
            "profiles": encode_tuple_histogram(ordered_profiles),
            "canonical_profiles": encode_tuple_histogram(canonical_profiles),
        }
    )
    witness_pass, witness_failures = validate_primary_witnesses(primary, z4, z5, maximum)
    comparisons = compare_primary(
        primary,
        counts,
        normalized_z,
        normalized_z_full,
        ordered_profiles,
        canonical_profiles,
        representative_z,
        full_z,
        full_profiles,
        agl_orbits,
        maximum,
        witness_pass,
        root_digest,
        line_digest,
        histogram_digest,
    )

    def altered(path: tuple[str, ...], value: object) -> dict[str, object]:
        payload = copy.deepcopy(primary)
        target: dict[str, object] = payload
        for key in path[:-1]:
            target = target[key]  # type: ignore[assignment]
        target[path[-1]] = value
        return payload

    bad_maximum = altered(("results", "maximum_z2_d4_5"), maximum + 1)
    bad_total = altered(("results", "counts", "normalized_labelings"), normalized_total - 1)
    bad_histogram = altered(("results", "normalized_z_histogram"), {"12": normalized_total})
    bad_profiles = altered(("results", "normalized_ordered_profile_histogram"), [])
    bad_diagonal = altered(("results", "counts", "e05_diagonal_valid_subcount"), 110591)
    bad_early_exit = altered(("results", "early_exit_used"), True)
    bad_source_runtime = altered(
        ("implementation_boundary", "source_package_files_read_at_runtime"), ["forbidden"]
    )
    comparison_args = (
        counts,
        normalized_z,
        normalized_z_full,
        ordered_profiles,
        canonical_profiles,
        representative_z,
        full_z,
        full_profiles,
        agl_orbits,
        maximum,
        witness_pass,
        root_digest,
        line_digest,
        histogram_digest,
    )
    bad_witness = bytearray(value for row in primary["results"]["maximum_witnesses_by_canonical_profile"][0]["root_index_grid"] for value in row)
    bad_witness[0] = bad_witness[1]
    mutation_checks = {
        "tampered_maximum_rejected": not all(compare_primary(bad_maximum, *comparison_args).values()),
        "tampered_normalized_total_rejected": not all(compare_primary(bad_total, *comparison_args).values()),
        "tampered_z_histogram_rejected": not all(compare_primary(bad_histogram, *comparison_args).values()),
        "missing_profile_histogram_rejected": not all(compare_primary(bad_profiles, *comparison_args).values()),
        "tampered_diagonal_subcount_rejected": not all(compare_primary(bad_diagonal, *comparison_args).values()),
        "early_exit_flag_rejected": not all(compare_primary(bad_early_exit, *comparison_args).values()),
        "source_runtime_violation_rejected": not all(
            compare_primary(bad_source_runtime, *comparison_args).values()
        ),
        "duplicate_root_witness_rejected": not valid_labeling(bytes(bad_witness)),
        "parallel_class_four_absent": all(4 not in value for value in ordered_profiles),
    }
    checks = {
        "independent_affine_plane_axioms": bool(plane["pass"]),
        "independent_agl_normalization": bool(normalization["pass"]),
        "independent_d4_counts": (
            len(d4.ROOTS), len(blocks4), len(blocks5), len(actions), len(resolutions), len(orbits)
        )
        == (24, 138, 384, 1152, 171216, 165),
        "all_actions_are_root_isometries": all(d4.validate_action(action) for action in actions),
        "all_777_representative_pairs_processed": representative_pairs == 777,
        "all_447552_orderings_processed": orderings == 777 * 24 * 24,
        "complete_weighted_universe": normalized_total == ordered_pairs * 24 * 24,
        "coordinate_directions_full": all(value[:2] == (5, 5) for value in ordered_profiles),
        "parallel_class_lemma_respected": all(4 not in value for value in ordered_profiles),
        "exactly_two_full_directions": full_direction_counts == Counter({2: normalized_total}),
        "e05_diagonal_subcount_reconciled": diagonal_valid == 110592,
        "full_restricted_conversion_integral": full_total == normalized_total * 375,
        "primary_witnesses_validate": witness_pass,
        "all_primary_comparisons": all(comparisons.values()),
        "mutation_controls": all(mutation_checks.values()),
    }
    elapsed_ms = round((time.perf_counter() - start) * 1000)
    return {
        "schema": "p46.e08.d4_restricted_extremality_independent_verify.v1",
        "experiment_id": "P46-E08-VERIFY",
        "status": "PASS" if all(checks.values()) else "FAIL",
        "evidence_class": "independent exact finite verification; no claim-promotion authority",
        "scope": "Independent reconstruction of the complete normalized and full restricted D4 q=5 universes.",
        "non_claims": [
            "No unrestricted Z_D4(5) value.",
            "No general Z_Phi(q) theorem.",
            "No novelty, priority or firstness claim.",
        ],
        "command": "python -X utf8 -B scripts/p46_e08_d4_restricted_verify.py --write-receipt",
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
            "producer_imported": False,
            "support_engine": "scripts/p46_e05_d4_verify.py",
            "support_engine_sha256": sha256_file(PROJECT / "scripts" / "p46_e05_d4_verify.py"),
            "checker_sha256": sha256_file(Path(__file__)),
            "producer_sha256": sha256_file(PRODUCER),
            "primary_receipt_sha256": sha256_file(PRIMARY),
            "source_package_imports": [],
            "source_package_files_read_at_runtime": [],
            "root_backend": "frozenset relations and simple-basis Gram-image Aut(D4)",
            "affine_backend": "projective direction-subgroup cosets in F5^2",
            "scan_backend": "independent zero-relation membership and orbit-mass restoration",
        },
        "results": {
            "direction_order": list(DIRECTION_LABELS),
            "counts": counts,
            "maximum_z2_d4_5": maximum,
            "normalized_z_histogram": encode_histogram(normalized_z),
            "normalized_z_by_full_direction_count": encode_pair_histogram(normalized_z_full),
            "normalized_ordered_profile_histogram": encode_tuple_histogram(ordered_profiles),
            "normalized_canonical_profile_histogram": encode_tuple_histogram(canonical_profiles),
            "representative_unweighted_z_histogram": encode_histogram(representative_z),
            "full_restricted_z_histogram": encode_histogram(full_z),
            "full_restricted_canonical_profile_histogram": encode_tuple_histogram(full_profiles),
            "agl_orbit_histogram_by_z_and_full_directions": encode_pair_histogram(agl_orbits),
            "root_set_sha256": root_digest,
            "affine_line_set_sha256": line_digest,
            "normalized_histograms_sha256": histogram_digest,
            "independent_representative_scan_sha256": independent_scan_digest.hexdigest(),
            "early_exit_used": False,
        },
        "normalization_check": normalization,
        "affine_plane": plane,
        "witness_failures": witness_failures,
        "primary_comparisons": comparisons,
        "mutation_checks": mutation_checks,
        "checks": checks,
        "pass": all(checks.values()),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    payload = run_verification()
    if args.write_receipt:
        VERIFY_RECEIPT.parent.mkdir(parents=True, exist_ok=True)
        VERIFY_RECEIPT.write_text(
            json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
    print(
        json.dumps(
            {
                "experiment_id": payload["experiment_id"],
                "pass": payload["pass"],
                "elapsed_ms": payload["elapsed_ms"],
                "maximum": payload["results"]["maximum_z2_d4_5"],
                "normalized_labelings": payload["results"]["counts"]["normalized_labelings"],
                "primary_comparisons": len(payload["primary_comparisons"]),
                "mutation_checks": len(payload["mutation_checks"]),
                "failed_checks": [key for key, value in payload["checks"].items() if not value],
                "failed_comparisons": [
                    key for key, value in payload["primary_comparisons"].items() if not value
                ],
                "failed_mutations": [
                    key for key, value in payload["mutation_checks"].items() if not value
                ],
                "receipt_written": args.write_receipt,
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0 if payload["pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
