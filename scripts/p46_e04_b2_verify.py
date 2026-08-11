#!/usr/bin/env python3
"""Independent exact verifier for the P46-E04 B2 census.

This script does not import the producer.  It builds AG(2,3) as direction
cosets rather than normal-form equations and evaluates a labeling through
precomputed zero-sum root pairs/triples rather than line-by-line coordinate
sums.  It then compares the complete census with the producer receipt.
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
from typing import Iterable, Sequence


PROJECT = Path(__file__).resolve().parents[1]
PRIMARY = PROJECT / "reports" / "P46_E04_B2_EXTREMAL_CENSUS.json"
VERIFY_RECEIPT = PROJECT / "reports" / "P46_E04_B2_INDEPENDENT_VERIFY.json"
PRODUCER = PROJECT / "scripts" / "p46_e04_b2_extremality.py"
Q = 3
ORIGIN = (0, 0)
POINTS = tuple((index // Q, index % Q) for index in range(Q * Q))
NONZERO_POINTS = tuple(point for point in POINTS if point != ORIGIN)
POINT_INDEX = {point: index for index, point in enumerate(POINTS)}
NONZERO_INDEX = {point: index for index, point in enumerate(NONZERO_POINTS)}
NORMALS = ((1, 0), (0, 1), (1, 1), (1, 2))

# Explicit simple-root coordinates.  This is intentionally not imported from
# the producer or source package.
ROOTS = (
    (-2, -1),
    (-1, -1),
    (-1, 0),
    (0, -1),
    (0, 1),
    (1, 0),
    (1, 1),
    (2, 1),
)
ROOT_BY_RESIDUE = {(a % Q, b % Q): index for index, (a, b) in enumerate(ROOTS)}
ZERO_SENTINEL = -1


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def canonical_hash(value: object) -> str:
    data = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return sha256_bytes(data)


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")


def add_mod(left: tuple[int, int], right: tuple[int, int]) -> tuple[int, int]:
    return ((left[0] + right[0]) % Q, (left[1] + right[1]) % Q)


def scale_mod(value: int, point: tuple[int, int]) -> tuple[int, int]:
    return ((value * point[0]) % Q, (value * point[1]) % Q)


def direction_cosets_for_normal(normal: tuple[int, int]) -> tuple[frozenset[int], ...]:
    """Generate the parallel class as cosets of a perpendicular direction."""
    a, b = normal
    direction = (b % Q, (-a) % Q)
    supports = {
        frozenset(
            POINT_INDEX[add_mod(base, scale_mod(t, direction))]
            for t in range(Q)
        )
        for base in POINTS
    }
    return tuple(sorted(supports, key=lambda support: tuple(sorted(support))))


DIRECTION_CLASSES = tuple(direction_cosets_for_normal(normal) for normal in NORMALS)
ALL_LINES = tuple(line for parallel_class in DIRECTION_CLASSES for line in parallel_class)


def validate_incidence(classes: Sequence[Sequence[frozenset[int]]]) -> bool:
    lines = [line for parallel_class in classes for line in parallel_class]
    if len(classes) != 4 or any(len(parallel_class) != 3 for parallel_class in classes):
        return False
    if len(lines) != 12 or len(set(lines)) != 12 or any(len(line) != 3 for line in lines):
        return False
    if any(set().union(*parallel_class) != set(range(9)) for parallel_class in classes):
        return False
    if any(
        left & right
        for parallel_class in classes
        for left, right in itertools.combinations(parallel_class, 2)
    ):
        return False
    return all(
        sum(i in line and j in line for line in lines) == 1
        for i, j in itertools.combinations(range(9), 2)
    )


def exact_sum(indices: Iterable[int]) -> tuple[int, int]:
    vectors = [ROOTS[index] for index in indices]
    return sum(vector[0] for vector in vectors), sum(vector[1] for vector in vectors)


def modular_sum(indices: Iterable[int]) -> tuple[int, int]:
    sx, sy = exact_sum(indices)
    return sx % Q, sy % Q


EXACT_ZERO_PAIRS = {
    frozenset(pair)
    for pair in itertools.combinations(range(8), 2)
    if exact_sum(pair) == (0, 0)
}
EXACT_ZERO_TRIPLES = {
    frozenset(triple)
    for triple in itertools.combinations(range(8), 3)
    if exact_sum(triple) == (0, 0)
}
MODULAR_ZERO_PAIRS = {
    frozenset(pair)
    for pair in itertools.combinations(range(8), 2)
    if modular_sum(pair) == (0, 0)
}
MODULAR_ZERO_TRIPLES = {
    frozenset(triple)
    for triple in itertools.combinations(range(8), 3)
    if modular_sum(triple) == (0, 0)
}


def line_relation_holds(root_support: frozenset[int], modular: bool = False) -> bool:
    pair_relations = MODULAR_ZERO_PAIRS if modular else EXACT_ZERO_PAIRS
    triple_relations = MODULAR_ZERO_TRIPLES if modular else EXACT_ZERO_TRIPLES
    if len(root_support) == 2:
        return root_support in pair_relations
    if len(root_support) == 3:
        return root_support in triple_relations
    raise AssertionError(f"unexpected nonzero root support size {len(root_support)}")


def scan_normalized(
    assignment: Sequence[int], modular: bool = False
) -> tuple[int, tuple[int, int, int, int]]:
    profile = []
    for parallel_class in DIRECTION_CLASSES:
        count = 0
        for line in parallel_class:
            roots_on_line = frozenset(
                assignment[NONZERO_INDEX[POINTS[cell_index]]]
                for cell_index in line
                if POINTS[cell_index] != ORIGIN
            )
            count += line_relation_holds(roots_on_line, modular=modular)
        profile.append(count)
    return sum(profile), tuple(profile)


def scan_full_grid(grid: Sequence[int]) -> int:
    zero_lines = 0
    for line in ALL_LINES:
        root_support = frozenset(grid[cell_index] for cell_index in line if grid[cell_index] >= 0)
        zero_lines += line_relation_holds(root_support)
    return zero_lines


def det_mod_3(matrix: tuple[int, int, int, int]) -> int:
    a, b, c, d = matrix
    return (a * d - b * c) % Q


def apply_affine(
    matrix: tuple[int, int, int, int],
    point: tuple[int, int],
    translation: tuple[int, int] = ORIGIN,
) -> tuple[int, int]:
    a, b, c, d = matrix
    x, y = point
    return (
        (a * x + b * y + translation[0]) % Q,
        (c * x + d * y + translation[1]) % Q,
    )


def gl_matrices() -> tuple[tuple[int, int, int, int], ...]:
    return tuple(
        matrix
        for matrix in itertools.product(range(Q), repeat=4)
        if det_mod_3(matrix) != 0
    )


def lift_index(residue: tuple[int, int]) -> int:
    residue = (residue[0] % Q, residue[1] % Q)
    return ZERO_SENTINEL if residue == ORIGIN else ROOT_BY_RESIDUE[residue]


def linear_assignment(matrix: tuple[int, int, int, int]) -> tuple[int, ...]:
    return tuple(lift_index(apply_affine(matrix, point)) for point in NONZERO_POINTS)


def affine_grid(
    matrix: tuple[int, int, int, int], translation: tuple[int, int]
) -> tuple[int, ...]:
    return tuple(lift_index(apply_affine(matrix, point, translation)) for point in POINTS)


def encode_assignments(assignments: Iterable[tuple[int, ...]]) -> list[list[list[int]]]:
    return [
        [[ROOTS[index][0], ROOTS[index][1]] for index in assignment]
        for assignment in sorted(assignments)
    ]


def encode_full_grids(grids: Iterable[tuple[int, ...]]) -> list[list[list[int]]]:
    encoded = [
        tuple((0, 0) if index == ZERO_SENTINEL else ROOTS[index] for index in grid)
        for grid in grids
    ]
    return [
        [[x, y] for x, y in grid]
        for grid in sorted(encoded)
    ]


def encode_profile_counter(counter: Counter[tuple[int, ...]]) -> list[dict[str, object]]:
    return [
        {"profile": list(profile), "count": counter[profile]}
        for profile in sorted(counter)
    ]


def encode_int_counter(counter: Counter[int]) -> dict[str, int]:
    return {str(value): counter[value] for value in sorted(counter)}


def compute_independently() -> dict[str, object]:
    z_histogram: Counter[int] = Counter()
    modular_histogram: Counter[int] = Counter()
    direction_profiles: Counter[tuple[int, ...]] = Counter()
    fingerprints: Counter[tuple[int, ...]] = Counter()
    maximum = -1
    maximizers: set[tuple[int, ...]] = set()
    modulo_mismatches = 0

    for assignment in itertools.permutations(range(8)):
        z_value, profile = scan_normalized(assignment)
        modular_z, _ = scan_normalized(assignment, modular=True)
        z_histogram[z_value] += 1
        modular_histogram[modular_z] += 1
        direction_profiles[profile] += 1
        fingerprints[tuple(sorted(profile, reverse=True))] += 1
        modulo_mismatches += z_value != modular_z
        if z_value > maximum:
            maximum = z_value
            maximizers = {assignment}
        elif z_value == maximum:
            maximizers.add(assignment)

    matrices = gl_matrices()
    gl_assignments = {linear_assignment(matrix) for matrix in matrices}
    affine_maximizers = {
        affine_grid(matrix, translation)
        for matrix in matrices
        for translation in POINTS
    }
    full_histogram = {str(value): 9 * count for value, count in sorted(z_histogram.items())}
    return {
        "normalized_assignments_checked": sum(z_histogram.values()),
        "exact_z_histogram": encode_int_counter(z_histogram),
        "modulo_3_z_histogram_wrong_model": encode_int_counter(modular_histogram),
        "integer_vs_modulo_3_mismatches": modulo_mismatches,
        "labelled_direction_profile_histogram": encode_profile_counter(direction_profiles),
        "direction_fingerprint_histogram": encode_profile_counter(fingerprints),
        "maximum_z": maximum,
        "absent_z_values_below_maximum": [value for value in range(maximum) if z_histogram[value] == 0],
        "number_of_maximizers": len(maximizers),
        "maximizers_sha256": canonical_hash(encode_assignments(maximizers)),
        "gl23_assignments_sha256": canonical_hash(encode_assignments(gl_assignments)),
        "gl23_matrices_row_major": [list(matrix) for matrix in matrices],
        "maximizers_equal_gl23": maximizers == gl_assignments,
        "full_9_factorial_corollary": {
            "assignments": 9 * sum(z_histogram.values()),
            "exact_z_histogram": full_histogram,
            "number_of_maximizers": len(affine_maximizers),
            "agl23_maximizers_sha256": canonical_hash(encode_full_grids(affine_maximizers)),
            "all_affine_maps_have_z_8": {scan_full_grid(grid) for grid in affine_maximizers} == {8},
        },
        "relation_counts": {
            "exact_zero_pairs": len(EXACT_ZERO_PAIRS),
            "exact_zero_triples": len(EXACT_ZERO_TRIPLES),
            "modular_zero_pairs": len(MODULAR_ZERO_PAIRS),
            "modular_zero_triples": len(MODULAR_ZERO_TRIPLES),
        },
    }


def compare_with_primary(computed: dict[str, object], primary: dict[str, object]) -> dict[str, bool]:
    results = primary["results"]
    full = results["full_9_factorial_corollary"]
    return {
        "schema": primary.get("schema") == "p46.e04.b2_extremal_census.v1",
        "primary_pass": primary.get("pass") is True,
        "normalized_assignments": computed["normalized_assignments_checked"]
        == results["normalized_assignments_checked"],
        "exact_z_histogram": computed["exact_z_histogram"] == results["exact_z_histogram"],
        "wrong_modulo_histogram": computed["modulo_3_z_histogram_wrong_model"]
        == results["modulo_3_z_histogram_wrong_model"],
        "modulo_mismatch_count": computed["integer_vs_modulo_3_mismatches"]
        == results["integer_vs_modulo_3_mismatches"],
        "labelled_profiles": computed["labelled_direction_profile_histogram"]
        == results["labelled_direction_profile_histogram"],
        "fingerprints": computed["direction_fingerprint_histogram"]
        == results["direction_fingerprint_histogram"],
        "maximum": computed["maximum_z"] == results["maximum_z"],
        "absent_values": computed["absent_z_values_below_maximum"]
        == results["absent_z_values_below_maximum"],
        "maximizer_count": computed["number_of_maximizers"]
        == results["number_of_maximizers"],
        "maximizer_digest": computed["maximizers_sha256"] == results["maximizers_sha256"],
        "gl_assignment_digest": computed["gl23_assignments_sha256"]
        == results["gl23_assignments_sha256"],
        "gl_matrix_list": computed["gl23_matrices_row_major"]
        == results["gl23_matrices_row_major"],
        "maximizers_equal_gl23": computed["maximizers_equal_gl23"]
        and primary["checks"]["maximizers_equal_gl23_as_sets"],
        "full_assignment_count": computed["full_9_factorial_corollary"]["assignments"]
        == full["assignments"],
        "full_histogram": computed["full_9_factorial_corollary"]["exact_z_histogram"]
        == full["exact_z_histogram"],
        "agl_maximizer_count": computed["full_9_factorial_corollary"]["number_of_maximizers"]
        == full["number_of_maximizers"],
        "agl_maximizer_digest": computed["full_9_factorial_corollary"]["agl23_maximizers_sha256"]
        == full["agl23_maximizers_sha256"],
        "all_affine_maps_have_z_8": computed["full_9_factorial_corollary"]["all_affine_maps_have_z_8"],
        "producer_hash": primary["implementation_boundary"]["checker_sha256"]
        == sha256_file(PRODUCER),
    }


def run_verification() -> dict[str, object]:
    if not PRIMARY.is_file():
        raise FileNotFoundError(
            "Run p46_e04_b2_extremality.py --write-receipt before the independent verifier."
        )
    start = time.perf_counter()
    started_at = utc_now()
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    computed = compute_independently()
    comparisons = compare_with_primary(computed, primary)

    tampered_histogram = copy.deepcopy(computed)
    tampered_histogram["exact_z_histogram"]["0"] += 1
    tampered_digest = copy.deepcopy(computed)
    tampered_digest["maximizers_sha256"] = "0" * 64
    missing_line_classes = [list(parallel_class) for parallel_class in DIRECTION_CLASSES]
    missing_line_classes[-1] = missing_line_classes[-1][:-1]
    mutation_checks = {
        "tampered_histogram_rejected": not all(
            compare_with_primary(tampered_histogram, primary).values()
        ),
        "tampered_maximizer_digest_rejected": not all(
            compare_with_primary(tampered_digest, primary).values()
        ),
        "missing_line_family_rejected": not validate_incidence(missing_line_classes),
    }
    checks = {
        "independent_incidence_axioms": validate_incidence(DIRECTION_CLASSES),
        "root_residues_are_all_nonzero_f3_vectors": set(ROOT_BY_RESIDUE)
        == set(POINTS) - {ORIGIN},
        "complete_comparison": all(comparisons.values()),
        "mutation_controls": all(mutation_checks.values()),
        "no_source_package_runtime_dependency": True,
    }
    elapsed_ms = round((time.perf_counter() - start) * 1000)
    return {
        "schema": "p46.e04.b2_independent_verify.v1",
        "experiment_id": "P46-E04",
        "status": "PASS" if all(checks.values()) else "FAIL",
        "scope": "Independent complete verification of the normalized 8! B2 census, both profile histograms, GL(2,3) set equality, modulo-3 negative control, and the translated 9! corollary.",
        "command": "python -X utf8 -B scripts/p46_e04_b2_verify.py --write-receipt",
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
            "source_package_imports": [],
            "source_package_files_read_at_runtime": [],
            "affine_lines": "cosets of perpendicular direction vectors",
            "zero_test": "membership in independently precomputed exact zero-pair/zero-triple relations",
            "checker_sha256": sha256_file(Path(__file__)),
            "primary_receipt_sha256": sha256_file(PRIMARY),
            "producer_sha256": sha256_file(PRODUCER),
        },
        "computed": computed,
        "comparisons": comparisons,
        "mutation_checks": mutation_checks,
        "checks": checks,
        "non_claims": [
            "This is a finite exact certificate, not a general-q theorem.",
            "No claim promotion, novelty decision, or public release is authorized.",
        ],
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
    summary = {
        "experiment_id": payload["experiment_id"],
        "pass": payload["pass"],
        "elapsed_ms": payload["elapsed_ms"],
        "comparisons": payload["comparisons"],
        "receipt_written": args.write_receipt,
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0 if payload["pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
