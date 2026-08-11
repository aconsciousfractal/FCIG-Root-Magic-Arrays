#!/usr/bin/env python3
"""Exact P46-E04 census of B2 labelings on AG(2,3).

The source package is data-only and is not imported or read at runtime.  This
producer uses the simple-root realization of B2, projective normal forms for
the affine lines, and ordinary integer vector sums.  The independent checker
``p46_e04_b2_verify.py`` uses a different incidence/subset backend.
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


PROJECT = Path(__file__).resolve().parents[1]
RECEIPT = PROJECT / "reports" / "P46_E04_B2_EXTREMAL_CENSUS.json"
Q = 3
ORIGIN = (0, 0)
POSITIONS = tuple((x, y) for x in range(Q) for y in range(Q))
NONZERO_POSITIONS = tuple(point for point in POSITIONS if point != ORIGIN)
POSITION_INDEX = {point: index for index, point in enumerate(POSITIONS)}
NORMALS = ((1, 0), (0, 1), (1, 1), (1, 2))
ZERO = (0, 0)

# B2 in the simple-root basis.  Its reduction modulo 3 is exactly
# F_3^2 \ {(0,0)} and is injective on this eight-element set.
POSITIVE_ROOTS = {(1, 0), (0, 1), (1, 1), (2, 1)}
ROOTS = tuple(sorted(POSITIVE_ROOTS | {(-a, -b) for a, b in POSITIVE_ROOTS}))

EXPECTED_Z_HISTOGRAM = {
    0: 13440,
    1: 14016,
    2: 8640,
    3: 2880,
    4: 816,
    5: 384,
    6: 96,
    8: 48,
}
EXPECTED_FINGERPRINT_HISTOGRAM = {
    (0, 0, 0, 0): 13440,
    (1, 0, 0, 0): 14016,
    (1, 1, 0, 0): 8640,
    (1, 1, 1, 0): 2688,
    (3, 0, 0, 0): 192,
    (1, 1, 1, 1): 432,
    (3, 1, 0, 0): 384,
    (3, 1, 1, 0): 384,
    (3, 1, 1, 1): 96,
    (3, 3, 1, 1): 48,
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def canonical_hash(value: object) -> str:
    data = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return sha256_bytes(data)


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")


def vector_sum(vectors: Iterable[tuple[int, int]]) -> tuple[int, int]:
    sx = 0
    sy = 0
    for x, y in vectors:
        sx += x
        sy += y
    return sx, sy


def build_lines() -> tuple[tuple[tuple[int, int], int, tuple[int, ...]], ...]:
    """Build all affine lines as n dot x = c with canonical projective normals."""
    lines = []
    for normal in NORMALS:
        a, b = normal
        for intercept in range(Q):
            indices = tuple(
                POSITION_INDEX[point]
                for point in POSITIONS
                if (a * point[0] + b * point[1]) % Q == intercept
            )
            lines.append((normal, intercept, indices))
    return tuple(lines)


LINES = build_lines()


def validate_root_system(roots: Sequence[tuple[int, int]]) -> bool:
    residues = {(a % Q, b % Q) for a, b in roots}
    nonzero_residues = set(POSITIONS) - {ORIGIN}
    root_set = set(roots)
    return (
        len(roots) == 8
        and len(root_set) == 8
        and ZERO not in root_set
        and all((-a, -b) in root_set for a, b in root_set)
        and residues == nonzero_residues
        and len(residues) == len(root_set)
    )


def validate_line_family(
    lines: Sequence[tuple[tuple[int, int], int, tuple[int, ...]]]
) -> bool:
    supports = [frozenset(indices) for _, _, indices in lines]
    if len(lines) != 12 or len(set(supports)) != 12:
        return False
    if any(len(support) != 3 for support in supports):
        return False
    for point_index in range(9):
        if sum(point_index in support for support in supports) != 4:
            return False
    for i, j in itertools.combinations(range(9), 2):
        if sum(i in support and j in support for support in supports) != 1:
            return False
    for normal in NORMALS:
        parallel = [
            frozenset(indices)
            for line_normal, _, indices in lines
            if line_normal == normal
        ]
        if len(parallel) != 3 or set().union(*parallel) != set(range(9)):
            return False
        if any(left & right for left, right in itertools.combinations(parallel, 2)):
            return False
    return True


def grid_from_assignment(assignment: Sequence[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    values = {ORIGIN: ZERO, **dict(zip(NONZERO_POSITIONS, assignment))}
    return tuple(values[point] for point in POSITIONS)


def assignment_is_bijection(assignment: Sequence[tuple[int, int]]) -> bool:
    return len(assignment) == 8 and set(assignment) == set(ROOTS)


def scan_grid(
    grid: Sequence[tuple[int, int]],
) -> tuple[int, tuple[int, int, int, int], tuple[int, ...]]:
    zero_mask = []
    direction_counts = {normal: 0 for normal in NORMALS}
    for line_number, (normal, _, indices) in enumerate(LINES):
        is_zero = vector_sum(grid[index] for index in indices) == ZERO
        if is_zero:
            zero_mask.append(line_number)
            direction_counts[normal] += 1
    profile = tuple(direction_counts[normal] for normal in NORMALS)
    return len(zero_mask), profile, tuple(zero_mask)


def scan_grid_mod_q(grid: Sequence[tuple[int, int]]) -> int:
    count = 0
    for _, _, indices in LINES:
        sx, sy = vector_sum(grid[index] for index in indices)
        count += (sx % Q, sy % Q) == ZERO
    return count


def det_mod_3(matrix: tuple[int, int, int, int]) -> int:
    a, b, c, d = matrix
    return (a * d - b * c) % Q


ROOT_BY_RESIDUE = {(a % Q, b % Q): (a, b) for a, b in ROOTS}


def lift_residue(residue: tuple[int, int]) -> tuple[int, int]:
    residue = (residue[0] % Q, residue[1] % Q)
    return ZERO if residue == ZERO else ROOT_BY_RESIDUE[residue]


def apply_affine(
    matrix: tuple[int, int, int, int],
    point: tuple[int, int],
    translation: tuple[int, int] = ZERO,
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


def linear_assignment(matrix: tuple[int, int, int, int]) -> tuple[tuple[int, int], ...]:
    return tuple(lift_residue(apply_affine(matrix, point)) for point in NONZERO_POSITIONS)


def affine_grid(
    matrix: tuple[int, int, int, int], translation: tuple[int, int]
) -> tuple[tuple[int, int], ...]:
    return tuple(lift_residue(apply_affine(matrix, point, translation)) for point in POSITIONS)


def encode_profile_counter(counter: Counter[tuple[int, ...]]) -> list[dict[str, object]]:
    return [
        {"profile": list(profile), "count": counter[profile]}
        for profile in sorted(counter)
    ]


def encode_int_counter(counter: Counter[int]) -> dict[str, int]:
    return {str(key): counter[key] for key in sorted(counter)}


def encode_assignments(
    assignments: Iterable[tuple[tuple[int, int], ...]]
) -> list[list[list[int]]]:
    return [
        [[x, y] for x, y in assignment]
        for assignment in sorted(assignments)
    ]


def run_census() -> dict[str, object]:
    start = time.perf_counter()
    started_at = utc_now()
    z_histogram: Counter[int] = Counter()
    modular_z_histogram: Counter[int] = Counter()
    direction_profiles: Counter[tuple[int, ...]] = Counter()
    fingerprints: Counter[tuple[int, ...]] = Counter()
    maximizers: set[tuple[tuple[int, int], ...]] = set()
    running_maximum = -1
    modulo_mismatches = 0

    for assignment in itertools.permutations(ROOTS):
        if not assignment_is_bijection(assignment):
            raise AssertionError("permutation failed the B2 bijection check")
        grid = grid_from_assignment(assignment)
        z_value, profile, _ = scan_grid(grid)
        modular_z = scan_grid_mod_q(grid)
        z_histogram[z_value] += 1
        modular_z_histogram[modular_z] += 1
        direction_profiles[profile] += 1
        fingerprint = tuple(sorted(profile, reverse=True))
        fingerprints[fingerprint] += 1
        modulo_mismatches += modular_z != z_value
        if z_value > running_maximum:
            running_maximum = z_value
            maximizers = {assignment}
        elif z_value == running_maximum:
            maximizers.add(assignment)

    # The running maximum is derived from the enumeration, not supplied by the
    # frozen expected histogram.
    maximum = max(z_histogram)
    maximizers = {
        assignment
        for assignment in maximizers
        if scan_grid(grid_from_assignment(assignment))[0] == maximum
    }

    matrices = gl_matrices()
    gl_assignments = {linear_assignment(matrix) for matrix in matrices}
    maximizer_encoding = encode_assignments(maximizers)
    gl_encoding = encode_assignments(gl_assignments)

    affine_maximizers = {
        affine_grid(matrix, translation)
        for matrix in matrices
        for translation in POSITIONS
    }
    affine_max_z = {scan_grid(grid)[0] for grid in affine_maximizers}

    expected_histogram_check = dict(sorted(z_histogram.items())) == EXPECTED_Z_HISTOGRAM
    expected_fingerprint_check = dict(sorted(fingerprints.items())) == dict(
        sorted(EXPECTED_FINGERPRINT_HISTOGRAM.items())
    )
    gl_modular_counts = {
        scan_grid_mod_q(grid_from_assignment(assignment)) for assignment in gl_assignments
    }
    gl_exact_counts = {
        scan_grid(grid_from_assignment(assignment))[0] for assignment in gl_assignments
    }

    duplicate_assignment = list(ROOTS)
    duplicate_assignment[-1] = duplicate_assignment[0]
    mutated_roots = list(ROOTS)
    mutated_roots[-1] = (7, 7)
    mutation_checks = {
        "duplicate_root_assignment_rejected": not assignment_is_bijection(duplicate_assignment),
        "mutated_root_carrier_rejected": not validate_root_system(mutated_roots),
        "missing_affine_line_rejected": not validate_line_family(LINES[:-1]),
        "modulo_3_trap_rejected": (
            modulo_mismatches == 18000
            and gl_modular_counts == {12}
            and gl_exact_counts == {8}
        ),
    }

    checks = {
        "b2_root_system": validate_root_system(ROOTS),
        "ag23_line_family": validate_line_family(LINES),
        "assignments_exactly_8_factorial": sum(z_histogram.values()) == 40320,
        "z_histogram_matches_frozen_target": expected_histogram_check,
        "direction_profile_mass": sum(direction_profiles.values()) == 40320,
        "fingerprint_histogram_matches_frozen_target": expected_fingerprint_check,
        "maximum_is_8": maximum == 8,
        "z_equals_7_absent": z_histogram[7] == 0,
        "maximizers_exactly_48": len(maximizers) == 48,
        "all_maximizer_fingerprints_3311": all(
            tuple(sorted(scan_grid(grid_from_assignment(item))[1], reverse=True)) == (3, 3, 1, 1)
            for item in maximizers
        ),
        "gl23_has_order_48": len(matrices) == len(gl_assignments) == 48,
        "maximizers_equal_gl23_as_sets": maximizers == gl_assignments,
        "maximizer_and_gl_digests_equal": canonical_hash(maximizer_encoding)
        == canonical_hash(gl_encoding),
        "agl23_corollary_has_432_distinct_maximizers": (
            len(affine_maximizers) == 432 and affine_max_z == {8}
        ),
        "mutation_controls": all(mutation_checks.values()),
    }

    elapsed_ms = round((time.perf_counter() - start) * 1000)
    completed_at = utc_now()
    full_universe_histogram = {
        str(z): 9 * count for z, count in sorted(z_histogram.items())
    }
    results = {
        "normalized_assignments_checked": sum(z_histogram.values()),
        "exact_z_histogram": encode_int_counter(z_histogram),
        "modulo_3_z_histogram_wrong_model": encode_int_counter(modular_z_histogram),
        "integer_vs_modulo_3_mismatches": modulo_mismatches,
        "direction_order_by_normal": [list(normal) for normal in NORMALS],
        "labelled_direction_profile_histogram": encode_profile_counter(direction_profiles),
        "direction_fingerprint_histogram": encode_profile_counter(fingerprints),
        "maximum_z": maximum,
        "absent_z_values_below_maximum": [value for value in range(maximum) if z_histogram[value] == 0],
        "number_of_maximizers": len(maximizers),
        "maximizer_fingerprint": [3, 3, 1, 1],
        "maximizers_sha256": canonical_hash(maximizer_encoding),
        "gl23_assignments_sha256": canonical_hash(gl_encoding),
        "gl23_matrices_row_major": [list(matrix) for matrix in matrices],
        "full_9_factorial_corollary": {
            "justification": "Translate the unique zero cell to the origin; this is a 9-to-1 partition preserving Z and the fingerprint.",
            "assignments": 362880,
            "exact_z_histogram": full_universe_histogram,
            "number_of_maximizers": 432,
            "maximizers_identified_with": "AGL(2,3) under the unique B2 lift modulo 3",
            "agl23_maximizers_sha256": canonical_hash(
                [
                    [[x, y] for x, y in grid]
                    for grid in sorted(affine_maximizers)
                ]
            ),
        },
    }
    return {
        "schema": "p46.e04.b2_extremal_census.v1",
        "experiment_id": "P46-E04",
        "status": "PASS" if all(checks.values()) else "FAIL",
        "evidence_class": "exact finite enumeration",
        "scope": "All 8! bijections from AG(2,3) minus the fixed origin to the eight B2 roots in the simple-root basis; all 12 affine lines; integer ambient sums.",
        "non_claims": [
            "No agent-approved claim promotion or public theorem.",
            "No novelty, priority, or firstness conclusion.",
            "No extremality statement for another carrier or general q.",
            "No modulo-3 line-sum surrogate is accepted.",
        ],
        "command": "python -X utf8 -B scripts/p46_e04_b2_extremality.py --write-receipt",
        "started_at_utc": started_at,
        "completed_at_utc": completed_at,
        "elapsed_ms": elapsed_ms,
        "environment": {
            "python": sys.version,
            "platform": platform.platform(),
            "random_seed": None,
            "third_party_packages": [],
        },
        "implementation_boundary": {
            "source_package_imports": [],
            "source_package_files_read_at_runtime": [],
            "root_realization": "B2 simple-root coordinates",
            "line_generation": "projective normal forms n dot x = c",
            "zero_test": "ordinary integer vector equality",
            "checker_sha256": sha256_file(Path(__file__)),
            "independent_verifier": "scripts/p46_e04_b2_verify.py",
        },
        "universe": {
            "field": "F_3",
            "origin": list(ORIGIN),
            "position_order": [list(point) for point in POSITIONS],
            "nonzero_position_order": [list(point) for point in NONZERO_POSITIONS],
            "b2_roots": [list(root) for root in ROOTS],
            "projective_normals": [list(normal) for normal in NORMALS],
            "affine_line_count": len(LINES),
            "coefficient_domain": "Z^2",
        },
        "results": results,
        "mutation_checks": mutation_checks,
        "checks": checks,
        "pass": all(checks.values()),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    payload = run_census()
    if args.write_receipt:
        RECEIPT.parent.mkdir(parents=True, exist_ok=True)
        RECEIPT.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    summary = {
        "experiment_id": payload["experiment_id"],
        "pass": payload["pass"],
        "elapsed_ms": payload["elapsed_ms"],
        "assignments": payload["results"]["normalized_assignments_checked"],
        "histogram": payload["results"]["exact_z_histogram"],
        "maximum_z": payload["results"]["maximum_z"],
        "maximizers": payload["results"]["number_of_maximizers"],
        "maximizers_equal_gl23": payload["checks"]["maximizers_equal_gl23_as_sets"],
        "receipt_written": args.write_receipt,
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0 if payload["pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
