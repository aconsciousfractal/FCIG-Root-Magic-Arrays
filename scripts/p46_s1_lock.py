#!/usr/bin/env python3
"""Self-contained public normalization fixture.

It checks only conventions and exact artifacts distributed with this
repository; no external input or solver is required.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path
from typing import Callable, Iterable


ROOT = Path(__file__).resolve().parents[1]
RECEIPT = ROOT / "reports" / "P46_E00_PUBLIC_NORMALIZATION_FIXTURE.json"
NORMALIZATION_LOCK = ROOT / "NORMALIZATION_LOCK.md"
EXACT_JSON_PATHS = (
    "data/P46_S10C_B12_ROOT_MAGIC_FRAME.json",
    "data/P46_S10C_B12_ZERO_SUM_ROW_RESOLUTION.json",
    "data/P46_S10C_C12_ROOT_MAGIC_FRAME.json",
    "data/P46_S10C_D21_ROOT_MAGIC_FRAME.json",
)

B2_GRID = (
    ((1, 1), (0, -1), (-1, 0)),
    ((-2, -1), (0, 0), (2, 1)),
    ((1, 0), (0, 1), (-1, -1)),
)


def sha256_bytes(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def sha256(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def canonical_sha256(value: object) -> str:
    payload = json.dumps(
        value, sort_keys=True, separators=(",", ":"), ensure_ascii=True
    ).encode("utf-8")
    return sha256_bytes(payload)


def matrix_rank(matrix: list[list[int]]) -> int:
    rows = [[Fraction(value) for value in row] for row in matrix]
    rank = 0
    for column in range(len(rows[0])):
        pivot = next(
            (row for row in range(rank, len(rows)) if rows[row][column]), None
        )
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        pivot_value = rows[rank][column]
        rows[rank] = [entry / pivot_value for entry in rows[rank]]
        for row in range(len(rows)):
            if row == rank or not rows[row][column]:
                continue
            factor = rows[row][column]
            rows[row] = [
                entry - factor * pivot_entry
                for entry, pivot_entry in zip(rows[row], rows[rank], strict=True)
            ]
        rank += 1
    return rank


def balance_constraint_rank(order: int) -> int:
    rows: list[list[int]] = []
    for row in range(order):
        rows.append([int(cell // order == row) for cell in range(order * order)])
    for column in range(order):
        rows.append([int(cell % order == column) for cell in range(order * order)])
    rows.append([int(cell // order == cell % order) for cell in range(order * order)])
    rows.append([
        int(cell // order + cell % order == order - 1)
        for cell in range(order * order)
    ])
    return matrix_rank(rows)


def field_lines(
    elements: Iterable[int],
    add: Callable[[int, int], int],
    multiply: Callable[[int, int], int],
) -> list[frozenset[tuple[int, int]]]:
    values = tuple(elements)
    lines = [
        frozenset((x, add(multiply(slope, x), intercept)) for x in values)
        for slope in values
        for intercept in values
    ]
    lines.extend(
        frozenset((intercept, y) for y in values) for intercept in values
    )
    return lines


def incidence_summary(
    elements: Iterable[int], lines: list[frozenset[tuple[int, int]]]
) -> dict[str, object]:
    values = tuple(elements)
    points = [(x, y) for x in values for y in values]
    pair_counts = [
        sum(first in line and second in line for line in lines)
        for first, second in itertools.combinations(points, 2)
    ]
    point_counts = [sum(point in line for line in lines) for point in points]
    line_sizes = sorted({len(line) for line in lines})
    point_line_counts = sorted(set(point_counts))
    affine_plane_axioms = (
        len(set(lines)) == len(lines)
        and len(line_sizes) == 1
        and min(pair_counts) == max(pair_counts) == 1
    )
    return {
        "point_count": len(points),
        "line_count": len(lines),
        "unique_line_count": len(set(lines)),
        "line_sizes": line_sizes,
        "point_line_counts": point_line_counts,
        "pair_line_count_min": min(pair_counts),
        "pair_line_count_max": max(pair_counts),
        "affine_plane_axioms": affine_plane_axioms,
    }


def gf4_add(left: int, right: int) -> int:
    return left ^ right


def gf4_multiply(left: int, right: int) -> int:
    left_constant, left_x = left & 1, (left >> 1) & 1
    right_constant, right_x = right & 1, (right >> 1) & 1
    constant = (left_constant * right_constant) ^ (left_x * right_x)
    x_coefficient = (
        (left_constant * right_x)
        ^ (left_x * right_constant)
        ^ (left_x * right_x)
    )
    return constant | (x_coefficient << 1)


def vector_sum(vectors: list[tuple[int, ...]]) -> tuple[int, ...]:
    return tuple(
        sum(vector[index] for vector in vectors)
        for index in range(len(vectors[0]))
    )


def direction_profile(
    labeling: dict[tuple[int, int], tuple[int, ...]], *, modulo: bool
) -> list[int]:
    order = 3
    dimension = len(next(iter(labeling.values())))
    zero = (0,) * dimension
    profile: list[int] = []
    for slope in range(order):
        count = 0
        for intercept in range(order):
            total = vector_sum([
                labeling[(x, (slope * x + intercept) % order)]
                for x in range(order)
            ])
            count += (
                all(value % order == 0 for value in total)
                if modulo else total == zero
            )
        profile.append(count)
    vertical = 0
    for intercept in range(order):
        total = vector_sum([labeling[(intercept, y)] for y in range(order)])
        vertical += (
            all(value % order == 0 for value in total)
            if modulo else total == zero
        )
    profile.append(vertical)
    return profile


def contains_float(value: object) -> bool:
    if isinstance(value, float):
        return True
    if isinstance(value, list):
        return any(contains_float(item) for item in value)
    if isinstance(value, dict):
        return any(contains_float(item) for item in value.values())
    return False


def mathematical_payload(rel: str, document: dict[str, object]) -> object:
    if rel.endswith("C12_ROOT_MAGIC_FRAME.json"):
        excluded = {
            "frame_elapsed_seconds", "frame_solver_message", "frame_solver_status"
        }
        return {key: value for key, value in document.items() if key not in excluded}
    return document


def build_receipt() -> dict[str, object]:
    rank_rows = []
    for order in range(3, 13):
        observed = balance_constraint_rank(order)
        rank_rows.append({
            "n": order,
            "observed_rank": observed,
            "expected_rank": 2 * order + 1,
            "dimension": order * order - observed,
        })
    order_two_rank = balance_constraint_rank(2)

    prime_three = incidence_summary(
        range(3), field_lines(
            range(3), lambda left, right: (left + right) % 3,
            lambda left, right: (left * right) % 3,
        )
    )
    gf4 = incidence_summary(range(4), field_lines(range(4), gf4_add, gf4_multiply))
    ring4 = incidence_summary(
        range(4), field_lines(
            range(4), lambda left, right: (left + right) % 4,
            lambda left, right: (left * right) % 4,
        )
    )

    labeling = {
        (row, column): B2_GRID[row][column]
        for row in range(3) for column in range(3)
    }
    ambient_profile = direction_profile(labeling, modulo=False)
    modulo_profile = direction_profile(labeling, modulo=True)
    translated = {
        ((row - 1) % 3, (column - 1) % 3): value
        for (row, column), value in labeling.items()
    }
    translated_profile = direction_profile(translated, modulo=False)

    def affine_map(point: tuple[int, int]) -> tuple[int, int]:
        row, column = point
        return ((row + column + 1) % 3, (column + 2) % 3)

    affine_image = {affine_map(point): value for point, value in translated.items()}
    affine_profile = direction_profile(affine_image, modulo=False)

    exact_rows = []
    source_bindings: dict[str, str] = {
        "NORMALIZATION_LOCK.md": sha256(NORMALIZATION_LOCK),
        "scripts/p46_s1_lock.py": sha256(Path(__file__)),
    }
    no_float_checks = []
    for rel in EXACT_JSON_PATHS:
        path = ROOT / rel
        document = json.loads(path.read_text(encoding="utf-8"))
        payload = mathematical_payload(rel, document)
        has_float = contains_float(payload)
        no_float_checks.append(not has_float)
        source_bindings[rel] = sha256(path)
        exact_rows.append({
            "path": rel,
            "mathematical_payload_contains_float": has_float,
            "mathematical_payload_sha256": canonical_sha256(payload),
        })

    checks = {
        "constraint_rank_all_n_3_through_12": all(
            row["observed_rank"] == row["expected_rank"] for row in rank_rows
        ),
        "n2_is_explicit_exception": order_two_rank == 4,
        "ag2_3_prime_field_axioms": prime_three["affine_plane_axioms"] is True,
        "ag2_4_actual_field_axioms": gf4["affine_plane_axioms"] is True,
        "z4_wrong_control_rejected": ring4["affine_plane_axioms"] is False,
        "b2_zero_at_legacy_center": B2_GRID[1][1] == (0, 0),
        "b2_ambient_profile": ambient_profile == [3, 1, 1, 3],
        "b2_line_exact_count": sum(ambient_profile) == 8,
        "b2_modulo_q_wrong_control": modulo_profile == [3, 3, 3, 3],
        "center_to_origin_translation": translated[(0, 0)] == (0, 0),
        "translation_preserves_z_and_fingerprint": (
            sum(translated_profile) == sum(ambient_profile)
            and sorted(translated_profile) == sorted(ambient_profile)
        ),
        "affine_precomposition_preserves_z_and_fingerprint": (
            sum(affine_profile) == sum(ambient_profile)
            and sorted(affine_profile) == sorted(ambient_profile)
        ),
        "selected_exact_mathematical_payloads_have_no_float": all(no_float_checks),
        "float_mutation_is_detected": contains_float({"exact": [1, 2, 0.5]}),
    }
    passed = all(checks.values())
    return {
        "schema": "root_magic_arrays_public_normalization_fixture_v1",
        "experiment_id": "P46-E00-PUBLIC",
        "pass": passed,
        "decision": "PASS_PUBLIC_NORMALIZATION_FIXTURE" if passed else "FAIL",
        "scope": (
            "Self-contained public normalization and exact-arithmetic fixtures "
            "for artifacts distributed with this repository."
        ),
        "contract": {
            "matrix_order_n": "integer n>=3; balance-space rank does not require a field",
            "odd_matrix_order": "required only for a unique centre and odd-order norm strata",
            "affine_order_q": "prime power; use the actual finite field",
            "coefficient_domain": "exact ambient arithmetic, not modulo q or float tolerance",
            "legacy_zero_position": "((q-1)/2,(q-1)/2) for imported odd-order arrays",
            "canonical_zero_position": "(0,0) after explicit affine translation",
            "line_exact_vs_extremal": "line-exactness never implies global extremality",
        },
        "checks": checks,
        "results": {
            "constraint_rank_rows": rank_rows,
            "n2_observed_rank": order_two_rank,
            "ag2_3": prime_three,
            "ag2_4": gf4,
            "wrong_z4_control": ring4,
            "b2": {
                "ambient_profile": ambient_profile,
                "ambient_z": sum(ambient_profile),
                "wrong_modulo_q_profile": modulo_profile,
                "translated_profile": translated_profile,
                "affine_image_profile": affine_profile,
            },
            "exact_json_rows": exact_rows,
        },
        "source_bindings": source_bindings,
        "non_claims": [
            "This fixture checks only the conventions and exact artifacts identified in source_bindings.",
            "This fixture does not prove the manuscript's general theorems.",
            "No external input or solver is required.",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    payload = build_receipt()
    if payload["pass"] is not True:
        raise SystemExit("FAIL public normalization fixture")
    if args.write_receipt:
        RECEIPT.write_text(
            json.dumps(payload, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    elif RECEIPT.is_file():
        observed = json.loads(RECEIPT.read_text(encoding="utf-8"))
        if observed != payload:
            raise SystemExit("FAIL public normalization receipt drift")
    print("PASS_PUBLIC_NORMALIZATION_FIXTURE")


if __name__ == "__main__":
    main()
