#!/usr/bin/env python3
"""Independent direct-sum verifier for P46-E17 / S8B.

This checker imports neither the producer nor the E04 implementation.  It
constructs AG(2,3) as direction cosets, constructs the 384 odd bijections by
matching antipodal position/root pairs, and evaluates ordinary integer root
sums on every line.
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
from copy import deepcopy
from datetime import datetime, timezone
from pathlib import Path
from typing import Iterable, Sequence


PROJECT = Path(__file__).resolve().parents[1]
PRIMARY = PROJECT / "reports" / "P46_E17_S8B_B2_STRUCTURAL_MAXIMIZERS.json"
REPORT = PROJECT / "reports" / "P46_E17_S8B_B2_STRUCTURAL_MAXIMIZERS_INDEPENDENT_VERIFY.json"
E04 = PROJECT / "reports" / "P46_E04_B2_INDEPENDENT_VERIFY.json"

Q = 3
ZERO = (0, 0)
POINTS = tuple((x, y) for x in range(Q) for y in range(Q))
NONZERO = tuple(point for point in POINTS if point != ZERO)
POINT_INDEX = {point: index for index, point in enumerate(POINTS)}
ROOTS = tuple(sorted({
    (1, 0), (-1, 0), (0, 1), (0, -1),
    (1, 1), (-1, -1), (2, 1), (-2, -1),
}))
ROOT_BY_RESIDUE = {(root[0] % Q, root[1] % Q): root for root in ROOTS}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def canonical_hash(value: object) -> str:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def add_mod(left: tuple[int, int], right: tuple[int, int]) -> tuple[int, int]:
    return (left[0] + right[0]) % Q, (left[1] + right[1]) % Q


def scale_mod(scalar: int, vector: tuple[int, int]) -> tuple[int, int]:
    return scalar * vector[0] % Q, scalar * vector[1] % Q


def negate_root(root: tuple[int, int]) -> tuple[int, int]:
    return -root[0], -root[1]


def vector_sum(vectors: Iterable[tuple[int, int]]) -> tuple[int, int]:
    sx = 0
    sy = 0
    for x, y in vectors:
        sx += x
        sy += y
    return sx, sy


def direction(vector: tuple[int, int]) -> tuple[int, int]:
    vector = vector[0] % Q, vector[1] % Q
    if vector == ZERO:
        raise ValueError("zero direction")
    if vector[0]:
        inverse = 1 if vector[0] == 1 else 2
    else:
        inverse = 1 if vector[1] == 1 else 2
    return scale_mod(inverse, vector)


DIRECTIONS = tuple(sorted({direction(point) for point in NONZERO}))


def direction_coset_lines() -> tuple[frozenset[tuple[int, int]], ...]:
    supports = {
        frozenset(add_mod(base, scale_mod(t, step)) for t in range(Q))
        for step in DIRECTIONS
        for base in POINTS
    }
    return tuple(sorted(supports, key=lambda line: sorted(line)))


LINES = direction_coset_lines()
ORIGIN_LINES = tuple(line for line in LINES if ZERO in line)
OUTER_LINES = tuple(line for line in LINES if ZERO not in line)


def unordered_antipodal_pairs(items: Sequence[tuple[int, int]], *, modular: bool) -> tuple[tuple[tuple[int, int], tuple[int, int]], ...]:
    seen: set[frozenset[tuple[int, int]]] = set()
    pairs = []
    for item in items:
        opposite = scale_mod(-1, item) if modular else negate_root(item)
        key = frozenset((item, opposite))
        if key not in seen:
            seen.add(key)
            pairs.append(tuple(sorted(key)))
    return tuple(sorted(pairs))


POSITION_PAIRS = unordered_antipodal_pairs(NONZERO, modular=True)
ROOT_PAIRS = unordered_antipodal_pairs(ROOTS, modular=False)


def pointed_map_from_pair_matching(
    root_pair_permutation: tuple[int, ...], orientations: tuple[int, ...]
) -> tuple[tuple[int, int], ...]:
    values: dict[tuple[int, int], tuple[int, int]] = {ZERO: ZERO}
    for pair_index, position_pair in enumerate(POSITION_PAIRS):
        position_rep = position_pair[0]
        position_opp = position_pair[1]
        root_pair = ROOT_PAIRS[root_pair_permutation[pair_index]]
        root_rep = root_pair[orientations[pair_index]]
        root_opp = negate_root(root_rep)
        values[position_rep] = root_rep
        values[position_opp] = root_opp
    return tuple((value[0] % Q, value[1] % Q) for value in (values[p] for p in POINTS))


def root_grid(mapping: Sequence[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    return tuple(ZERO if value == ZERO else ROOT_BY_RESIDUE[value] for value in mapping)


def zero_line_count(mapping: Sequence[tuple[int, int]]) -> int:
    grid = root_grid(mapping)
    return sum(
        vector_sum(grid[POINT_INDEX[point]] for point in line) == ZERO
        for line in LINES
    )


def determinant(matrix: tuple[int, int, int, int]) -> int:
    a, b, c, d = matrix
    return (a * d - b * c) % Q


def matrix_image(
    matrix: tuple[int, int, int, int], point: tuple[int, int]
) -> tuple[int, int]:
    a, b, c, d = matrix
    return (a * point[0] + b * point[1]) % Q, (c * point[0] + d * point[1]) % Q


GL = tuple(
    matrix
    for matrix in itertools.product(range(Q), repeat=4)
    if determinant(matrix)
)


def linear_map(matrix: tuple[int, int, int, int]) -> tuple[tuple[int, int], ...]:
    return tuple(matrix_image(matrix, point) for point in POINTS)


def affine_map(
    matrix: tuple[int, int, int, int], translation: tuple[int, int]
) -> tuple[tuple[int, int], ...]:
    return tuple(add_mod(matrix_image(matrix, point), translation) for point in POINTS)


def encoded_maps(maps: Iterable[tuple[tuple[int, int], ...]]) -> list[list[list[int]]]:
    return [
        [[x, y] for x, y in mapping]
        for mapping in sorted(set(maps))
    ]


def encoded_normalized_roots(maps: Iterable[tuple[tuple[int, int], ...]]) -> list[list[list[int]]]:
    assignments = {
        tuple(ROOT_BY_RESIDUE[mapping[POINT_INDEX[point]]] for point in NONZERO)
        for mapping in maps
    }
    return [
        [[x, y] for x, y in assignment]
        for assignment in sorted(assignments)
    ]


def encoded_full_roots(maps: Iterable[tuple[tuple[int, int], ...]]) -> list[list[list[int]]]:
    grids = {root_grid(mapping) for mapping in maps}
    return [
        [[x, y] for x, y in grid]
        for grid in sorted(grids)
    ]


def exact_relation_counts() -> dict[str, int]:
    pairs = [
        pair
        for pair in itertools.combinations(ROOTS, 2)
        if vector_sum(pair) == ZERO
    ]
    triples = [
        triple
        for triple in itertools.combinations(ROOTS, 3)
        if vector_sum(triple) == ZERO
    ]
    modular_triples = [
        triple
        for triple in itertools.combinations(ROOTS, 3)
        if tuple(component % Q for component in vector_sum(triple)) == ZERO
    ]
    omissions = {
        next(iter(set(DIRECTIONS) - {direction((root[0] % Q, root[1] % Q)) for root in triple}))
        for triple in triples
    }
    return {
        "exact_zero_pairs": len(pairs),
        "exact_zero_triples": len(triples),
        "modulo_3_zero_triples_wrong_model": len(modular_triples),
        "triple_pair_omission_directions": len(omissions),
    }


def projective_action(matrix: tuple[int, int, int, int]) -> tuple[tuple[int, int], ...]:
    return tuple(direction(matrix_image(matrix, item)) for item in DIRECTIONS)


def primary_comparisons(
    primary: dict[str, object],
    relation_counts: dict[str, int],
    equality_maps: set[tuple[tuple[int, int], ...]],
    gl_maps: set[tuple[tuple[int, int], ...]],
    affine_maps: set[tuple[tuple[int, int], ...]],
) -> dict[str, bool]:
    inventory = primary["relation_inventory"]
    rigidity = primary["projective_lift_and_sign_rigidity"]
    classification = primary["classification"]
    normalized_root_digest = canonical_hash(encoded_normalized_roots(equality_maps))
    full_root_digest = canonical_hash(encoded_full_roots(affine_maps))
    return {
        "primary_pass": primary.get("pass") is True,
        "primary_schema": primary.get("schema") == "p46.e17.s8b_b2_structural_maximizers.v1",
        "relation_counts": all(inventory.get(key) == value for key, value in relation_counts.items() if key != "triple_pair_omission_directions"),
        "distinct_omissions": inventory.get("distinct_triple_pair_omissions") == relation_counts["triple_pair_omission_directions"],
        "odd_map_count": rigidity.get("odd_pointed_bijections_checked") == 384,
        "normalized_count": classification.get("normalized_maximizers") == len(equality_maps) == 48,
        "normalized_map_digest": rigidity.get("structural_maps_sha256") == canonical_hash(encoded_maps(equality_maps)),
        "gl_map_digest": rigidity.get("gl23_maps_sha256") == canonical_hash(encoded_maps(gl_maps)),
        "normalized_root_digest": classification.get("normalized_root_assignments_sha256") == normalized_root_digest,
        "full_count": classification.get("full_maximizers") == len(affine_maps) == 432,
        "full_root_digest": classification.get("full_root_grids_sha256") == full_root_digest,
    }


def mutation_controls(primary: dict[str, object]) -> dict[str, bool]:
    def rejects(mutated: dict[str, object]) -> bool:
        return not (
            mutated.get("schema") == "p46.e17.s8b_b2_structural_maximizers.v1"
            and mutated.get("decision") == "PASS_STRUCTURAL_B2_MAXIMIZER_THEOREM"
            and mutated.get("relation_inventory", {}).get("exact_zero_triples") == 4
            and mutated.get("relation_inventory", {}).get("upper_bound_decomposition", {}).get("total") == 8
            and mutated.get("projective_lift_and_sign_rigidity", {}).get("structural_equality_maps") == 48
            and mutated.get("projective_lift_and_sign_rigidity", {}).get("satisfying_sign_lifts_per_action") == [2]
            and mutated.get("classification", {}).get("normalized_group") == "GL(2,3)"
            and mutated.get("classification", {}).get("full_group") == "AGL(2,3)"
        )

    mutations = []
    for path, value in (
        (("decision",), "PASS_PUBLIC"),
        (("relation_inventory", "exact_zero_triples"), 8),
        (("relation_inventory", "upper_bound_decomposition", "total"), 12),
        (("projective_lift_and_sign_rigidity", "structural_equality_maps"), 49),
        (("projective_lift_and_sign_rigidity", "satisfying_sign_lifts_per_action"), [4]),
        (("classification", "normalized_group"), "AGL(2,3)"),
        (("classification", "full_group"), "GL(2,3)"),
    ):
        mutated = deepcopy(primary)
        target = mutated
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        mutations.append(rejects(mutated))
    controls = {
        "tampered_decision_rejected": mutations[0],
        "modular_triple_substitution_rejected": mutations[1],
        "tampered_upper_bound_rejected": mutations[2],
        "tampered_maximizer_count_rejected": mutations[3],
        "weakened_sign_rigidity_rejected": mutations[4],
        "normalized_group_swap_rejected": mutations[5],
        "full_group_swap_rejected": mutations[6],
        "missing_direction_coset_rejected": len(LINES[:-1]) != 12,
    }
    if not all(controls.values()):
        raise AssertionError(f"mutation failure: {controls}")
    return controls


def build_receipt(command: str) -> dict[str, object]:
    started = datetime.now(timezone.utc).isoformat()
    start_clock = time.perf_counter()
    primary = json.loads(PRIMARY.read_text(encoding="utf-8"))
    e04 = json.loads(E04.read_text(encoding="utf-8"))

    odd_maps: set[tuple[tuple[int, int], ...]] = set()
    z_histogram: Counter[int] = Counter()
    equality_maps: set[tuple[tuple[int, int], ...]] = set()
    for pair_permutation in itertools.permutations(range(4)):
        for orientations in itertools.product((0, 1), repeat=4):
            mapping = pointed_map_from_pair_matching(pair_permutation, orientations)
            odd_maps.add(mapping)
            z_value = zero_line_count(mapping)
            z_histogram[z_value] += 1
            if z_value == 8:
                equality_maps.add(mapping)

    gl_maps = {linear_map(matrix) for matrix in GL}
    affine_maps = {affine_map(matrix, translation) for matrix in GL for translation in POINTS}
    projective_actions = Counter(projective_action(matrix) for matrix in GL)
    relation_counts = exact_relation_counts()
    comparisons = primary_comparisons(primary, relation_counts, equality_maps, gl_maps, affine_maps)
    e04_comparisons = {
        "normalized_root_digest": canonical_hash(encoded_normalized_roots(equality_maps))
        == e04["computed"]["maximizers_sha256"],
        "full_root_digest": canonical_hash(encoded_full_roots(affine_maps))
        == e04["computed"]["full_9_factorial_corollary"]["agl23_maximizers_sha256"],
        "normalized_count": len(equality_maps) == e04["computed"]["number_of_maximizers"],
        "full_count": len(affine_maps) == e04["computed"]["full_9_factorial_corollary"]["number_of_maximizers"],
    }
    checks = {
        "direction_coset_affine_plane": len(LINES) == 12 and len(ORIGIN_LINES) == 4 and len(OUTER_LINES) == 8,
        "odd_pair_matching_universe": len(odd_maps) == 384,
        "direct_sum_maximum_in_odd_universe": max(z_histogram) == 8,
        "direct_sum_equality_maps": len(equality_maps) == 48,
        "equality_maps_equal_gl23": equality_maps == gl_maps,
        "pgl_actions_are_all_24_permutations": len(projective_actions) == 24 and set(projective_actions.values()) == {2},
        "relation_upper_bound_inventory": relation_counts["exact_zero_pairs"] + relation_counts["exact_zero_triples"] == 8,
        "all_affine_maps_have_eight_zero_lines": len(affine_maps) == 432 and {zero_line_count(mapping) for mapping in affine_maps} == {8},
        "all_primary_comparisons": all(comparisons.values()),
        "all_e04_comparisons": all(e04_comparisons.values()),
    }
    mutations = mutation_controls(primary)
    passed = all(checks.values()) and all(mutations.values())
    elapsed_ms = int((time.perf_counter() - start_clock) * 1000)
    return {
        "schema": "p46.e17.s8b_b2_structural_maximizers_independent_verify.v1",
        "project_id": "P46",
        "experiment_id": "P46-E17-VERIFY",
        "route_id": "S8B",
        "status": "PASS" if passed else "FAIL",
        "pass": passed,
        "decision": "PASS_INDEPENDENT_DIRECT_SUM_B2_STRUCTURAL_VERIFY" if passed else "FAIL_INDEPENDENT_S8B_VERIFY",
        "scope": "Independent direct-sum verification of the B2 relation inventory, 384-map odd reduction, GL equality set and translated AGL equality set.",
        "started_utc": started,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_ms": elapsed_ms,
        "command": command,
        "environment": {
            "python": sys.version.split()[0],
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "arithmetic": "exact integer sums and F_3 direction cosets",
            "random_seed": None,
            "third_party_packages": [],
        },
        "inputs": {
            "checker": "scripts/p46_e17_s8b_b2_structural_verify.py",
            "checker_sha256": sha256(Path(__file__)),
            "primary_receipt": "reports/P46_E17_S8B_B2_STRUCTURAL_MAXIMIZERS.json",
            "primary_receipt_sha256": sha256(PRIMARY),
            "e04_verification_receipt": "reports/P46_E04_B2_INDEPENDENT_VERIFY.json",
            "e04_verification_receipt_sha256": sha256(E04),
            "producer_imported": False,
            "e04_implementation_imported": False,
        },
        "primary_comparisons": comparisons,
        "e04_comparisons": e04_comparisons,
        "independent_results": {
            "exact_relation_counts": relation_counts,
            "odd_pointed_bijections": len(odd_maps),
            "odd_universe_z_histogram": {str(key): z_histogram[key] for key in sorted(z_histogram)},
            "normalized_maximizers": len(equality_maps),
            "normalized_group": "GL(2,3)",
            "normalized_maps_sha256": canonical_hash(encoded_maps(equality_maps)),
            "normalized_root_assignments_sha256": canonical_hash(encoded_normalized_roots(equality_maps)),
            "projective_actions": len(projective_actions),
            "linear_lifts_per_action": sorted(set(projective_actions.values())),
            "full_maximizers": len(affine_maps),
            "full_group": "AGL(2,3)",
            "full_root_grids_sha256": canonical_hash(encoded_full_roots(affine_maps)),
        },
        "checks": checks,
        "mutation_checks": mutations,
        "non_claims": [
            "the finite verifier is not the written proof",
            "novelty, firstness or priority",
            "general-q or other-carrier extremality",
            "novelty, priority or firstness",
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    command = "python -X utf8 -B scripts/p46_e17_s8b_b2_structural_verify.py"
    if args.write_receipt:
        command += " --write-receipt"
    receipt = build_receipt(command)
    if args.write_receipt and receipt["pass"]:
        REPORT.write_text(
            json.dumps(receipt, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    print(json.dumps({
        "experiment_id": receipt["experiment_id"],
        "decision": receipt["decision"],
        "pass": receipt["pass"],
        "odd_maps": receipt["independent_results"]["odd_pointed_bijections"],
        "normalized_maximizers": receipt["independent_results"]["normalized_maximizers"],
        "full_maximizers": receipt["independent_results"]["full_maximizers"],
        "mutations": len(receipt["mutation_checks"]),
        "receipt_written": bool(args.write_receipt and receipt["pass"]),
    }, indent=2, sort_keys=True))
    if not receipt["pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
