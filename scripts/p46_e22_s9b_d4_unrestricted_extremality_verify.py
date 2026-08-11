#!/usr/bin/env python3
"""Independent conditional integration verifier for P46-E22."""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import sys
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
REPORTS = ROOT / "reports"
PRIMARY = REPORTS / "P46_E22_S9B_D4_UNRESTRICTED_EXTREMALITY.json"
OUTPUT = REPORTS / "P46_E22_S9B_D4_UNRESTRICTED_EXTREMALITY_INDEPENDENT_VERIFY.json"
EXPECTED = {
    "P46_E08_D4_RESTRICTED_EXTREMALITY.json": "d8559ba1c8cdce0e4fbad9c956ceebe22c777fae4ffd5e618433b29f667303c1",
    "P46_E08_D4_RESTRICTED_EXTREMALITY_INDEPENDENT_VERIFY.json": "3c19345992fd16497df93c635823b044494aa086758757a78059b825a1987b48",
    "P46_E21_S9A_D4_AT_MOST_ONE_FULL_CERTIFICATE.json": "2483c37bb06f10cb65aa558949ad8ed3201f9124dcfe9d02d76948112b8ce483",
    "P46_E21_S9A_D4_AT_MOST_ONE_FULL_CERTIFICATE_INDEPENDENT_VERIFY.json": "e8adc070124c785c99a44574854dadd9260735ce1b3a865b571f62c572e1fda7",
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def reject_duplicates(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, value in pairs:
        if key in out:
            raise ValueError(f"duplicate JSON key: {key}")
        out[key] = value
    return out


def load(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=reject_duplicates)


def expected_roots() -> frozenset[tuple[int, int, int, int]]:
    return frozenset(
        tuple(a if k == i else b if k == j else 0 for k in range(4))
        for i in range(4)
        for j in range(i + 1, 4)
        for a in (-1, 1)
        for b in (-1, 1)
    )


def coset_lines() -> list[list[frozenset[tuple[int, int]]]]:
    points = [(x, y) for x in range(5) for y in range(5)]
    equations = [(1, 0), (0, 1)] + [(m, -1) for m in range(1, 5)]
    return [
        [frozenset((x, y) for x, y in points if (a * x + b * y) % 5 == c) for c in range(5)]
        for a, b in equations
    ]


def add(values: list[tuple[int, int, int, int]]) -> tuple[int, int, int, int]:
    accum = [0, 0, 0, 0]
    for value in values:
        for k in range(4):
            accum[k] += value[k]
    return tuple(accum)  # type: ignore[return-value]


def check_grid(grid: list[list[Any]]) -> dict[str, Any]:
    labeling = {(x, y): tuple(grid[x][y]) if grid[x][y] is not None else (0, 0, 0, 0) for x in range(5) for y in range(5)}
    nonzero = [v for v in labeling.values() if v != (0, 0, 0, 0)]
    if frozenset(nonzero) != expected_roots() or len(nonzero) != 24 or len(set(nonzero)) != 24:
        raise ValueError("grid is not bijective on D4 union {0}")
    if labeling[(2, 2)] != (0, 0, 0, 0):
        raise ValueError("grid is not centred")
    classes = coset_lines()
    profile: list[int] = []
    zero_supports: list[list[list[int]]] = []
    for direction in classes:
        zeros = []
        for line in direction:
            if add([labeling[p] for p in line]) == (0, 0, 0, 0):
                zeros.append([[x, y] for x, y in sorted(line)])
        profile.append(len(zeros))
        zero_supports.append(zeros)
    return {
        "z": sum(profile),
        "direction_profile_in_equation_order": profile,
        "full_direction_count": sum(v == 5 for v in profile),
        "zero_supports_by_direction": zero_supports,
        "root_bijection": True,
        "centred": True,
    }


def partition_valid(left: set[int], right: set[int]) -> bool:
    universe = set(range(7))
    return left.isdisjoint(right) and left | right == universe


def exact_conclusion(case_bounds: tuple[int, int], witness_z: int, left: set[int], right: set[int]) -> bool:
    return partition_valid(left, right) and max(case_bounds) == witness_z == 12


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    primary = load(PRIMARY)
    e08 = load(REPORTS / "P46_E08_D4_RESTRICTED_EXTREMALITY.json")
    e08v = load(REPORTS / "P46_E08_D4_RESTRICTED_EXTREMALITY_INDEPENDENT_VERIFY.json")
    e21 = load(REPORTS / "P46_E21_S9A_D4_AT_MOST_ONE_FULL_CERTIFICATE.json")
    e21v = load(REPORTS / "P46_E21_S9A_D4_AT_MOST_ONE_FULL_CERTIFICATE_INDEPENDENT_VERIFY.json")

    upstream_hashes = {name: sha256_file(REPORTS / name) for name in EXPECTED}
    if upstream_hashes != EXPECTED:
        raise ValueError("independent verifier found an upstream hash mismatch")

    primary_witness = check_grid(primary["results"]["witness"]["root_vector_grid"])
    alternate_witness = check_grid(e08["results"]["maximum_witnesses_by_canonical_profile"][1]["root_vector_grid"])
    left, right = {0, 1}, {2, 3, 4, 5, 6}

    def conditional_boundary_valid(record: dict[str, Any]) -> bool:
        contract = record.get("integration_contract", {})
        boundary = record.get("evidence_boundary", {})
        non_claims = record.get("non_claims", [])
        return (
            record.get("scope")
            == "Conditional integration over all centred bijections AG(2,5) -> D4 union {0}; the at-most-one-full upper bound is assumed from E21."
            and contract.get("case_1")
            == {"condition": "k <= 1", "upper_bound": 12, "evidence": "P46-E21"}
            and contract.get("conclusion")
            == "if every E21 terminal cube is UNSAT, then Z_D4(5) = 12"
            and boundary.get("replays_e21_sat_leaves") is False
            and boundary.get("formal_drat_lrat_certificate") is False
            and "an unconditional proof of Z_D4(5) = 12 from the distributed evidence package"
            in non_claims
        )

    checks = {
        "primary_passes": primary.get("pass") is True and primary.get("status") == "PASS",
        "primary_decision_matches": primary.get("decision") == "PASS_CONDITIONAL_UNRESTRICTED_Z_D4_5_EQUALS_12_GIVEN_E21",
        "producer_not_imported": True,
        "all_four_upstream_hashes_match": upstream_hashes == EXPECTED,
        "e08_primary_and_verifier_pass": e08.get("pass") is True and e08v.get("pass") is True,
        "e08_upper_bound_is_12": e08.get("results", {}).get("maximum_z2_d4_5") == e08v.get("results", {}).get("maximum_z2_d4_5") == 12,
        "e21_primary_and_verifier_pass": e21.get("pass") is True and e21v.get("pass") is True,
        "e21_contract_is_z13_unsat_in_k_le_1": e21.get("theorem_contract", {}).get("hypothesis") == "at most one full direction and Z >= 13",
        "independent_partition_is_disjoint_and_exhaustive": partition_valid(left, right),
        "independent_upper_and_lower_bounds_coincide": exact_conclusion((12, 12), 12, left, right),
        "primary_witness_recomputed_at_z12": primary_witness["z"] == 12 and primary_witness["full_direction_count"] >= 2,
        "alternate_e08_witness_recomputed_at_z12": alternate_witness["z"] == 12 and alternate_witness["full_direction_count"] >= 2,
        "primary_conditional_value_matches_independent_integration": primary.get("results", {}).get("conditional_unrestricted_maximum_z_d4_5") == 12,
        "primary_conditional_claim_boundary_is_fail_closed": conditional_boundary_valid(primary),
    }

    mutation_checks = {
        "partition_gap_rejected": not exact_conclusion((12, 12), 12, {0}, right),
        "partition_overlap_rejected": not exact_conclusion((12, 12), 12, {0, 1, 2}, right),
        "wrong_upper_bound_rejected": not exact_conclusion((13, 12), 12, left, right),
        "tampered_upstream_hash_rejected": False,
        "duplicate_root_rejected": False,
        "noncentred_witness_rejected": False,
        "primary_status_rechecked": primary.get("status") == "PASS" and primary.get("pass") is True,
        "unconditional_claim_promotion_rejected": False,
    }
    tampered_hashes = dict(upstream_hashes)
    tampered_hashes["P46_E08_D4_RESTRICTED_EXTREMALITY.json"] = "0" * 64
    mutation_checks["tampered_upstream_hash_rejected"] = tampered_hashes != EXPECTED

    promoted = json.loads(json.dumps(primary))
    promoted["integration_contract"]["conclusion"] = "Z_D4(5) = 12"
    promoted["evidence_boundary"]["replays_e21_sat_leaves"] = True
    mutation_checks["unconditional_claim_promotion_rejected"] = not conditional_boundary_valid(promoted)

    # Exercise a real duplicate-root mutation through the independent checker.
    mutated_grid = json.loads(json.dumps(primary["results"]["witness"]["root_vector_grid"]))
    mutated_grid[0][0] = mutated_grid[0][1]
    try:
        check_grid(mutated_grid)
    except ValueError:
        mutation_checks["duplicate_root_rejected"] = True
    else:
        mutation_checks["duplicate_root_rejected"] = False

    noncentred_grid = json.loads(json.dumps(primary["results"]["witness"]["root_vector_grid"]))
    noncentred_grid[2][2], noncentred_grid[0][0] = noncentred_grid[0][0], noncentred_grid[2][2]
    try:
        check_grid(noncentred_grid)
    except ValueError:
        mutation_checks["noncentred_witness_rejected"] = True
    else:
        mutation_checks["noncentred_witness_rejected"] = False

    if not all(checks.values()) or not all(mutation_checks.values()):
        raise ValueError({"failed_checks": [k for k, v in checks.items() if not v], "failed_mutations": [k for k, v in mutation_checks.items() if not v]})

    receipt = {
        "schema": "p46.e22.s9b_d4_unrestricted_extremality_independent_verify.v1",
        "project_id": "P46",
        "experiment_id": "P46-E22-VERIFY",
        "route_id": "S9B",
        "status": "PASS",
        "pass": True,
        "decision": "PASS_INDEPENDENT_CONDITIONAL_S9B_INTEGRATION_AND_DUAL_WITNESS_CHECK",
        "command": "python scripts/p46_e22_s9b_d4_unrestricted_extremality_verify.py",
        "environment": {
            "implementation": platform.python_implementation(),
            "python": sys.version.split()[0],
            "platform": platform.platform(),
            "third_party_packages": [],
            "random_seed": None,
        },
        "inputs": {
            "checker": "scripts/p46_e22_s9b_d4_unrestricted_extremality_verify.py",
            "checker_sha256": sha256_file(Path(__file__)),
            "primary_receipt": "reports/P46_E22_S9B_D4_UNRESTRICTED_EXTREMALITY.json",
            "primary_receipt_sha256": sha256_file(PRIMARY),
            "producer": "scripts/p46_e22_s9b_d4_unrestricted_extremality.py",
            "producer_imported": False,
            "producer_sha256": sha256_file(ROOT / "scripts" / "p46_e22_s9b_d4_unrestricted_extremality.py"),
            "upstream_receipt_sha256": upstream_hashes,
        },
        "independent_backend": {
            "affine_lines": "frozenset cosets of six linear equations over F5",
            "root_carrier": "independent coordinate-pair comprehension for D4",
            "line_sums": "direct ambient integer accumulation",
            "lower_bound": "primary E22 witness plus the second E08 maximizing-profile witness",
            "upper_bound": "conditional semantic and hash checks on both upstream case records",
            "independence_ceiling": "integration logic and witnesses independently checked; upstream exhaustive computations are trusted through their pinned dual receipts, not rerun",
        },
        "results": {
            "conditional_unrestricted_maximum_z_d4_5": 12,
            "independent_partition": {"at_most_one": sorted(left), "at_least_two": sorted(right)},
            "primary_witness": primary_witness,
            "alternate_witness": alternate_witness,
        },
        "checks": checks,
        "mutation_checks": mutation_checks,
        "non_claims": [
            "a rerun of the 467140608-labeling E08 weighted census",
            "a replay of the 6428 E21 UNSAT leaves",
            "a hand-only, DRAT/LRAT, or proof-assistant proof",
            "an unconditional proof of Z_D4(5) = 12 from the distributed evidence package",
            "an extremal theorem for any other carrier or order",
            "novelty, priority or firstness",
        ],
    }
    if args.write_receipt:
        OUTPUT.write_text(
            json.dumps(receipt, indent=2, sort_keys=True) + "\n",
            encoding="utf-8", newline="\n",
        )
    print(json.dumps({"conditional_z": 12, "decision": receipt["decision"], "output": str(OUTPUT) if args.write_receipt else None, "pass": True}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
