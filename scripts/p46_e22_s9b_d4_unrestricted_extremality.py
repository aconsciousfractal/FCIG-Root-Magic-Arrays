#!/usr/bin/env python3
"""P46-E22: conditional integration certificate for D4 extremality."""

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
OUTPUT = REPORTS / "P46_E22_S9B_D4_UNRESTRICTED_EXTREMALITY.json"

UPSTREAM = {
    "e08_primary": (
        "P46_E08_D4_RESTRICTED_EXTREMALITY.json",
        "d8559ba1c8cdce0e4fbad9c956ceebe22c777fae4ffd5e618433b29f667303c1",
    ),
    "e08_verify": (
        "P46_E08_D4_RESTRICTED_EXTREMALITY_INDEPENDENT_VERIFY.json",
        "3c19345992fd16497df93c635823b044494aa086758757a78059b825a1987b48",
    ),
    "e21_primary": (
        "P46_E21_S9A_D4_AT_MOST_ONE_FULL_CERTIFICATE.json",
        "2483c37bb06f10cb65aa558949ad8ed3201f9124dcfe9d02d76948112b8ce483",
    ),
    "e21_verify": (
        "P46_E21_S9A_D4_AT_MOST_ONE_FULL_CERTIFICATE_INDEPENDENT_VERIFY.json",
        "e8adc070124c785c99a44574854dadd9260735ce1b3a865b571f62c572e1fda7",
    ),
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sha256_json(value: Any) -> str:
    payload = json.dumps(value, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(payload).hexdigest()


def reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, value in pairs:
        if key in out:
            raise ValueError(f"duplicate JSON key: {key}")
        out[key] = value
    return out


def read_receipt(path: Path) -> dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=reject_duplicate_keys)


def d4_roots() -> set[tuple[int, int, int, int]]:
    roots: set[tuple[int, int, int, int]] = set()
    for i in range(4):
        for j in range(i + 1, 4):
            for a in (-1, 1):
                for b in (-1, 1):
                    v = [0, 0, 0, 0]
                    v[i], v[j] = a, b
                    roots.add(tuple(v))
    return roots


def affine_lines() -> tuple[list[str], list[list[int]]]:
    directions = ["rows", "columns", "slope_1", "slope_2", "slope_3", "slope_4"]
    lines: list[list[int]] = []
    lines.extend([[5 * r + c for c in range(5)] for r in range(5)])
    lines.extend([[5 * r + c for r in range(5)] for c in range(5)])
    for slope in range(1, 5):
        for intercept in range(5):
            lines.append([5 * r + ((slope * r + intercept) % 5) for r in range(5)])
    return directions, lines


def vector_sum(vectors: list[tuple[int, int, int, int]]) -> tuple[int, int, int, int]:
    return tuple(sum(v[k] for v in vectors) for k in range(4))  # type: ignore[return-value]


def validate_witness(witness: dict[str, Any]) -> dict[str, Any]:
    grid = witness["root_vector_grid"]
    if len(grid) != 5 or any(len(row) != 5 for row in grid):
        raise ValueError("witness is not a 5x5 grid")
    flattened = [tuple(v) if v is not None else (0, 0, 0, 0) for row in grid for v in row]
    expected = d4_roots()
    nonzero = [v for v in flattened if v != (0, 0, 0, 0)]
    if len(nonzero) != 24 or set(nonzero) != expected or len(set(nonzero)) != 24:
        raise ValueError("witness is not a bijection onto D4 union {0}")
    if flattened[12] != (0, 0, 0, 0):
        raise ValueError("witness is not centred")

    directions, lines = affine_lines()
    if witness["affine_line_supports_in_direction_order"] != lines:
        raise ValueError("witness line supports differ from AG(2,5)")
    sums = [vector_sum([flattened[i] for i in line]) for line in lines]
    zero_indices = [i for i, total in enumerate(sums) if total == (0, 0, 0, 0)]
    profile = [sum(5 * d <= i < 5 * (d + 1) for i in zero_indices) for d in range(6)]
    if sums != [tuple(v) for v in witness["all_30_ambient_line_sums"]]:
        raise ValueError("stored witness line sums do not match direct integer sums")
    if zero_indices != witness["zero_line_indices_in_direction_order"]:
        raise ValueError("stored witness zero-line indices do not match")
    if profile != witness["direction_profile"] or len(zero_indices) != witness["z"]:
        raise ValueError("stored witness profile or Z does not match")
    if len(zero_indices) != 12 or sum(v == 5 for v in profile) < 2:
        raise ValueError("witness does not attain 12 inside the E08 regime")

    return {
        "z": len(zero_indices),
        "direction_profile": profile,
        "full_direction_count": sum(v == 5 for v in profile),
        "zero_line_indices": zero_indices,
        "root_bijection": True,
        "centred": True,
        "ambient_integer_line_sums_recomputed": True,
        "vector_grid_sha256": sha256_json(grid),
        "upstream_labeling_sha256": witness["labeling_sha256"],
        "root_vector_grid": grid,
    }


def validate_upstream(receipts: dict[str, dict[str, Any]]) -> dict[str, bool]:
    e08 = receipts["e08_primary"]
    e08v = receipts["e08_verify"]
    e21 = receipts["e21_primary"]
    e21v = receipts["e21_verify"]
    checks = {
        "e08_primary_passes": e08.get("pass") is True and e08.get("status") == "PASS",
        "e08_decision_is_restricted_only": e08.get("decision") == "RESTRICTED_MAXIMUM_COMPUTED_NO_UNRESTRICTED_CLAIM",
        "e08_at_least_two_full_scope": "at least two complete zero-sum parallel classes" in e08.get("scope", ""),
        "e08_exact_upper_bound_12": e08.get("results", {}).get("maximum_z2_d4_5") == 12,
        "e08_no_z13_falsifier": e08.get("results", {}).get("primary_falsifier_z_at_least_13_found") is False,
        "e08_independent_verifier_passes": e08v.get("pass") is True and e08v.get("status") == "PASS",
        "e08_independent_maximum_matches": e08v.get("results", {}).get("maximum_z2_d4_5") == 12,
        "e21_primary_passes": e21.get("pass") is True and e21.get("status") == "PASS",
        "e21_decision_is_complementary_upper_bound": e21.get("decision") == "PASS_EXACT_S9A_AT_MOST_ONE_FULL_DIRECTION_UPPER_BOUND_12",
        "e21_at_most_one_full_hypothesis": e21.get("theorem_contract", {}).get("hypothesis") == "at most one full direction and Z >= 13",
        "e21_unsat_conclusion_is_upper_bound_12": e21.get("theorem_contract", {}).get("conclusion") == "no labeling exists; hence this regime has Z <= 12",
        "e21_independent_verifier_passes": e21v.get("pass") is True and e21v.get("status") == "PASS",
        "e21_all_54_profiles_verified_once": e21v.get("checks", {}).get("all_54_profiles_verified_once") is True,
        "e21_archived_verifier_reports_6428_unsat_leaves": (
            e21v.get("results", {}).get("leaf_count") == 6428
            and e21v.get("checks", {}).get("all_independent_leaves_unsat") is True
        ),
    }
    if not all(checks.values()):
        failed = [key for key, value in checks.items() if not value]
        raise ValueError(f"upstream theorem contract failed: {failed}")
    return checks


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-receipt", action="store_true")
    args = parser.parse_args()
    receipts: dict[str, dict[str, Any]] = {}
    upstream_inputs: dict[str, Any] = {}
    for key, (filename, expected_hash) in UPSTREAM.items():
        path = REPORTS / filename
        actual_hash = sha256_file(path)
        if actual_hash != expected_hash:
            raise ValueError(f"upstream hash mismatch for {filename}: {actual_hash}")
        receipts[key] = read_receipt(path)
        upstream_inputs[key] = {"path": f"reports/{filename}", "sha256": actual_hash}

    upstream_checks = validate_upstream(receipts)
    e08 = receipts["e08_primary"]
    witnesses = e08["results"]["maximum_witnesses_by_canonical_profile"]
    if len(witnesses) < 2:
        raise ValueError("E08 does not retain both maximizing profile witnesses")
    witness = validate_witness(witnesses[0])

    possible_full_direction_counts = list(range(7))
    at_most_one = [k for k in possible_full_direction_counts if k <= 1]
    at_least_two = [k for k in possible_full_direction_counts if k >= 2]
    partition_union = sorted(set(at_most_one) | set(at_least_two))
    partition_intersection = sorted(set(at_most_one) & set(at_least_two))
    partition_checks = {
        "full_direction_count_is_integer_between_0_and_6": possible_full_direction_counts == [0, 1, 2, 3, 4, 5, 6],
        "regimes_are_disjoint": partition_intersection == [],
        "regimes_are_exhaustive": partition_union == possible_full_direction_counts,
        "both_regime_upper_bounds_equal_12": e08["results"]["maximum_z2_d4_5"] == 12,
        "lower_bound_witness_has_z12": witness["z"] == 12,
    }
    if not all(partition_checks.values()):
        raise ValueError("two-regime integration failed")

    receipt = {
        "schema": "p46.e22.s9b_d4_unrestricted_extremality.v1",
        "project_id": "P46",
        "experiment_id": "P46-E22",
        "route_id": "S9B",
        "status": "PASS",
        "pass": True,
        "decision": "PASS_CONDITIONAL_UNRESTRICTED_Z_D4_5_EQUALS_12_GIVEN_E21",
        "command": "python scripts/p46_e22_s9b_d4_unrestricted_extremality.py",
        "scope": "Conditional integration over all centred bijections AG(2,5) -> D4 union {0}; the at-most-one-full upper bound is assumed from E21.",
        "environment": {
            "implementation": platform.python_implementation(),
            "python": sys.version.split()[0],
            "platform": platform.platform(),
            "third_party_packages": [],
            "random_seed": None,
        },
        "inputs": {
            "producer": "scripts/p46_e22_s9b_d4_unrestricted_extremality.py",
            "producer_sha256": sha256_file(Path(__file__)),
            "upstream_receipts": upstream_inputs,
        },
        "integration_contract": {
            "carrier": "D4 union {0}",
            "domain": "AG(2,5)",
            "normalization": "zero root at the affine centre",
            "invariant": "Z(A) = number of the 30 affine lines with ambient integer vector sum zero",
            "case_parameter": "number k in {0,...,6} of full zero-sum parallel classes",
            "case_1": {"condition": "k <= 1", "upper_bound": 12, "evidence": "P46-E21"},
            "case_2": {"condition": "k >= 2", "upper_bound": 12, "evidence": "P46-E08"},
            "lower_bound": {"value": 12, "evidence": "directly rechecked E08 witness"},
            "conclusion": "if every E21 terminal cube is UNSAT, then Z_D4(5) = 12",
        },
        "results": {
            "conditional_unrestricted_maximum_z_d4_5": 12,
            "conditional_upper_bound": 12,
            "unconditional_lower_bound": 12,
            "possible_full_direction_counts": possible_full_direction_counts,
            "at_most_one_full_regime": at_most_one,
            "at_least_two_full_regime": at_least_two,
            "partition_union": partition_union,
            "partition_intersection": partition_intersection,
            "witness": witness,
            "dependency_graph": {
                "upper_bound": ["P46-E08", "P46-E08-VERIFY", "P46-E21", "P46-E21-VERIFY"],
                "lower_bound": ["E08 witness", "E22 direct ambient-integer recomputation"],
                "conditional_exact_value": ["upper_bound", "lower_bound", "exhaustive_disjoint_dichotomy"],
            },
        },
        "checks": {**upstream_checks, **partition_checks},
        "evidence_boundary": {
            "type": "conditional integration certificate over archived upstream results plus a direct exact witness check",
            "reproves_e08_enumeration": False,
            "replays_e21_sat_leaves": False,
            "formal_proof_assistant_artifact": False,
            "formal_drat_lrat_certificate": False,
            "evidence_ceiling": "conditional integration; no content-tree all-leaf replay or formal proof log",
        },
        "non_claims": [
            "a hand-only proof of the two computational case bounds",
            "an independent rerun of the E08 census or E21 SAT leaves",
            "a DRAT/LRAT or proof-assistant certificate",
            "an unconditional proof of Z_D4(5) = 12 from the distributed evidence package",
            "Z_Phi(q)=2q+2 for other carriers or orders",
            "novelty, priority or firstness",
        ],
    }
    if not all(receipt["checks"].values()):
        raise ValueError("not all E22 checks pass")
    if args.write_receipt:
        OUTPUT.write_text(
            json.dumps(receipt, indent=2, sort_keys=True) + "\n",
            encoding="utf-8", newline="\n",
        )
    print(json.dumps({"conditional_z": 12, "decision": receipt["decision"], "output": str(OUTPUT) if args.write_receipt else None, "pass": True}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
