"""Aggregate verifier for the public Root-Magic Arrays package."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
RESULT = ROOT / "results" / "public_package_verification.json"

CORE = [
    "p46_s1_lock.py",
    "p46_e16_s8a_coisometry.py",
    "p46_e16_s8a_coisometry_verify.py",
    "p46_e17_s8b_b2_structural.py",
    "p46_e17_s8b_b2_structural_verify.py",
    "p46_e18_s8c_d4_orbit_structure.py",
    "p46_e18_s8c_d4_orbit_structure_verify.py",
    "p46_e19_s8d_i2_positive_orbits.py",
    "p46_e19_s8d_i2_positive_orbits_verify.py",
    "p46_e20_s8e_d4_directional_profiles.py",
    "p46_e20_s8e_d4_directional_profiles_verify.py",
    "p46_e22_s9b_d4_unrestricted_extremality.py",
    "p46_e22_s9b_d4_unrestricted_extremality_verify.py",
    "p46_e28_s10c_b12_root_magic_frame.py",
    "p46_e28_s10c_b12_root_magic_frame_verify.py",
    "p46_e29_s10c_c12_root_magic_frame.py",
    "p46_e29_s10c_c12_root_magic_frame_verify.py",
    "p46_e31_s10c_d21_root_magic_frame.py",
    "p46_e31_s10c_d21_root_magic_frame_verify.py",
]


def run(command: list[str], timeout: int = 900) -> dict[str, object]:
    start = time.monotonic()
    completed = subprocess.run(
        command, cwd=ROOT, text=True, encoding="utf-8", errors="replace",
        capture_output=True, timeout=timeout, env=os.environ.copy(),
    )
    def portable(value: str) -> str:
        return value.replace(str(ROOT), ".").replace(sys.executable, "python")

    record = {
        "command": " ".join(["python", *command[1:]]),
        "returncode": completed.returncode,
        "elapsed_ms": int((time.monotonic() - start) * 1000),
        "stdout_tail": portable(completed.stdout[-1200:]),
        "stderr_tail": portable(completed.stderr[-1200:]),
    }
    if completed.returncode:
        raise RuntimeError(json.dumps(record, indent=2))
    return record


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--profile", choices=("manifest", "core", "full"), default="core")
    parser.add_argument("--skip-manifest", action="store_true")
    parser.add_argument("--write-result", action="store_true")
    args = parser.parse_args()

    records: list[dict[str, object]] = []
    if not args.skip_manifest:
        records.append(run([sys.executable, "-X", "utf8", "-B", "scripts/check_manifest.py", "--closed-tree"]))
    records.append(run([sys.executable, "-X", "utf8", "-B", "scripts/verify_manuscript.py"]))

    if args.profile == "manifest":
        print("PASS public package manifest profile")
        return

    for script in CORE:
        records.append(run([sys.executable, "-X", "utf8", "-B", f"scripts/{script}"]))

    if args.profile == "full":
        records.append(run([sys.executable, "-X", "utf8", "-B", "scripts/run_e21_replay.py"], timeout=57600))

    if args.write_result:
        RESULT.parent.mkdir(parents=True, exist_ok=True)
        source_commit = subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, check=True,
            capture_output=True, text=True, encoding="utf-8",
        ).stdout.strip()
        source_tree = subprocess.run(
            ["git", "rev-parse", "HEAD^{tree}"], cwd=ROOT, check=True,
            capture_output=True, text=True, encoding="utf-8",
        ).stdout.strip()
        payload = {
            "schema": "root_magic_arrays_public_package_verification_v1",
            "profile": args.profile,
            "pass": True,
            "source_commit": source_commit,
            "source_tree": source_tree,
            "commands": records,
            "python": sys.version,
            "manifest_sha256": hashlib.sha256((ROOT / "MANIFEST_SHA256.txt").read_bytes()).hexdigest() if (ROOT / "MANIFEST_SHA256.txt").is_file() else None,
        }
        RESULT.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("PASS_ROOT_MAGIC_ARRAYS_PUBLIC_PACKAGE")


if __name__ == "__main__":
    main()
