"""Replay the full public core from a tree containing only manifest files.

The historical filename describes the source-tree construction, not the
runtime profile: this intentionally executes every solver-free core check.
"""

from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from check_manifest import ROOT, load_manifest


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    entries = load_manifest()
    with tempfile.TemporaryDirectory(prefix="root_magic_manifest_only_") as raw:
        target = Path(raw) / "package"
        for rel, expected in entries.items():
            source = ROOT / rel
            destination = target / rel
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, destination)
            if sha256(destination) != expected:
                raise SystemExit(f"FAIL copied digest: {rel}")
        for rel in (
            "MANIFEST_SHA256.txt",
            "CANDIDATE_ATTESTATION.json",
            "paper/Root_Magic_Arrays.pdf",
            "results/public_package_verification.json",
            "results/git_checkout_verification.json",
            "results/pdf_build_qa.json",
            "results/e21_clean_checkout_replay.json",
            "reviews/EXTERNAL_RELEASE_REVIEW.json",
            "reviews/R11B_REMEDIATION.json",
            "reviews/R12_EXTERNAL_REVIEW.json",
            "reviews/OWNER_PUBLICATION_DECISION.json",
        ):
            source = ROOT / rel
            if not source.is_file():
                continue
            destination = target / rel
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, destination)

        command = [
            sys.executable, "-X", "utf8", "-B", "scripts/verify.py",
            "--profile", "core", "--skip-manifest",
        ]
        env = os.environ.copy()
        if sys.flags.optimize:
            env["PYTHONOPTIMIZE"] = str(sys.flags.optimize)
        else:
            env.pop("PYTHONOPTIMIZE", None)
        completed = subprocess.run(
            command, cwd=target, env=env, text=True, encoding="utf-8",
            errors="replace", capture_output=True,
        )
        if completed.returncode or "PASS_ROOT_MAGIC_ARRAYS_PUBLIC_PACKAGE" not in completed.stdout:
            raise SystemExit(
                "FAIL manifest-only replay\n"
                + completed.stdout[-5000:] + "\n" + completed.stderr[-5000:]
            )
    print(f"PASS manifest-only replay: {len(entries)} source entries")


if __name__ == "__main__":
    main()
