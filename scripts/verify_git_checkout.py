"""Verify bytes exported from the committed Git HEAD, never the worktree."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path, PurePosixPath


ROOT = Path(__file__).resolve().parents[1]
RESULT = ROOT / "results" / "git_checkout_verification.json"
EVIDENCE_PATHS = {
    "CANDIDATE_ATTESTATION.json",
    "results/public_package_verification.json",
    "results/git_checkout_verification.json",
    "results/pdf_build_qa.json",
    "results/e21_clean_checkout_replay.json",
    "results/manuscript_verification.json",
    "reviews/R11B_REMEDIATION.json",
    "reviews/R12_EXTERNAL_REVIEW.json",
    "reviews/OWNER_PUBLICATION_DECISION.json",
    "reviews/EXTERNAL_RELEASE_REVIEW.json",
}


def run(
    command: list[str], *, cwd: Path, env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    completed = subprocess.run(
        command, cwd=cwd, env=env, text=True, encoding="utf-8",
        errors="replace", capture_output=True,
    )
    if completed.returncode:
        raise SystemExit(
            "FAIL committed-HEAD checkout\n"
            + completed.stdout[-5000:] + "\n" + completed.stderr[-5000:]
        )
    return completed


def git(*args: str) -> str:
    # Preserve the leading status column used by ``git status --porcelain``.
    # A generic ``strip()`` turns `` M results/...`` into ``M results/...``
    # and makes the fixed-width parser below drop the first path character.
    return run(["git", *args], cwd=ROOT).stdout.rstrip("\r\n")


def source_changes() -> list[str]:
    rows = git("status", "--porcelain=v1", "--untracked-files=all").splitlines()
    changed: list[str] = []
    for row in rows:
        rel = row[3:].replace("\\", "/") if len(row) >= 4 else row
        if " -> " in rel:
            rel = rel.split(" -> ", 1)[1]
        if rel not in EVIDENCE_PATHS:
            changed.append(rel)
    return changed


def safe_extract(archive: Path, target: Path) -> None:
    with tarfile.open(archive, "r") as handle:
        for member in handle.getmembers():
            pure = PurePosixPath(member.name)
            if pure.is_absolute() or ".." in pure.parts or member.issym() or member.islnk():
                raise SystemExit(f"FAIL unsafe Git archive member: {member.name}")
        handle.extractall(target)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--profile", choices=("manifest", "core", "full"), default="core")
    parser.add_argument("--write-result", action="store_true")
    args = parser.parse_args()

    changes = source_changes()
    if changes:
        raise SystemExit(
            "FAIL committed-HEAD checkout: source changes outside evidence paths: "
            + ", ".join(changes[:20])
        )

    source_commit = git("rev-parse", "HEAD")
    source_tree = git("rev-parse", "HEAD^{tree}")
    tracked = [row for row in git("ls-tree", "-r", "--name-only", "HEAD").splitlines() if row]

    with tempfile.TemporaryDirectory(prefix="root_magic_head_checkout_") as raw:
        temp = Path(raw)
        archive = temp / "head.tar"
        target = temp / "package"
        target.mkdir()
        archive_run = subprocess.run(
            ["git", "archive", "--format=tar", "--output", str(archive), "HEAD"],
            cwd=ROOT, capture_output=True,
        )
        if archive_run.returncode:
            raise SystemExit("FAIL git archive HEAD: " + archive_run.stderr.decode(errors="replace"))
        archive_sha256 = hashlib.sha256(archive.read_bytes()).hexdigest()
        safe_extract(archive, target)

        clean_env = os.environ.copy()
        clean_env["PYTHONUTF8"] = "1"
        clean_env.pop("PYTHONPATH", None)
        if sys.flags.optimize:
            clean_env["PYTHONOPTIMIZE"] = str(sys.flags.optimize)
        else:
            clean_env.pop("PYTHONOPTIMIZE", None)

        # The closed-tree checker requires a Git index. It is built only from
        # bytes already exported from HEAD.
        run(["git", "init", "--quiet"], cwd=target, env=clean_env)
        run(["git", "add", "--all", "--force"], cwd=target, env=clean_env)
        command = [
            sys.executable, "-X", "utf8", "-B", "scripts/verify.py",
            "--profile", args.profile,
        ]
        completed = run(command, cwd=target, env=clean_env)
        expected = (
            "PASS public package manifest profile" if args.profile == "manifest" else
            "PASS_ROOT_MAGIC_ARRAYS_PUBLIC_PACKAGE"
        )
        if expected not in completed.stdout:
            raise SystemExit("FAIL committed-HEAD checkout: missing success marker")

    payload = {
        "schema": "root_magic_arrays_committed_head_checkout_v2",
        "pass": True,
        "profile": args.profile,
        "source_commit": source_commit,
        "source_tree": source_tree,
        "source_worktree_clean_except_evidence": True,
        "tracked_file_count": len(tracked),
        "archive_sha256": archive_sha256,
        "manifest_sha256": hashlib.sha256((ROOT / "MANIFEST_SHA256.txt").read_bytes()).hexdigest(),
        "replay_command": f"python -X utf8 -B scripts/verify.py --profile {args.profile}",
        "success_marker": expected,
    }
    if args.write_result:
        RESULT.parent.mkdir(parents=True, exist_ok=True)
        RESULT.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"PASS committed-HEAD checkout: commit={source_commit[:12]}, "
        f"tree={source_tree[:12]}, files={len(tracked)}, profile={args.profile}"
    )


if __name__ == "__main__":
    main()
