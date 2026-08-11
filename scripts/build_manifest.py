"""Build the portable source allowlist for the public package."""

from __future__ import annotations

import hashlib
import os
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "MANIFEST_SHA256.txt"
EXACT_EXCLUSIONS = {
    "MANIFEST_SHA256.txt",
    "CANDIDATE_ATTESTATION.json",
    "paper/Root_Magic_Arrays.pdf",
    "results/public_package_verification.json",
    "results/git_checkout_verification.json",
    "results/pdf_build_qa.json",
    "results/e21_clean_checkout_replay.json",
    "results/manuscript_verification.json",
    "reviews/EXTERNAL_RELEASE_REVIEW.json",
    "reviews/R11B_REMEDIATION.json",
    "reviews/R12_EXTERNAL_REVIEW.json",
    "reviews/OWNER_PUBLICATION_DECISION.json",
}
EXCLUDED_PREFIXES = (
    ".git/",
    ".deps/",
    ".s9a_solver/",
    ".venv/",
    ".pytest_cache/",
    "__pycache__/",
    "tmp/",
)
EXCLUDED_SUFFIXES = {
    ".aux", ".bbl", ".blg", ".fdb_latexmk", ".fls", ".log", ".out",
    ".pyc", ".toc",
}


def excluded(rel: str, path: Path) -> bool:
    if rel in EXACT_EXCLUSIONS:
        return True
    if any(rel.startswith(prefix) for prefix in EXCLUDED_PREFIXES):
        return True
    if path.suffix.lower() in EXCLUDED_SUFFIXES:
        return True
    return False


def main() -> None:
    candidates = []
    for path in sorted(ROOT.rglob("*")):
        if path.is_dir():
            continue
        rel = path.relative_to(ROOT).as_posix()
        if excluded(rel, path):
            continue
        if path.is_symlink():
            raise RuntimeError(f"symlink is not permitted: {rel}")
        candidates.append((path, rel))

    rows = []
    with tempfile.TemporaryDirectory(prefix="root_magic_manifest_index_") as raw:
        env = os.environ.copy()
        env["GIT_INDEX_FILE"] = str(Path(raw) / "index")
        subprocess.run(
            ["git", "read-tree", "--empty"], cwd=ROOT, env=env,
            check=True, capture_output=True,
        )
        subprocess.run(
            ["git", "add", "--all"], cwd=ROOT, env=env,
            check=True, capture_output=True,
        )
        for path, rel in candidates:
            materialized = subprocess.run(
                ["git", "show", f":{rel}"], cwd=ROOT, env=env,
                check=True, capture_output=True,
            ).stdout
            working = path.read_bytes()
            if materialized != working:
                raise SystemExit(
                    "FAIL manifest build: Git would rewrite " + rel
                    + "; normalize the working-tree bytes first"
                )
            rows.append(f"{hashlib.sha256(materialized).hexdigest()}  {rel}")
    MANIFEST.write_text("\n".join(rows) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS Git-materialized manifest built: {len(rows)} entries")


if __name__ == "__main__":
    main()
