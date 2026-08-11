"""Fail-closed checker for the portable public-package source manifest."""

from __future__ import annotations

import argparse
import hashlib
import subprocess
from pathlib import Path, PurePosixPath

from build_manifest import ROOT, MANIFEST, EXACT_EXCLUSIONS, excluded


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def load_manifest() -> dict[str, str]:
    if not MANIFEST.is_file():
        raise RuntimeError("MANIFEST_SHA256.txt is missing")
    entries: dict[str, str] = {}
    for number, line in enumerate(MANIFEST.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        try:
            digest, rel = line.split(maxsplit=1)
        except ValueError as exc:
            raise RuntimeError(f"invalid manifest line {number}") from exc
        rel = rel.strip().replace("\\", "/")
        pure = PurePosixPath(rel)
        if pure.is_absolute() or ".." in pure.parts or rel.startswith("/"):
            raise RuntimeError(f"unsafe manifest path: {rel}")
        if rel in entries:
            raise RuntimeError(f"duplicate manifest path: {rel}")
        if len(digest) != 64 or any(ch not in "0123456789abcdef" for ch in digest.lower()):
            raise RuntimeError(f"invalid SHA-256 on line {number}")
        entries[rel] = digest.lower()
    if not entries:
        raise RuntimeError("empty manifest")
    return entries


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--closed-tree", action="store_true")
    args = parser.parse_args()

    entries = load_manifest()
    failures = []
    for rel, expected in entries.items():
        path = ROOT / rel
        if not path.is_file():
            failures.append(f"missing: {rel}")
            continue
        if path.is_symlink() or ROOT not in path.resolve().parents:
            failures.append(f"unsafe path: {rel}")
            continue
        observed = sha256(path)
        if observed != expected:
            failures.append(f"digest mismatch: {rel}")

    if args.closed_tree:
        observed = set()
        for path in ROOT.rglob("*"):
            if path.is_dir():
                continue
            rel = path.relative_to(ROOT).as_posix()
            if excluded(rel, path):
                continue
            observed.add(rel)
        extra = observed - set(entries)
        missing = set(entries) - observed
        failures.extend(f"unmanifested: {rel}" for rel in sorted(extra))
        failures.extend(f"manifest-only missing: {rel}" for rel in sorted(missing))
        tracked = {
            line.strip().replace("\\", "/")
            for line in subprocess.run(
                ["git", "ls-files"], cwd=ROOT, check=True, capture_output=True,
                text=True, encoding="utf-8",
            ).stdout.splitlines()
            if line.strip()
        }
        unexpected_tracked = tracked - set(entries) - EXACT_EXCLUSIONS
        failures.extend(
            f"tracked outside manifest/attestation boundary: {rel}"
            for rel in sorted(unexpected_tracked)
        )

    if failures:
        raise SystemExit("FAIL manifest\n" + "\n".join(failures[:30]))
    print(f"PASS manifest: {len(entries)} entries")


if __name__ == "__main__":
    main()
