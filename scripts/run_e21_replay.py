"""Regenerate the complete E21 dual-solver certificate in an isolated copy."""

from __future__ import annotations

import argparse
import concurrent.futures
import copy
import hashlib
import io
import json
import os
import platform
import subprocess
import sys
import tarfile
import tempfile
import time
from importlib import metadata
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
RESULT = ROOT / "results" / "e21_clean_checkout_replay.json"
PRIMARY = "P46_E21_S9A_D4_AT_MOST_ONE_FULL_CERTIFICATE.json"
VERIFY = "P46_E21_S9A_D4_AT_MOST_ONE_FULL_CERTIFICATE_INDEPENDENT_VERIFY.json"
LOCK = ROOT / "environment" / "P46_S9A_SAT_RUNTIME_LOCK.json"
SUPPORT_FILES = (
    "scripts/p46_e05_d4_complete.py",
    "scripts/p46_e08_d4_restricted.py",
    "scripts/p46_e21_s9a_d4_at_most_one_full_certificate.py",
    "scripts/p46_e21_s9a_d4_at_most_one_full_certificate_verify.py",
    f"reports/{PRIMARY}",
    f"reports/{VERIFY}",
)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_text(*args: str) -> str:
    return subprocess.run(
        ["git", *args], cwd=ROOT, check=True, capture_output=True, text=True,
        encoding="utf-8",
    ).stdout.strip()


def materialize_clean_head(target: Path) -> tuple[str, str]:
    dirty = git_text("status", "--porcelain", "--untracked-files=all")
    if dirty:
        raise SystemExit("FAIL E21 replay requires a clean committed worktree")
    commit = git_text("rev-parse", "HEAD")
    tree = git_text("rev-parse", "HEAD^{tree}")
    archive = subprocess.run(
        ["git", "archive", "--format=tar", "HEAD"], cwd=ROOT,
        check=True, capture_output=True,
    ).stdout
    target.mkdir(parents=True)
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as handle:
        handle.extractall(target, filter="data")
    return commit, tree


def run_one(
    root: Path, args: list[str], env: dict[str, str], timeout: int = 14400
) -> dict[str, object]:
    start = time.monotonic()
    completed = subprocess.run(
        [sys.executable, "-X", "utf8", "-B", *args], cwd=root,
        text=True, encoding="utf-8", errors="replace", capture_output=True,
        timeout=timeout, env=env,
    )
    record = {
        "args": ["python", *args],
        "returncode": completed.returncode,
        "elapsed_ms": int((time.monotonic() - start) * 1000),
        "stdout_tail": completed.stdout[-1000:],
        "stderr_tail": completed.stderr[-1000:],
    }
    if completed.returncode:
        raise RuntimeError(json.dumps(record, indent=2))
    return record


def primary_summary(payload: dict[str, object]) -> dict[str, object]:
    results = payload["results"]
    assert isinstance(results, dict)
    return {
        "decision": payload["decision"],
        "pass": payload["pass"],
        "checks": payload["checks"],
        "profile_count": results["profile_count"],
        "leaf_count": results["leaf_count"],
        "leaf_depth_histogram": results["leaf_depth_histogram"],
        "profile_catalog": results["profile_catalog"],
    }


def verify_summary(payload: dict[str, object]) -> dict[str, object]:
    results = payload["results"]
    assert isinstance(results, dict)
    return {
        "decision": payload["decision"],
        "pass": payload["pass"],
        "checks": payload["checks"],
        "mutation_checks": payload["mutation_checks"],
        "profile_count": results["profile_count"],
        "leaf_count": results["leaf_count"],
        "profile_records": [
            {
                key: value
                for key, value in record.items()
                if key not in {"build_s", "leaf_records_sha256"}
            }
            for record in results["profile_records"]
        ],
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--projection-self-test", action="store_true")
    args = parser.parse_args()

    lock = json.loads(LOCK.read_text(encoding="utf-8"))
    local_runtime = ROOT / ".s9a_solver"
    if local_runtime.is_dir():
        sys.path.insert(0, str(local_runtime))
    try:
        import pysat  # type: ignore
    except ImportError as exc:
        raise SystemExit(
            "python-sat is required; install environment/requirements-s9a-lock.txt "
            "into .s9a_solver as documented in REPRODUCE.md"
        ) from exc

    expected_python = lock["python"]["version"]
    expected_pysat = next(item["version"] for item in lock["packages"] if item["name"] == "python-sat")
    observed_pysat = getattr(pysat, "__version__", "unknown")
    if platform.python_implementation() != lock["python"]["implementation"]:
        raise SystemExit("FAIL E21 runtime implementation drift")
    if platform.python_version() != expected_python:
        raise SystemExit(
            f"FAIL E21 Python drift: expected {expected_python}, observed {platform.python_version()}"
        )
    if observed_pysat != expected_pysat:
        raise SystemExit(
            f"FAIL E21 python-sat drift: expected {expected_pysat}, observed {observed_pysat}"
        )
    for package in lock["packages"]:
        try:
            observed = metadata.version(package["name"])
        except metadata.PackageNotFoundError as exc:
            raise SystemExit(f"FAIL E21 package missing: {package['name']}") from exc
        if observed != package["version"]:
            raise SystemExit(
                f"FAIL E21 package drift for {package['name']}: "
                f"expected {package['version']}, observed {observed}"
            )

    reference_primary = json.loads((ROOT / "reports" / PRIMARY).read_text(encoding="utf-8"))
    reference_verify = json.loads((ROOT / "reports" / VERIFY).read_text(encoding="utf-8"))
    if args.projection_self_test:
        timing_mutation = copy.deepcopy(reference_verify)
        timing_mutation["results"]["profile_records"][0]["build_s"] += 1.0
        timing_mutation["results"]["profile_records"][0]["leaf_records_sha256"] = "0" * 64
        if verify_summary(timing_mutation) != verify_summary(reference_verify):
            raise SystemExit("FAIL scientific projection retains nondeterministic timing data")
        scientific_mutation = copy.deepcopy(reference_verify)
        scientific_mutation["results"]["profile_records"][0]["leaf_count"] += 1
        if verify_summary(scientific_mutation) == verify_summary(reference_verify):
            raise SystemExit("FAIL scientific projection ignores a substantive mutation")
        print("PASS_E21_STABLE_PROJECTION_SELF_TEST")
        return

    child_env = os.environ.copy()
    search_paths: list[str] = []
    if local_runtime.is_dir():
        search_paths.append(str(local_runtime.resolve()))
    for entry in child_env.get("PYTHONPATH", "").split(os.pathsep):
        if entry:
            path = Path(entry)
            search_paths.append(str((ROOT / path).resolve() if not path.is_absolute() else path))
    if search_paths:
        child_env["PYTHONPATH"] = os.pathsep.join(dict.fromkeys(search_paths))
    all_records: list[dict[str, object]] = []

    with tempfile.TemporaryDirectory(prefix="root_magic_e21_replay_") as raw:
        target = Path(raw) / "package"
        candidate_commit, candidate_tree = materialize_clean_head(target)
        # The distributed primary shards are the proof object.  A replay must
        # validate and merge that complete partition, not rediscover the same
        # adaptive search tree.  Fresh UNSAT solving is performed below for
        # every terminal cube by the independently encoded Glucose checker.
        all_records.append(run_one(
            target,
            ["scripts/p46_e21_s9a_d4_at_most_one_full_certificate.py", "--merge-shards", "6", "--write-receipt"],
            child_env,
            timeout=600,
        ))

        fresh_primary = json.loads((target / "reports" / PRIMARY).read_text(encoding="utf-8"))
        if primary_summary(fresh_primary) != primary_summary(reference_primary):
            raise SystemExit("FAIL E21 primary scientific summary drift")

        verify_jobs = [
            ["scripts/p46_e21_s9a_d4_at_most_one_full_certificate_verify.py", "--shard-count", "16", "--shard-index", str(index), "--shard-mode", "leaves", "--write-receipt"]
            for index in range(16)
        ]
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            all_records.extend(pool.map(lambda job: run_one(target, job, child_env), verify_jobs))
        all_records.append(run_one(target, ["scripts/p46_e21_s9a_d4_at_most_one_full_certificate_verify.py", "--merge-shards", "16", "--write-receipt"], child_env))

        fresh_verify = json.loads((target / "reports" / VERIFY).read_text(encoding="utf-8"))
        if verify_summary(fresh_verify) != verify_summary(reference_verify):
            raise SystemExit("FAIL E21 independent scientific summary drift")

    RESULT.parent.mkdir(parents=True, exist_ok=True)
    RESULT.write_text(json.dumps({
        "schema": "root_magic_arrays_e21_clean_replay_v2",
        "pass": True,
        "decision": "PASS_E21_COMPLETE_PARTITION_AND_INDEPENDENT_LEAF_REPLAY",
        "python": sys.version,
        "python_sat": observed_pysat,
        "candidate_commit": candidate_commit,
        "candidate_tree": candidate_tree,
        "manifest_sha256": sha256(ROOT / "MANIFEST_SHA256.txt"),
        "source_bindings": {rel: sha256(ROOT / rel) for rel in SUPPORT_FILES},
        "runtime_lock_sha256": sha256(LOCK),
        "primary_replay": {
            "mode": "validate_and_merge_distributed_adaptive_cube_partition",
            "fresh_primary_tree_discovery": False,
            "fresh_unsat_leaf_replay": False,
        },
        "independent_replay": {
            "mode": "fresh_independent_cnf_and_glucose_replay_of_every_terminal_leaf",
            "fresh_unsat_leaf_replay": True,
        },
        "primary": primary_summary(reference_primary),
        "independent": verify_summary(reference_verify),
        "commands": all_records,
    }, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("PASS_E21_COMPLETE_PARTITION_AND_INDEPENDENT_LEAF_REPLAY")


if __name__ == "__main__":
    main()
