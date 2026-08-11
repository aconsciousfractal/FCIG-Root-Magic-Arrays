"""Build a fail-closed package attestation from structured JSON receipts."""

from __future__ import annotations

import hashlib
import json
import platform
import subprocess
import sys
from datetime import date
from pathlib import Path
from typing import Any

from pypdf import PdfReader

from verify import CORE


ROOT = Path(__file__).resolve().parents[1]
STATUS_AWAITING_REVIEW = "UNTAGGED_RELEASE_CANDIDATE_AWAITING_EXTERNAL_REVIEW"
STATUS_REVIEWED = "EXTERNAL_REVIEW_PASSED_AWAITING_OWNER_RELEASE"
STATUS_PUBLISHED = "PUBLISHED_REPOSITORY_OWNER_REVIEW_CLOSED"
CANONICAL_REPOSITORY_URL = (
    "https://github.com/aconsciousfractal/FCIG-Root-Magic-Arrays"
)
EVIDENCE_ONLY_PATHS = {
    "CANDIDATE_ATTESTATION.json",
    "results/public_package_verification.json",
    "results/git_checkout_verification.json",
    "results/pdf_build_qa.json",
    "results/manuscript_verification.json",
    "reviews/EXTERNAL_RELEASE_REVIEW.json",
    "reviews/R11B_REMEDIATION.json",
    "reviews/R12_EXTERNAL_REVIEW.json",
    "reviews/OWNER_PUBLICATION_DECISION.json",
}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def record(rel: str) -> dict[str, object]:
    path = ROOT / rel
    return {"path": rel, "bytes": path.stat().st_size, "sha256": sha256(path)}


def load_json(rel: str) -> dict[str, Any] | None:
    path = ROOT / rel
    if not path.is_file():
        return None
    value = json.loads(path.read_text(encoding="utf-8"))
    return value if isinstance(value, dict) else None


def git(*args: str) -> str:
    return subprocess.run(
        ["git", *args], cwd=ROOT, check=True, capture_output=True,
        text=True, encoding="utf-8",
    ).stdout.strip()


def resolve_content_identity() -> tuple[str, str]:
    """Peel evidence-only commits so the builder is rerunnable after freeze."""
    candidate = git("rev-parse", "HEAD")
    while True:
        row = git("rev-list", "--parents", "-n", "1", candidate).split()
        if len(row) != 2:
            break
        parent = row[1]
        changed = {
            item.replace("\\", "/") for item in
            git("diff", "--name-only", parent, candidate).splitlines() if item
        }
        if not changed <= EVIDENCE_ONLY_PATHS:
            break
        candidate = parent
    return candidate, git("rev-parse", f"{candidate}^{{tree}}")


def status_for_gates(gates: dict[str, bool]) -> str:
    if gates.get("owner_publication_decision") is True:
        return STATUS_PUBLISHED
    if gates.get("external_review_receipt_declares_pass") is True:
        return STATUS_REVIEWED
    return STATUS_AWAITING_REVIEW


def evaluate_gates(content_commit: str, content_tree: str) -> dict[str, bool]:
    manifest_path = ROOT / "MANIFEST_SHA256.txt"
    manifest_sha = sha256(manifest_path) if manifest_path.is_file() else None
    manifest_check = subprocess.run(
        [sys.executable, "-X", "utf8", "-B", "scripts/check_manifest.py", "--closed-tree"],
        cwd=ROOT, capture_output=True, text=True,
    )

    core = load_json("results/public_package_verification.json") or {}
    core_commands = core.get("commands", [])
    expected_core_commands = [
        "python -X utf8 -B scripts/check_manifest.py --closed-tree",
        "python -X utf8 -B scripts/verify_manuscript.py",
        *[f"python -X utf8 -B scripts/{script}" for script in CORE],
    ]
    core_ok = (
        core.get("schema") == "root_magic_arrays_public_package_verification_v1"
        and core.get("profile") == "core"
        and core.get("pass") is True
        and core.get("source_commit") == content_commit
        and core.get("source_tree") == content_tree
        and core.get("manifest_sha256") == manifest_sha
        and isinstance(core_commands, list)
        and [item.get("command") for item in core_commands if isinstance(item, dict)]
        == expected_core_commands
        and all(isinstance(item, dict) and item.get("returncode") == 0 for item in core_commands)
    )

    checkout = load_json("results/git_checkout_verification.json") or {}
    tracked_count = len([row for row in git("ls-tree", "-r", "--name-only", content_commit).splitlines() if row])
    checkout_ok = (
        checkout.get("schema") == "root_magic_arrays_committed_head_checkout_v2"
        and checkout.get("profile") == "core"
        and checkout.get("pass") is True
        and checkout.get("source_commit") == content_commit
        and checkout.get("source_tree") == content_tree
        and checkout.get("source_worktree_clean_except_evidence") is True
        and checkout.get("tracked_file_count") == tracked_count
        and checkout.get("manifest_sha256") == manifest_sha
        and checkout.get("replay_command") == "python -X utf8 -B scripts/verify.py --profile core"
        and checkout.get("success_marker") == "PASS_ROOT_MAGIC_ARRAYS_PUBLIC_PACKAGE"
        and isinstance(checkout.get("archive_sha256"), str)
        and len(checkout["archive_sha256"]) == 64
    )

    pdf_qa = load_json("results/pdf_build_qa.json") or {}
    pdf_path = ROOT / "paper" / "Root_Magic_Arrays.pdf"
    pdf_sha = sha256(pdf_path) if pdf_path.is_file() else None
    pdf_pages = len(PdfReader(pdf_path).pages) if pdf_path.is_file() else 0
    pdf_item = pdf_qa.get("pdf", {}) if isinstance(pdf_qa.get("pdf"), dict) else {}
    deterministic = pdf_qa.get("deterministic_build", {}) if isinstance(pdf_qa.get("deterministic_build"), dict) else {}
    visual = pdf_qa.get("visual_qa", {}) if isinstance(pdf_qa.get("visual_qa"), dict) else {}
    deterministic_ok = (
        pdf_qa.get("schema") == "root_magic_arrays_pdf_build_qa_v2"
        and pdf_qa.get("pass") is True
        and pdf_item.get("sha256") == pdf_sha
        and pdf_item.get("pages") == pdf_pages
        and deterministic.get("pass") is True
        and deterministic.get("first_sha256") == pdf_sha
        and deterministic.get("second_sha256") == pdf_sha
        and deterministic.get("log_gate_pass") is True
        and deterministic.get("evidence_type") == "operator_attestation_of_two_consecutive_builds"
    )
    visual_ok = (
        deterministic_ok
        and visual.get("pass") is True
        and visual.get("pages_checked") == list(range(1, pdf_pages + 1))
        and bool(visual.get("reviewer"))
        and visual.get("evidence_type") == "operator_attestation_after_rendering_every_page"
    )

    release_review = load_json("reviews/EXTERNAL_RELEASE_REVIEW.json") or {}
    reviewed = release_review.get("reviewed", {}) if isinstance(release_review.get("reviewed"), dict) else {}
    reviewer = release_review.get("reviewer", {}) if isinstance(release_review.get("reviewer"), dict) else {}
    external_ok = False
    reviewed_commit = reviewed.get("commit")
    reviewed_tree = reviewed.get("tree")
    report_hash = release_review.get("source_report_sha256")
    review_shape_ok = (
        release_review.get("schema") == "root_magic_arrays_external_review_v1"
        and release_review.get("verdict") == "PASS"
        and release_review.get("mathematics_verdict")
        in {"PASS", "PASS_WITH_DECLARED_COMPUTATIONAL_LIMITS"}
        and isinstance(reviewed_commit, str)
        and len(reviewed_commit) == 40
        and all(ch in "0123456789abcdef" for ch in reviewed_commit.lower())
        and isinstance(reviewed_tree, str)
        and reviewer.get("independent_of_package_builder") is True
        and bool(reviewer.get("identity"))
        and isinstance(release_review.get("findings"), list)
        and isinstance(report_hash, str)
        and len(report_hash) == 64
        and all(ch in "0123456789abcdef" for ch in report_hash.lower())
    )
    if review_shape_ok:
        is_content_ancestor = subprocess.run(
            ["git", "merge-base", "--is-ancestor", content_commit, reviewed_commit],
            cwd=ROOT, capture_output=True,
        ).returncode == 0
        is_reviewed_ancestor = subprocess.run(
            ["git", "merge-base", "--is-ancestor", reviewed_commit, "HEAD"],
            cwd=ROOT, capture_output=True,
        ).returncode == 0
        if is_content_ancestor and is_reviewed_ancestor:
            reviewed_changes = {
                row.replace("\\", "/") for row in
                git("diff", "--name-only", content_commit, reviewed_commit).splitlines() if row
            }
            reviewed_count = len([
                row for row in git("ls-tree", "-r", "--name-only", reviewed_commit).splitlines() if row
            ])
            mandatory_evidence = {
                "CANDIDATE_ATTESTATION.json",
                "results/public_package_verification.json",
                "results/git_checkout_verification.json",
                "results/pdf_build_qa.json",
            }
            reviewed_paths = set(git("ls-tree", "-r", "--name-only", reviewed_commit).splitlines())
            external_ok = (
                reviewed_commit != content_commit
                and git("rev-parse", f"{reviewed_commit}^{{tree}}") == reviewed_tree
                and reviewed_changes <= EVIDENCE_ONLY_PATHS
                and mandatory_evidence <= reviewed_paths
                and reviewed.get("tracked_file_count") == reviewed_count
                and reviewed.get("pdf_sha256") == pdf_sha
            )

    roots = [
        row for row in git(
            "rev-list", "--max-parents=0", content_commit
        ).splitlines() if row
    ]
    merge_commits = [
        row for row in git("rev-list", "--merges", content_commit).splitlines()
        if row
    ]
    linear_history = len(roots) == 1 and not merge_commits

    owner_record = load_json("reviews/OWNER_PUBLICATION_DECISION.json") or {}
    publication = (
        owner_record.get("publication", {})
        if isinstance(owner_record.get("publication"), dict) else {}
    )
    finalization = (
        owner_record.get("finalization", {})
        if isinstance(owner_record.get("finalization"), dict) else {}
    )
    initial_commit = publication.get("initial_published_commit")
    initial_tree = publication.get("initial_published_tree")
    initial_is_ancestor = False
    if isinstance(initial_commit, str) and len(initial_commit) == 40:
        initial_is_ancestor = subprocess.run(
            ["git", "merge-base", "--is-ancestor", initial_commit, content_commit],
            cwd=ROOT, capture_output=True,
        ).returncode == 0
    owner_ok = (
        owner_record.get("schema")
        == "root_magic_arrays_owner_publication_decision_v1"
        and owner_record.get("decision")
        == "PUBLISH_REPOSITORY_AND_CLOSE_EXTERNAL_REVIEW_GATE"
        and owner_record.get("owner_authorized") is True
        and owner_record.get("external_review_required") is False
        and owner_record.get("external_pass_claimed") is False
        and publication.get("repository_url") == CANONICAL_REPOSITORY_URL
        and publication.get("repository_public") is True
        and publication.get("verified_remote_main") == initial_commit
        and publication.get("pdf_sha256") == pdf_sha
        and isinstance(initial_tree, str)
        and initial_is_ancestor
        and git("rev-parse", f"{initial_commit}^{{tree}}") == initial_tree
        and finalization.get("content_commit") == content_commit
        and finalization.get("content_tree") == content_tree
        and finalization.get("fast_forward_required") is True
    )
    return {
        "single_root_linear_history": linear_history,
        "source_manifest_closed_tree": manifest_check.returncode == 0,
        "public_core_replay": core_ok,
        "committed_head_core_replay": checkout_ok,
        "operator_attested_two_build_pdf_identity": deterministic_ok,
        "operator_attested_all_page_visual_qa": visual_ok,
        "owner_publication_decision": owner_ok,
        "external_review_receipt_declares_pass": external_ok,
    }


def main() -> None:
    content_commit, content_tree = resolve_content_identity()
    manifest = record("MANIFEST_SHA256.txt")
    manifest["entries"] = len((ROOT / "MANIFEST_SHA256.txt").read_text(encoding="utf-8").splitlines())
    pdf = record("paper/Root_Magic_Arrays.pdf")
    pdf["pages"] = len(PdfReader(ROOT / "paper/Root_Magic_Arrays.pdf").pages)
    artifacts: dict[str, object] = {
        "source_manifest": manifest,
        "paper_pdf": pdf,
        "core_replay": record("results/public_package_verification.json"),
        "git_checkout_replay": record("results/git_checkout_verification.json"),
        "pdf_build_qa": record("results/pdf_build_qa.json"),
        "r11b_hold_review": record("reviews/R11B_EXTERNAL_REVIEW.json"),
        "r11b_remediation": record("reviews/R11B_REMEDIATION.json"),
        "r12_hold_review": record("reviews/R12_EXTERNAL_REVIEW.json"),
        "owner_publication_decision": record(
            "reviews/OWNER_PUBLICATION_DECISION.json"
        ),
        "external_release_review": (
            record("reviews/EXTERNAL_RELEASE_REVIEW.json")
            if (ROOT / "reviews" / "EXTERNAL_RELEASE_REVIEW.json").is_file()
            else None
        ),
    }
    gates = evaluate_gates(content_commit, content_tree)
    required_now = tuple(
        name for name in gates
        if name != "external_review_receipt_declares_pass"
    )
    if not all(gates[name] for name in required_now):
        failed = [name for name in required_now if not gates[name]]
        raise SystemExit("FAIL candidate evidence gates: " + ", ".join(failed))
    payload = {
        "schema": "root_magic_arrays_release_candidate_attestation_v5",
        "status": status_for_gates(gates),
        "version": "1.0.0",
        "verification_date": date.today().isoformat(),
        "content_commit": content_commit,
        "content_tree": content_tree,
        "artifacts": artifacts,
        "gates": gates,
        "toolchain": {
            "python": platform.python_version(),
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
        },
        "notes": [
            "The repository has one linear history rooted at the curated mathematical content; later content and evidence commits are distinguished by the evidence-only allowlist.",
            "The E21-based upper bound is conditional; no content-tree all-leaf replay or DRAT/LRAT proof log is claimed.",
            "A review receipt declares a verdict but is not cryptographically signed; reviewer identity and independence are validated out of band.",
            "The owner published the repository and closed the requirement for another external review; no external PASS receipt is claimed."
        ],
    }
    (ROOT / "CANDIDATE_ATTESTATION.json").write_text(
        json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print("PASS candidate attestation built from structured receipts")


if __name__ == "__main__":
    main()
