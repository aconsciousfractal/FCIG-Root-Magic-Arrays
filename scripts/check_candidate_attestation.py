"""Check the package attestation and its evidence-only carrier."""

from __future__ import annotations

import json

from build_candidate_attestation import (
    EVIDENCE_ONLY_PATHS,
    ROOT,
    evaluate_gates,
    git,
    sha256,
    status_for_gates,
)


EXPECTED_ARTIFACT_PATHS = {
    "source_manifest": "MANIFEST_SHA256.txt",
    "paper_pdf": "paper/Root_Magic_Arrays.pdf",
    "core_replay": "results/public_package_verification.json",
    "git_checkout_replay": "results/git_checkout_verification.json",
    "pdf_build_qa": "results/pdf_build_qa.json",
    "r11b_hold_review": "reviews/R11B_EXTERNAL_REVIEW.json",
    "r11b_remediation": "reviews/R11B_REMEDIATION.json",
    "r12_hold_review": "reviews/R12_EXTERNAL_REVIEW.json",
    "owner_publication_decision": "reviews/OWNER_PUBLICATION_DECISION.json",
    "external_release_review": "reviews/EXTERNAL_RELEASE_REVIEW.json",
}


def main() -> None:
    payload = json.loads((ROOT / "CANDIDATE_ATTESTATION.json").read_text(encoding="utf-8"))
    failures: list[str] = []
    if payload.get("schema") != "root_magic_arrays_release_candidate_attestation_v5":
        failures.append("unexpected attestation schema")
    content_commit = payload.get("content_commit")
    content_tree = payload.get("content_tree")
    if not isinstance(content_commit, str) or not isinstance(content_tree, str):
        raise SystemExit("FAIL candidate attestation: missing content identity")
    if git("rev-parse", f"{content_commit}^{{tree}}") != content_tree:
        failures.append("content commit/tree mismatch")

    head = git("rev-parse", "HEAD")
    if head != content_commit:
        changed = {
            row.replace("\\", "/") for row in
            git("diff", "--name-only", content_commit, "HEAD").splitlines() if row
        }
        if not changed or not changed <= EVIDENCE_ONLY_PATHS:
            failures.append("post-content commits modify non-evidence paths")

    artifacts = payload.get("artifacts", {})
    if not isinstance(artifacts, dict) or set(artifacts) != set(EXPECTED_ARTIFACT_PATHS):
        failures.append("unexpected artifact key set")
        artifacts = artifacts if isinstance(artifacts, dict) else {}
    for name, item in artifacts.items():
        if item is None:
            if name != "external_release_review":
                failures.append(f"mandatory artifact is null: {name}")
            continue
        if not isinstance(item, dict) or item.get("path") != EXPECTED_ARTIFACT_PATHS.get(name):
            failures.append(f"unexpected artifact record: {name}")
            continue
        path = ROOT / item["path"]
        if not path.is_file():
            failures.append(f"missing artifact: {item['path']}")
            continue
        if path.stat().st_size != item.get("bytes") or sha256(path) != item.get("sha256"):
            failures.append(f"artifact drift: {item['path']}")

    observed_gates = evaluate_gates(content_commit, content_tree)
    if payload.get("status") != status_for_gates(observed_gates):
        failures.append("unexpected candidate status")
    if payload.get("gates") != observed_gates:
        failures.append("structured evidence gate drift")
    if failures:
        raise SystemExit("FAIL candidate attestation\n" + "\n".join(failures))
    print("PASS candidate attestation and structured evidence gates")


if __name__ == "__main__":
    main()
