"""Record explicit operator attestations for PDF build identity and visual QA."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

from pypdf import PdfReader


ROOT = Path(__file__).resolve().parents[1]
PDF = ROOT / "paper" / "Root_Magic_Arrays.pdf"
LOG = ROOT / "paper" / "Root_Magic_Arrays.log"
OUTPUT = ROOT / "results" / "pdf_build_qa.json"
FORBIDDEN_LOG = (
    r"undefined citations?",
    r"undefined references?",
    r"Citation .* undefined",
    r"Reference .* undefined",
    r"Overfull \\hbox",
    r"Rerun to get cross-references right",
    r"infinite glue",
)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_pages(spec: str) -> list[int]:
    pages: set[int] = set()
    for item in spec.split(","):
        item = item.strip()
        if not item:
            continue
        if "-" in item:
            left, right = item.split("-", 1)
            pages.update(range(int(left), int(right) + 1))
        else:
            pages.add(int(item))
    return sorted(pages)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--first-sha256", required=True)
    parser.add_argument("--second-sha256", required=True)
    parser.add_argument("--visual-pages", required=True)
    parser.add_argument("--visual-reviewer", required=True)
    parser.add_argument("--tex-toolchain", required=True)
    parser.add_argument("--attest-consecutive-builds", action="store_true")
    parser.add_argument("--attest-complete-visual-review", action="store_true")
    args = parser.parse_args()

    if not args.attest_consecutive_builds:
        raise SystemExit("FAIL missing explicit consecutive-build operator attestation")
    if not args.attest_complete_visual_review:
        raise SystemExit("FAIL missing explicit complete-visual-review operator attestation")

    observed = digest(PDF)
    if args.first_sha256.lower() != args.second_sha256.lower() or observed != args.first_sha256.lower():
        raise SystemExit("FAIL PDF consecutive-build hashes are not identical/current")
    reader = PdfReader(PDF)
    pages = len(reader.pages)
    visual_pages = parse_pages(args.visual_pages)
    if visual_pages != list(range(1, pages + 1)):
        raise SystemExit("FAIL visual-QA page coverage is not complete")
    if not LOG.is_file():
        raise SystemExit("FAIL LaTeX log is missing")
    log = LOG.read_text(encoding="utf-8", errors="replace")
    hits = [pattern for pattern in FORBIDDEN_LOG if re.search(pattern, log, re.IGNORECASE)]
    if hits:
        raise SystemExit("FAIL LaTeX log gate: " + ", ".join(hits))

    payload = {
        "schema": "root_magic_arrays_pdf_build_qa_v2",
        "pass": True,
        "pdf": {
            "path": "paper/Root_Magic_Arrays.pdf",
            "sha256": observed,
            "bytes": PDF.stat().st_size,
            "pages": pages,
            "metadata_title": str(reader.metadata.title),
        },
        "deterministic_build": {
            "pass": True,
            "evidence_type": "operator_attestation_of_two_consecutive_builds",
            "first_sha256": args.first_sha256.lower(),
            "second_sha256": args.second_sha256.lower(),
            "tex_toolchain": args.tex_toolchain,
            "log_gate_pass": True,
        },
        "visual_qa": {
            "pass": True,
            "evidence_type": "operator_attestation_after_rendering_every_page",
            "reviewer": args.visual_reviewer,
            "method": "150-dpi render of every page; contact sheets plus targeted page inspection",
            "pages_checked": visual_pages,
        },
    }
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"PASS operator-attested PDF build/QA receipt: {pages} pages, {observed}")


if __name__ == "__main__":
    main()
