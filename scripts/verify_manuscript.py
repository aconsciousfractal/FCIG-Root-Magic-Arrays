"""Fail-closed public manuscript and artifact-identity gate."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from pypdf import PdfReader


ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
PDF = PAPER / "Root_Magic_Arrays.pdf"
RESULT = ROOT / "results" / "manuscript_verification.json"

PINNED = {
    "reports/P46_E16_S8A_COISOMETRY_KERNEL_EVEN_NORMS.json": "217d74979f6fad918d9a2ea77f10297b9a876442d0fd1adaefe31dc8c2f17949",
    "reports/P46_E16_S8A_COISOMETRY_KERNEL_EVEN_NORMS_INDEPENDENT_VERIFY.json": "e80e26df85210ec2344eb1df12d79f5590d5afae617dee5cc1da1348afe02fce",
    "reports/P46_E17_S8B_B2_STRUCTURAL_MAXIMIZERS.json": "d06e8dcd3be9520cdbaba8e75cca4651d14361dd0cdb96495ded2bd6b6f85ad9",
    "reports/P46_E17_S8B_B2_STRUCTURAL_MAXIMIZERS_INDEPENDENT_VERIFY.json": "7d9c293330fa5be0edc2f571c0bfd2b83829eda23c66db2e3bb383213c4bfd43",
    "reports/P46_E18_S8C_D4_STRUCTURAL_ORBITS.json": "5cd46555310376ff17e11d21ec0b1f2f805931d9b488ef121c490523be41e46d",
    "reports/P46_E18_S8C_D4_STRUCTURAL_ORBITS_INDEPENDENT_VERIFY.json": "2502acbdbc51ba9e54850b84dac4993cd0ed313a4ca598e4c20466216c1be43e",
    "reports/P46_E19_S8D_I2_POSITIVE_ORBITS.json": "04386422c346ed7a6558388ae5e754c709f427557adac0755eadac75dafdb55e",
    "reports/P46_E19_S8D_I2_POSITIVE_ORBITS_INDEPENDENT_VERIFY.json": "9a6d5f44770f559a164fa48ded8dc65163f8a9376948e6813ad0a83e2ae27674",
    "reports/P46_E21_S9A_D4_AT_MOST_ONE_FULL_CERTIFICATE.json": "2483c37bb06f10cb65aa558949ad8ed3201f9124dcfe9d02d76948112b8ce483",
    "reports/P46_E21_S9A_D4_AT_MOST_ONE_FULL_CERTIFICATE_INDEPENDENT_VERIFY.json": "e8adc070124c785c99a44574854dadd9260735ce1b3a865b571f62c572e1fda7",
    "reports/P46_E22_S9B_D4_UNRESTRICTED_EXTREMALITY.json": "035a8746073288d271465a8786d4ec7c11c68720243253971c9cf1be95d8cd8b",
    "reports/P46_E22_S9B_D4_UNRESTRICTED_EXTREMALITY_INDEPENDENT_VERIFY.json": "9777baf1e981f5730870be0fa08c1b5a2d6af3e7d785258b5fd58ce2ac2b3fd4",
    "data/P46_S10C_B12_ROOT_MAGIC_FRAME.json": "65db32337a6f799d00c1602d3c5d2d929a5edbef5c07b1edde0bcc74d2fc40a6",
    "reports/P46_E28_S10C_B12_ROOT_MAGIC_FRAME.json": "164f1cc83478867a84dc10a4ba2b722228533bbebd99f71fc6bc6ad16227c262",
    "reports/P46_E28_S10C_B12_ROOT_MAGIC_FRAME_INDEPENDENT_VERIFY.json": "046b08586e0c05312686d53f36f2f9539d23ab0c46932499a28c2900155a0fe9",
    "data/P46_S10C_C12_ROOT_MAGIC_FRAME.json": "5699978464a1d1b09ffb99943ae527aeabfa0804fceb4e7970e187bed36616a7",
    "reports/P46_E29_S10C_C12_ROOT_MAGIC_FRAME.json": "369c78f5397f50636a9ac3ffe84c60c6671f8e3260ddf1f3334b7a329e48d1c0",
    "reports/P46_E29_S10C_C12_ROOT_MAGIC_FRAME_INDEPENDENT_VERIFY.json": "c266b828a2058dd6d1ae796840dd6651b184289e86e10727e8bbdd883c145fb3",
    "data/P46_S10C_D21_ROOT_MAGIC_FRAME.json": "faad9b4c065440a524ea8a559d1f6223a94fb891afeeb73c554ef464512b0ee9",
    "reports/P46_E31_S10C_D21_ROOT_MAGIC_FRAME.json": "8cd0835a3d3da9ae95c2407d2d3603c5bd8fc1732d8e9b6c5cbb248cc167e3a6",
    "reports/P46_E31_S10C_D21_ROOT_MAGIC_FRAME_INDEPENDENT_VERIFY.json": "b3796c66168ebb1e137c30fce38b76981ec79c5e0ed2f075943366eac118206a",
}


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    failures: list[str] = []
    tex_files = sorted(PAPER.rglob("*.tex"))
    combined = "\n".join(path.read_text(encoding="utf-8") for path in tex_files)
    forbidden = (
        "Private internal draft",
        "not for circulation",
        "present version is an internal manuscript",
        "present private draft",
    )
    for phrase in forbidden:
        if phrase.lower() in combined.lower():
            failures.append(f"forbidden manuscript phrase: {phrase}")

    labels = re.findall(r"\\label\{([^}]+)\}", combined)
    refs = re.findall(r"\\(?:ref|eqref|autoref)\{([^}]+)\}", combined)
    missing_refs = sorted(set(refs) - set(labels))
    duplicate_labels = sorted({label for label in labels if labels.count(label) > 1})
    if missing_refs:
        failures.append(f"undefined source labels: {missing_refs[:8]}")
    if duplicate_labels:
        failures.append(f"duplicate labels: {duplicate_labels[:8]}")

    bib = (PAPER / "refs.bib").read_text(encoding="utf-8")
    bib_keys = set(re.findall(r"@\w+\{([^,]+),", bib))
    cite_keys: set[str] = set()
    for group in re.findall(r"\\cite\w*\{([^}]+)\}", combined):
        cite_keys.update(key.strip() for key in group.split(","))
    missing_cites = sorted(cite_keys - bib_keys)
    if missing_cites:
        failures.append(f"undefined citation keys: {missing_cites}")

    if not PDF.is_file():
        failures.append("missing title-named PDF")
        pages = 0
        metadata_title = ""
    else:
        reader = PdfReader(PDF)
        pages = len(reader.pages)
        metadata_title = str((reader.metadata or {}).get("/Title", ""))
        if pages != 18:
            failures.append(f"PDF pages: expected 18, observed {pages}")
        if not metadata_title.startswith("Root-Magic Arrays"):
            failures.append(f"PDF title metadata drift: {metadata_title!r}")

    pin_checks = 0
    for rel, expected in PINNED.items():
        path = ROOT / rel
        if not path.is_file():
            failures.append(f"missing pinned artifact: {rel}")
        elif digest(path) != expected:
            failures.append(f"pinned artifact digest drift: {rel}")
        else:
            pin_checks += 1

    receipt_failures = []
    for path in sorted((ROOT / "reports").glob("*.json")):
        try:
            payload = json.loads(path.read_text(encoding="utf-8"))
        except Exception as exc:  # fail closed on malformed distributed evidence
            receipt_failures.append(f"{path.name}: {exc}")
            continue
        if payload.get("pass") is not True and payload.get("result") != "PASS":
            receipt_failures.append(f"{path.name}: neither pass=true nor result=PASS")
    failures.extend(receipt_failures)

    result = {
        "decision": "PASS_PUBLIC_MANUSCRIPT_AND_PIN_GATE" if not failures else "FAIL_PUBLIC_MANUSCRIPT_AND_PIN_GATE",
        "pass": not failures,
        "pdf": {"path": PDF.relative_to(ROOT).as_posix(), "pages": pages, "sha256": digest(PDF) if PDF.is_file() else None},
        "source": {"tex_files": len(tex_files), "labels": len(labels), "citation_keys": len(cite_keys)},
        "pinned_artifacts": {"expected": len(PINNED), "passed": pin_checks},
        "distributed_receipts": len(list((ROOT / "reports").glob("*.json"))),
        "failures": failures,
    }
    RESULT.parent.mkdir(parents=True, exist_ok=True)
    RESULT.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if failures:
        raise SystemExit("FAIL manuscript gate\n" + "\n".join(failures[:30]))
    print(f"PASS manuscript gate: {pages} pages, {pin_checks}/{len(PINNED)} pins, {len(labels)} labels")


if __name__ == "__main__":
    main()
