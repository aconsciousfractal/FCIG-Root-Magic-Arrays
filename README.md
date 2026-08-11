# Root-Magic Arrays

Companion repository for the manuscript

> **Root-Magic Arrays: Canonical Frames, Exact Finite Classifications, and
> Exceptional Constructions**  
> Oleksiy Babanskyy, 2026.

The paper studies square arrays whose entries are exactly a finite root system
together with zero and whose selected affine lines have vector sum zero. This
repository contains the manuscript, exact finite certificates, producer and
verifier programs, solver locks and replay receipts.

PDF: [`paper/Root_Magic_Arrays.pdf`](paper/Root_Magic_Arrays.pdf).

## Main results

- A canonical projection-frame construction and its scaled-coisometry form.
- A structural classification of the normalized `B2` maximizers.
- Three exact normal forms for the normalized `D4` order-five universe.
- The alternating-length `I2(12)` classification and positive orbit catalog.
- A conditional E21 implication yielding `Z_D4(5)=12`, backed by a complete
  distributed cube partition and archived dual-solver receipts but not
  promoted to an unconditional theorem by the distributed evidence package.
- Explicit root-magic frames with 50 affine zero lines for `B12` and `C12`,
  and 86 for `D21`; hence `Z_C12(17)>=50>36` and
  `Z_D21(29)>=86>60`.

The values 50 and 86 are lower bounds, not maxima. The repository makes no
novelty, priority or firstness claim.

## Verification

```bash
python -m pip install --require-hashes -r requirements.txt
python -X utf8 -B scripts/verify.py --profile manifest
python -X utf8 -B scripts/verify.py --profile core
python -X utf8 -B scripts/verify_git_checkout.py --profile core
```

E21 has an optional full independent leaf replay:

```bash
python -X utf8 -B scripts/run_e21_replay.py
```

E21 uses a complete adaptive cube partition built with CaDiCaL 1.9.5 and an
archived second-CNF Glucose 4.2 replay.  A fresh replay of all 6,428 leaves
takes roughly 11--13 hours on the reference workstation and is not a release
gate because the manuscript states the resulting upper bound conditionally.
E21 has no DRAT/LRAT log; this limitation is explicit in the paper and
evidence map.

## Review and publication state

Author-operated replay does not constitute external reproduction. Structured
review receipts in `reviews/` bind declared verdicts to exact Git trees and PDF
bytes; hosting, DOI, arXiv and submission state is determined from the
corresponding external registry. Receipt identity and reviewer independence
are validated out of band; the JSON receipts are not cryptographically signed.

The archived R11B and R12 reviews both passed the mathematics with declared
computational limits and returned packaging HOLDs. Their findings and the
finding-by-finding R11B remediation map are distributed in `reviews/`. After
the remaining public-curation finding was corrected, the owner closed the
requirement for another external review and published this repository. That
decision is recorded in `reviews/OWNER_PUBLICATION_DECISION.json`; it is an
owner publication decision, not an external PASS claim. The canonical GitHub
URL printed in the PDF is active.

See [`docs/CLAIM_LEDGER.md`](docs/CLAIM_LEDGER.md),
[`docs/PUBLIC_CLAIM_BOUNDARY.md`](docs/PUBLIC_CLAIM_BOUNDARY.md) and
[`README_REVIEWER.md`](README_REVIEWER.md).

## Layout

```text
paper/        LaTeX source and title-named PDF
scripts/      exact producers, verifiers and package gates
data/         compact B12, C12 and D21 certificates
reports/      frozen theorem-facing receipts and E21 shards
environment/  exact SAT runtime lock
docs/         public claims, artifacts, prior art and verification boundaries
reviews/      structured review receipts and schemas
```
