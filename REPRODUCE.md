# Reproducing the paper and evidence package

Run commands from the repository root unless stated otherwise.

## Environment

- CPython 3.12 is the locked E21 runtime;
- the solver-free core also supports current CPython 3.13 and 3.14;
- `python-sat==1.8.dev24` supplies CaDiCaL 1.9.5 and Glucose 4.2 in
  the separately hash-locked Windows x86-64 E21 environment;
- `pypdf` is used only for package/PDF validation;
- `pdflatex` and `bibtex` build the manuscript.

```bash
python -m pip install --require-hashes -r requirements.txt
```

No network or external dataset is required after installation.

## Package profiles

```bash
python -X utf8 -B scripts/verify.py --profile manifest
python -X utf8 -B scripts/verify.py --profile core
python -X utf8 -B scripts/verify_manifest_only.py
python -X utf8 -B scripts/verify_git_checkout.py --profile core
```

- `manifest` checks the closed file allowlist, hashes, PDF identity, manuscript
  metadata, public wording and certificate/receipt pins.
- `core` additionally reruns the manuscript-facing solver-free structural and
  exceptional-frame producers/verifiers, including the portable public E00
  normalization fixture.
- `verify_manifest_only.py` reconstructs a tree containing only manifest-bound
  files and then executes the complete `core` profile in that isolated tree;
  despite its historical filename, it is not a lightweight manifest-only
  hash check.
- `verify_git_checkout.py` exports the committed `HEAD` with `git archive`,
  records its commit/tree identities and repeats the requested profile.

## Optional full E21 replay

```bash
python -m pip install --require-hashes --target .s9a_solver -r environment/requirements-s9a-lock.txt
python -X utf8 -B scripts/run_e21_replay.py
```

The runner requires the exact CPython and package versions in the runtime lock,
requires a clean committed worktree, and materializes `HEAD` with `git archive`
into an isolated temporary directory.  It validates and merges the six
distributed primary CaDiCaL shards, then freshly regenerates sixteen Glucose
leaf shards under the independent CNF encoding and merges them.  Thus all
6,428 terminal cubes are re-solved independently without requiring a
rediscovery of the same adaptive primary search tree.  It checks exact
profile, leaf, coverage and decision invariants against the distributed
reference receipts without overwriting them.  Timing fields and hashes
derived from timing are deliberately excluded from the scientific comparison.
The stable projection itself has a quick mutation self-test:

```bash
python -X utf8 -B scripts/run_e21_replay.py --projection-self-test
```

The runtime lock is `environment/P46_S9A_SAT_RUNTIME_LOCK.json`.  A full run
takes roughly 11--13 hours on the reference workstation and was not completed
for this content tree; it is not a release gate because the E21-based upper
bound is stated conditionally.  E21 has no
DRAT/LRAT log; budget exhaustion is never an UNSAT leaf and must instead be
expanded by the complete declared cube split.

## Build the paper

From `paper/`:

```bash
pdflatex -interaction=nonstopmode -halt-on-error -jobname=Root_Magic_Arrays main.tex
bibtex Root_Magic_Arrays
pdflatex -interaction=nonstopmode -halt-on-error -jobname=Root_Magic_Arrays main.tex
pdflatex -interaction=nonstopmode -halt-on-error -jobname=Root_Magic_Arrays main.tex
```

Expected output: `paper/Root_Magic_Arrays.pdf`.  Two consecutive final builds
must be byte-identical in the same TeX environment.

After recording the SHA-256 value after each of those two builds, render and
inspect every PDF page.  Retain the two hashes and QA notes; generate their
receipt only after freezing the curated content commit, as described below.

## Manifest maintenance

After an intentional package change, rebuild the manifest and freeze the
curated content commit before generating commit-bound evidence:

```bash
python -X utf8 -B scripts/build_manifest.py
python -X utf8 -B scripts/check_manifest.py --closed-tree
```

With that content commit at `HEAD`, create the two core replay receipts and the
explicit operator-attested PDF QA receipt, then build and check the candidate
attestation (replace the QA placeholders with the observed values):

```bash
python -X utf8 -B scripts/verify.py --profile core --write-result
python -X utf8 -B scripts/verify_git_checkout.py --profile core --write-result
python -X utf8 -B scripts/build_pdf_qa_receipt.py \
  --first-sha256 FIRST_BUILD_SHA256 \
  --second-sha256 SECOND_BUILD_SHA256 \
  --visual-pages 1-18 \
  --visual-reviewer "REVIEWER_ID" \
  --tex-toolchain "TOOLCHAIN_DESCRIPTION" \
  --attest-consecutive-builds \
  --attest-complete-visual-review
python -X utf8 -B scripts/build_candidate_attestation.py
python -X utf8 -B scripts/check_candidate_attestation.py
```

The PDF receipt records an operator attestation and current-file/log checks;
it does not cryptographically prove that the builds or visual inspection occurred.

Commit only `CANDIDATE_ATTESTATION.json`, the three evidence files under
`results/`, and any structured review/publication receipts. This produces an
evidence commit without silently mixing evidence into the source manifest.

The attestation records package evidence and publication state. It does not
create a tag, GitHub Release, DOI, arXiv deposit, submission or external-review
verdict.

## Optional future external-review receipt

The reviewer targets the pre-receipt `HEAD`: the commit that already contains
the curated content root plus the evidence-only verification commit.  Record
that commit, its tree, tracked-file count and PDF hash in
`reviews/EXTERNAL_RELEASE_REVIEW.json`.  The receipt cannot bind the commit
that contains itself.

If a future reviewer supplies a source report and verdict, add the structured
receipt, rerun `scripts/build_candidate_attestation.py`, and commit only the
receipt and updated attestation. The builder preserves the current content
identity, verifies that the reviewed commit differs from it only on
the evidence allowlist, and checks that the reviewed commit/tree pair is exact.
Reviewer identity and independence remain out-of-band assertions: the JSON
receipt is structured and hash-bound, but not cryptographically signed.

The owner activated the canonical GitHub URL printed in the manuscript and
closed the requirement for another external review. The exact decision and
initial remote-main observation are recorded in
`reviews/OWNER_PUBLICATION_DECISION.json`. This is not an external PASS claim.
