# Reviewer quickstart

This is a theorem paper with exact finite and computer-assisted components.

## Ten-minute path

1. Read `paper/Root_Magic_Arrays.pdf`.
2. Read `docs/CLAIM_LEDGER.md` and `docs/PUBLIC_CLAIM_BOUNDARY.md`.
3. Inspect Appendix B and `docs/ARTIFACT_MAP.md`.
4. Read the E21 boundary in `docs/VERIFICATION_ARCHITECTURE.md`.
5. Read `docs/OPEN_PROBLEMS.md` before interpreting the larger examples.
6. Inspect `reviews/R11B_REMEDIATION.json` and
   `reviews/R12_EXTERNAL_REVIEW.json` for the repository-review history.
7. Inspect `reviews/OWNER_PUBLICATION_DECISION.json` for the publication and
   review-closure boundary.

## Core replay

```bash
python -m pip install --require-hashes -r requirements.txt
python -X utf8 -B scripts/verify.py --profile manifest
python -X utf8 -B scripts/verify.py --profile core
python -X utf8 -B scripts/verify_git_checkout.py --profile core
```

A successful core replay ends with `PASS_ROOT_MAGIC_ARRAYS_PUBLIC_PACKAGE`.

The optional full E21 certificate replay validates and merges the six
distributed primary shards, then rebuilds the independent CNF and re-solves
all 6,428 terminal cubes through sixteen verifier shards:

```bash
python -X utf8 -B scripts/run_e21_replay.py
```

Install the locked E21 environment first with the command in `REPRODUCE.md`.
The runner requires a clean committed `HEAD` and takes roughly 11--13 hours
on the reference workstation;
`--projection-self-test` provides the quick nondeterminism/mutation preflight.

## Known limits

- The E21-based upper bound is conditional in the distributed evidence: the
  archived computation is not DRAT/LRAT or proof-assistant output, and a fresh
  all-leaf replay is not included for the content tree.
- Same-owner producer/verifier code is not independent authorship; "no import"
  describes only the implementation boundary.
- `Z_C12(17)>=50` and `Z_D21(29)>=86` are strict lower bounds only.
- Exact B12/C12/D21 maxima, infinite families and additional symmetry routes
  remain open.
- No novelty, priority or firstness is claimed.
- No external PASS is claimed. Repository publication and closure of the
  further-review gate are explicit owner decisions recorded in a structured
  receipt; the mathematical limitations above remain unchanged.
