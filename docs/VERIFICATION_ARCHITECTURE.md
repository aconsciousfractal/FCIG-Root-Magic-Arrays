# Verification architecture

## Layers

1. The manuscript contains the general proofs and exact finite statements.
2. Producers reconstruct the declared finite universe or frame.
3. No-import or separately implemented verifiers reconstruct decisive
   predicates and reject mutations.
4. The manifest and committed-HEAD replay exclude hidden working-tree inputs.

## E21 boundary

E21 partitions 3,492 ordered profiles into 54 canonical profiles and 6,428
terminal cubes. A budget-exhausted node must be replaced by every child of its
exhaustive split; it is never negative evidence. The primary encoding uses
CaDiCaL 1.9.5. The archived separate-verifier receipt reports construction of
a different CNF encoding and replay of every leaf with Glucose 4.2. Mergers require exact profile and leaf
coverage without gaps or duplicates.

This is an archived dual-solver computational record, not a DRAT/LRAT proof
log, proof-assistant artifact, source-blind implementation or external
replication.  The complete merged receipts and all shards are distributed,
but a fresh all-leaf replay is not included for the content tree.  The
manuscript therefore uses E21 only as the premise of a conditional implication.

`scripts/run_e21_replay.py` is the optional long replay.  It validates and
merges the complete distributed primary partition under the exact runtime
lock, then rebuilds the independent CNF encoding and freshly replays every
terminal leaf with Glucose.
Nondeterministic timings and hashes derived only from timings are excluded
from the comparison, while substantive counts, decisions, coverage and
formula identities are retained.

## Repository identity

`scripts/verify_git_checkout.py` materializes the committed `HEAD`, records
its commit and tree identifiers, and runs the selected package profile in the
materialized tree. Review gates consume structured JSON receipts bound to the
same content tree and PDF; prose status markers are not evidence.
