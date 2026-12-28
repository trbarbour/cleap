# Report: step REP128 (which lists of six fields a six-field table can lack)

28 December 2026 · Claude for Timothy Barbour · Brief REP128 in `doc/TASK-LEAN-AFTER-1201.md` (PR 1258) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` (`main` with #1257) · Lean 4.36.0 · New module `Cleap/Bridge/REP128Open.lean` · Tests `Cleap/Tests/REP128{Data,One,Two,Three,Four,Five,Six}.lean` · Script `scripts/rep128/certificate.rs` · Trace [REP128](../trace/REP128.md)

## 1. Answer

**The 21 lists of step REP121 are all.** Take a table for six fields that lacks one list `q` of all six fields, and has no other surplus. Name the fields by their places in the order of the pairs. Then `q` is one of the 21 lists (`ranked_six`), and for each of the 21 there is such a table (`exactly`). This was a solver's answer until now. Lean's kernel has checked both directions.

Nothing is assumed about the table but step REP121's form `Ranked`, which each such table over any fields has (`ranked_of`). The proof doesn't use step REP127. The bounds stay at 6,398 and 6,433 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The 21 tables

`models` has 17 tables, one for each list or its mirror image. `good` checks with step REP95's program that the table lacks its list, has no other surplus, and has the words of the form. `models_all` says that the 17 and their mirror images are the 21. The tables were found by a solver, anew for this step.

## 3. The converse

**One list at a time is too dear.** Step REP110's search refutes one absent list. A sample of 13 of the 367 lists that are left up to the mirror image needs 176,000 steps, so all would need about five million, at 5 to 8 ms each.

**So the absent list stays open** (`Cleap/Bridge/REP128Open.lean`). A state has the words that are known to be in the table, and the set of all lists that `q` can still be, as one number. The rule is short: two words of the table serve the same demand only if `q` serves it too. So a new word that meets a known one at a demand leaves only the few lists that serve it. A state without a list is refuted. A certificate names the steps:

* *branch*: one state for each word that can serve a demand;
* *narrow*: the same state, with the lists that one of these words leaves;
* *twice*: a demand that `q` serves has two words, so `q` stays only if two words leave it;
* *known*: some words of the state are already refuted.

`walk_sound` and `refuted_sound` say that no table is lost, whatever the certificate is. *Twice* is necessary: without it a solver finds a loose table for all but a few lists.

**The pieces.** The search is one tree. 474 parts of at most 700 steps are cut off, and 33 theorems refute them. `closed` is the rest of the tree, with the parts as known sets. `all_lists` counts all 720 lists: each is one of the 21, or refuted, or refuted when it is read backwards.

## 4. Cost

A piece of 6,000 steps was measured before the others were made.

| Item | Value |
| --- | --- |
| Steps | 186,916 in one tree; some are done again in the parts |
| One piece of 6,000 steps | 18 s, at most 4.8 GB |
| Of this, the tables that each theorem needs | about 9 s and 3 GB |
| One step | 1.5 ms |
| All 33 pieces | 11 minutes, one module after the other |
| `REP128Six` | 2.5 minutes, 5.7 GB |
| Source text of the certificates | 0.87 MB |
| Finding the certificates | 12 minutes on four cores |

The step is about five times as fast as step REP121's. The programs use recursors directly, and a state has two numbers. The five modules with pieces import each other in a row. So a full build has only one of them in memory at a time.

## 5. Controls

* `wrong_table`: the table with `0 1 2` in the place of `2 1 0` is refused, for three lists.
* `lost_list`: if `0 1 2 3 5 4` is left out of the lists to refute, `covers` fails. So a missed orbit is seen.
* `wrong_step`, `lost_step`: the last certificate with another first step, or without its last step, is refused.

## 6. What is left

* The same program refutes lists of five fields: step REP127.
* With both, the work on seven fields has its two premises about lists of five and six fields.
* The certificates aren't the shortest. Other settings of the estimate changed the number of steps by two per cent at most.

## 7. Checks and reproduction

Here, on the base above, with success: `lake build --wfail Cleap.Tests.REP128Six` and the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build, `lake test`, `lake exe coverage`, `lake exe inventory` and the self-tests are left to CI.

```text
lake build Cleap.Tests.REP128Six                             # about 14 minutes
rustc -O -o /tmp/certificate128 scripts/rep128/certificate.rs
echo "012345 012534 … 543210" | /tmp/certificate128 700 6000 # the 21 lists; writes the certificates as Lean text
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
