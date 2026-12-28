# Report: step REP127 (which lists of five fields a six-field table can lack)

28 December 2026 · Claude for Timothy Barbour · Brief REP127 in `doc/TASK-LEAN-AFTER-1201.md` (PR 1258) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` (`main` with #1257), with step REP128 · Lean 4.36.0 · Tests `Cleap/Tests/REP127{Data,One,Two,Three,Four,Five,Six,Single}.lean` · Script `scripts/rep128/certificate.rs` · Trace [REP127](../trace/REP127.md)

## 1. Answer

**The 14 lists of step REP121 are all.** Take a table for six fields that lacks one list `q` of five fields, and has no other surplus. Name the fields by their places in the order of the pairs. Then `q` is one of the 14 lists (`ranked_five`), and for each of the 14 there is such a table (`exactly`). The second half is step REP121's. The first was a solver's answer until now, and Lean's kernel has checked it.

Nothing is assumed about the table but step REP121's form `Ranked`, which each such table over any fields has (`ranked_of`). With step REP128 and step REP121's three lists of four fields the classification is complete:

| Fields of `q` | Lists | Possible | Proved in |
| --- | ---: | ---: | --- |
| 4 | 360 | 3 | step REP121 |
| 5 | 720 | 14 | this step |
| 6 | 720 | 21 | step REP128 |

This alone changes no bound. They stay at 6,398 and 6,433 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The search

It is step REP128's, which leaves the absent list open: a state has the words that are known, and the set of all lists that are left. 353 lists are to be refuted, one of each list and its mirror image. The search is one tree. 757 parts of at most 700 steps are cut off, and 42 theorems refute them. `closed` is the rest of the tree, with the parts as known sets. `all_lists` counts all 720 lists: each is one of the 14, or refuted, or refuted when it is read backwards.

**One list at a time** would also do here. A sample of 59 of the 353 lists needs 52,700 steps with step REP110's search, so all would need about 315,000, with a step that costs about four times as much.

## 3. Cost

| Item | Value |
| --- | --- |
| Steps | 235,969 in one tree; some are done again in the parts |
| All 42 pieces | 13 minutes, one module after the other, 5 GB at most |
| Source text of the certificates | 1.1 MB |

The six modules import each other in a row. So a full build has only one of them in memory at a time, beside one of step REP128's.

## 4. Controls

* `other_list`: the last certificate is refused for `0 1 4 3 5`, which is possible.
* `lost_list`: if `0 1 2 3 4` is left out of the lists to refute, `covers` fails.
* `wrong_step`, `lost_step`: the last certificate with another first step, or without its last step, is refused.

## 5. What is left

Steps REP126, REP131 and REP131B exclude all pairs of extra lists for seven fields, if the lists of five and of six fields are complete. This step and step REP128 are these two premises. Step REP129 joins them.

## 6. Checks and reproduction

Here, on the base above, with success: `lake build --wfail Cleap.Tests.REP127Single` and the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build, `lake test`, `lake exe coverage`, `lake exe inventory` and the self-tests are left to CI.

```text
lake build Cleap.Tests.REP127Single                          # about 15 minutes, with step REP128 built
rustc -O -o /tmp/certificate128 scripts/rep128/certificate.rs
echo "01435 02134 … 54321" | /tmp/certificate128 700 6000    # the 14 lists; writes the certificates as Lean text
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
