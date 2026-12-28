# Report: step REP138B (three tails too many are three lists)

28 December 2026 · Claude for Timothy Barbour · Joins steps REP137 to REP140 of `doc/TASK-LEAN-AFTER-1258.md` (PR 1314) · Base `81f98a094291219ecb8df92a1e07a084a86ce576` · Lean 4.36.0 · Test module `Cleap/Tests/REP138BGlued.lean` · Trace [REP138B](../trace/REP138B.md)

## 1. Answer

**Three tails too many for seven fields are three lists** (`glued`). Take clean tails that meet the condition of step REP46, three more than the least number. Then three lists over the fields give what is left over without each field, each as often. The lists are computed. There is no premise left.

**So for any 1,960 tails** that are enough for seven fields (`seven_kind`): once clean, they are a table with three extra lists. Either all three are absent, or one is empty and two are absent (step REP140).

**For 6,400 orders one question is left** (`next_bound`): that no table for the fields `0` to `6` is such a `Kind`. The bounds stay at 6,399 and 6,433.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How the steps fit

| Step | Premise | Where it comes from |
| --- | --- | --- |
| REP137: classes of questions | triples that agree | the spare lists of the table (`triples`) |
| REP139: at most three classes | classes are classes, and four of them use all fields | REP137 (`sorted`) |
| REP138: three words from an assignment | an assignment of three slots | REP137, as REP139 excludes four classes (`assigned`) |
| REP140: the kinds of tables | three lists give the spare lists | REP138 (`glued`) |

The definitions of a question and its odd word are the same in three modules, so they agree by definition. Only structures have to be repacked.

## 3. Controls

The parts have them: the review's four exchanges fit together, but have no three words (REP137, REP138) and belong to no tails (REP139). So the condition on the tails is needed here, and not only that the triples agree.

## 4. What is left

To exclude the kinds of step REP140, or to find such a table. Step REP141 restricts the lengths of the three lists.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP138BGlued         # seconds, after steps REP127 and REP128
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
