# Report: seven shared fields need 6,398 tests (join of steps REP71, REP72, REP74 and REP78)

26 December 2026 · Claude for Timothy Barbour · Brief [TASK-LEAN-AFTER-867](../TASK-LEAN-AFTER-867.md) · Base `@BASE@` · Lean 4.36.0 · Tests `Cleap/Tests/REP78Join.lean` · Trace [REP78-JOIN](../trace/REP78-JOIN.md)

## 1. Answer

**Seven shared fields need at least 6,398 tests**, whatever orders these are (`seven_lower`). REP78 had 6,397. The proof has no premise left, and adds no search of its own.

A *tail* is what an order asks for after the result. The least number of tails that could be enough for seven fields that are left is 1,957, and REP78 excluded that. With 1,958 there are two cases, and each is excluded by a step of its own:

| Step | What it gives |
| --- | --- |
| REP71 | One list explains the surplus. It isn't one of the tails, or it is the empty tail. |
| REP74 | The first case doesn't occur, if there are only six normal tight tables for six fields. |
| REP62 | There are six (`complete` joins this to REP74's own list of them). |
| REP72 | The second case doesn't occur. |

So 1,959 tails are needed (`two_more`), and with those for the other places 6,398 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The premise of REP74

REP74 has six tables, made by a program and checked in Lean to be normal and tight. REP62 shows that there are exactly six, but it names them by numbers of its own. `complete` doesn't compare the two lists. The six tables of REP74 differ, so each has a partner of its own among REP62's six. Six different partners are all of them.

## 3. Control

With four fields there are tables of both kinds with 17 tails, where 16 are the least (`both_kinds`, from REP71). So neither step could be left out.

## 4. What is left

* **The gap.** 6,398 orders are needed, and REP79 has 6,438 that are enough. For tails: 1,959 and 1,999.
* **1,959 tails**, so a surplus of two, is open. The structure of REP71 is for one extra list only.
* **Not covered:** clients that choose the next field by what they have seen, results of other types than a bit, and clients that run the piece at each use. That CLeaP's generator is C6's translation is not proved.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP78Join
```

**Shared files changed:** none. The module is registered as an example by a file of its own. No declaration is generated. No production, CI, command or policy change.
