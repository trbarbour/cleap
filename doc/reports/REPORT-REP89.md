# Report: step REP89 (seven shared fields need 6,398 tests)

27 December 2026 · Claude for Timothy Barbour · Brief [REP89](../TASK-LEAN-AFTER-928.md) · Base `@BASE@` · Lean 4.36.0 · Tests `Cleap/Tests/REP89Join.lean` · Trace [REP89](../trace/REP89.md)

## 1. Answer

**Seven shared fields need at least 6,398 tests**, whatever orders these are (`seven_lower`). REP78 had 6,397. The proof has no premise left, and adds no search of its own.

A *tail* is what an order asks for after the result. The least number of tails that could be enough for seven fields that are left is 1,957, and REP78 excluded that. With 1,958 there are two cases, and each is excluded by a step of its own:

| Step | What it gives |
| --- | --- |
| REP71 | One list explains the surplus. It isn't one of the tails, or it is the empty tail. |
| REP74 | The first case doesn't occur, if there are only six normal tight tables for six fields. |
| REP62 | There are six. REP94's `complete` joins this to REP74's own list of them. |
| REP72 | The second case doesn't occur. |

So 1,959 tails are needed (`two_more`), and with those for the other places 6,398 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The premise of REP74

REP74 has six tables, made by a program and checked in Lean to be normal and tight. REP62 shows that there are exactly six, but it names them by numbers of its own. REP94 proves that these are the same six (`complete`), and this step uses that theorem.

## 3. How the brief's cases are handled

| Case | Where |
| --- | --- |
| A tail that is there twice; an extra list that is one of the tails | REP71's `two_cases`: then the rest is a tight table for seven fields, and REP62 has none |
| The tight case, 1,957 tails | REP78's `one_more` |
| The extra list isn't there and isn't empty | REP74's `absent_nil`, with `complete` |
| The empty tail as the extra list | REP72's `no_empty_surplus` |
| The orders for the other places | `total_seven`: 1,959 for the empty prefix and 4,439 for the others |
| Orders that aren't tidy | REP68, in `seven_lower` and `nothing_gained` |

## 4. Controls

* **Both cases are needed** (`both_kinds`, from REP71). With four fields there are tables of both kinds with 17 tails, where 16 are the least.
* **A missing table** (`missing`). Any five of the six tables aren't all, so the premise of REP74 is false for them.
* **A wrong permutation** (`wrong_letters`). With two letters exchanged in one table the six aren't all either. That table is still tight, but its pairs don't run in the order of the letters.
* **Outside of the clients that are counted** (`outside`). An order makes no choice of its own. A client that tosses a coin and then asks in one of two orders agrees exactly if both orders do. So one such client replaces two orders, for any fields, and the bound doesn't count such clients.

## 5. What is left

* **The gap.** 6,398 orders are needed, and REP79 has 6,438 that are enough (1,959 and 1,999 tails). REP90, which isn't used here, brings the second number to 6,433 (1,994 tails).
* **1,959 tails**, so a surplus of two, is open. REP81 to REP87 and REP94 to REP100 are about that.
* **Not covered:** clients that toss coins (section 4), clients that choose the next field by what they have seen, results of other types than a bit, and clients that run the piece at each use. That CLeaP's generator is C6's translation is not proved.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP89Join
```

**Shared files changed:** none. The module is registered as an example by a file of its own. No declaration is generated. No production, CI, command or policy change.
