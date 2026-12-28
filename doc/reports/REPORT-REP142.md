# Report: step REP142 (1,988 tails for seven shared fields)

28 December 2026 · Claude for Timothy Barbour · Brief REP142 in `doc/TASK-LEAN-AFTER-1258.md` (PR 1314) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` (`main` with #1312) · Lean 4.36.0 · Test `Cleap/Tests/REP142Best.lean` · Scripts `scripts/rep142/` · Trace [REP142](../trace/REP142.md)

## 1. Answer

**A start from tight tables gives a shorter list: 1,988 tails, so 6,427 orders decide every client** of up to seven shared fields, in any nesting (`best_iff`, `best_count`).

| | Tails | Orders |
| --- | --- | --- |
| Step REP90 | 1,994 | 6,433 |
| This step, from the search | 1,990 | 6,429 |
| **This step, after two exchanges** | **1,988** | **6,427** |
| Lower bound (step REP129) | 1,960 | 6,399 |

**No claim that 1,988 is the least.** Section 4 says what was tried on this list without success.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The construction

Take the tails without some field `m`. They have to be enough for the six other fields, so there are 326 or more. Earlier lists started with a symmetry of the whole. Here some of these parts are tight from the start: they are one of the six tables with 326 tails of step REP62.

Tables for two parts fit together if they have the same tails without both fields. `scripts/rep142/faces.py` finds all sets that fit. Up to the mirror image there are 148: 22 with one part, 66 with two, 59 with three and one with four.

The best start has **three parts, without the field 3, 4 or 5, with the same table**. It has 799 tails, the empty one among them. They stay, and the search finds the others. All 799 are in the final list. It has 326 tails in each of the three parts (`tight`), 327 without 1 or 2, and 331 without 6 or 7.

## 3. The search, with its budget

`scripts/rep142/plan.py` states the plan, and was committed before the search ran: at most 6 hours of processor time, three stages, then the exchanges of step REP79 if the list is under 1,994. Three trial runs were made before, and the plan names them.

| Stage | Runs | Time | Shortest lists |
| --- | --- | --- | --- |
| 1. Each start once | 164 | 40 s each | **1,990**, 2,000, 2,004, 2,007, 2,008 |
| 2. The 12 best runs, four more seeds | 48 | 120 s each | 2,002, 2,004, 2,006, 2,006 |
| 3. The 4 best lists, with and without the start kept | 8 | 15 min each | 1,990, 1,990, 1,990, 1,996 |

That is 5.4 hours. Observations:

* **The start matters more than the time.** The list with 1,990 came after 40 seconds. Fifteen more minutes made it no shorter. In stage 1 the middle value was 2,148 for one part, 2,054 for two and 2,048 for three. The one start with four parts gave 2,037.
* Another seed of the same start went from 2,002 to 1,990 in stage 3, with the start kept. That list has 1,985 tails in common with the first. Without the start kept, it ended at 2,001.
* **Exchanges**: of the parts of up to four tails in the first list with 1,990, two could be shorter. Random parts brought it to 1,988, twice with different seeds and sizes, and to the same list.

The stages stop by the clock, and other work ran on the computer at times. So another run can give another list. The list itself is in the module.

## 4. What doesn't shorten it

By the program of step REP79 (`scripts/rep79/local.rs`):

* **No exchange of up to 4 tails** in the list with 1,988 gives a shorter one. All 3,539,948 parts that could be shorter were searched to the end.
* 39,949 random parts of 10 to 25 tails, and 17,971 of 20 to 40, can't be shorter while the others stay. For 51 and 2,029 more the search stopped at its limit. After most parts some tails were replaced, so these belong to different lists with 1,988.
* The same from the second list with 1,990 ended at 1,988, and from the one with 1,996 it changed nothing.

The seeds and sizes of these last runs weren't in the plan. They fill what was left of its six hours.

These are local results of a program. **They say that this search found nothing, not that there is no shorter list.**

## 5. How the list is checked

* **In Lean** (`passes`): all demands, one lemma for each field.
* **Without Lean** (`scripts/rep142/check.py`): it makes the 13,699 demands anew and finds each one served, and the empty tail there. 13,499 are served by one tail only. No tail can be left out.

The module has 21 kB with the list. It builds in 91 seconds here.

## 6. Controls

* **A lost demand** (`lost`): `12364` is the only tail that is `2364` without the field 1. Without it the list fails.
* **A tail twice** (`doubled`): the list still passes, with one tail more.
* **A rejected boundary** (`boundary`): the exchange of step REP79 is refused here, and the list fails after it.
* **Programs** (`swap_same`, `swap_differs`): all 6,427 orders, computed for two pairs of programs with seven fields. One pair agrees and one doesn't.

## 7. What is left

* **The gap** is 28 orders, from 6,399 to 6,427.
* **More from tight starts.** Only three of the starts had more than ten minutes. Which tables are frozen makes a large difference, and I don't know why this start is the best.

## 8. Checks and reproduction

Here, on the base above, with success: `lake build --wfail Cleap.Tests.REP142Best` and the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build, `lake test`, `lake exe coverage`, `lake exe inventory` and the self-tests are left to CI.

```text
lake build Cleap.Tests.REP142Best                               # 91 s, with step REP90 built
python3 scripts/rep142/check.py                                 # a second
lake env lean --stdin < scripts/rep142/tables.lean.txt          # writes the tables to /tmp/s_*
rustc -O --edition 2021 -o /tmp/frozen scripts/rep142/frozen.rs
python3 scripts/rep142/plan.py /tmp/frozen /tmp /tmp/run        # 5.4 hours of processor time
rustc -O --edition 2021 -o /tmp/local scripts/rep79/local.rs
/tmp/local parts /tmp/run/f31_41_51.p.list 1 5000 8 20 200000   # 1,988 tails, minutes
python3 scripts/rep142/check.py --tails > /tmp/tails
/tmp/local near /tmp/tails 4                                    # none, seconds
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
