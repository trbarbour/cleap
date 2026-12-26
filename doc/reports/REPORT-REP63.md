# Report: step REP63 (tests for seven shared fields)

26 December 2026 · Claude for Timothy Barbour · Brief [REP63](../TASK-LEAN-AFTER-811.md) · Base `01be3ec8` · Lean 4.36.0 · Tests `Cleap/Tests/REP63Seven.lean`, `Cleap/Tests/REP63Note.lean`, `Cleap/Tests/REP63Best.lean` · Trace [REP63](../trace/REP63.md)

## 1. Answer

**6,440 tests are enough for seven shared fields.** The setting is that of REP46 and REP53. A closed program gives some bits, the *fields*, in any nesting. An *order* `(g, y, t)` is a client that asks for the fields `g`, then for the result `y`, then for the fields `t`, its *tail*.

1. **The note's list is right** (`note_iff`, `note_count`). Its 2,422 tails pass REP46's condition for seven fields that are left. With the lists of REP46 and REP53 for fewer they give 6,861 orders. Two pieces that agree in these agree for every client, for up to seven bits in any nesting.
2. **A shorter list** (`best_iff`, `best_count`). A search found 2,001 tails. They pass as well, which gives 6,440 orders.
3. **No claim that this is the least.** The lower bound of the condition is 1,957 tails. By REP62 (PR 884) it isn't reached if the tails have the pairs in one order. So the least number of tails is open between about 1,958 and 2,001. A family may also decide without meeting the condition. This step doesn't use the converse.

```text
7 fields:  1 × 2,001 + 7 × 326 + 21 × 65 + 35 × 16 + 35 × 5 + 21 × 2 + 7 × 2 + 1 = 6,440
```

| List for seven fields left | Tails | Orders | Checked |
| --- | ---: | ---: | --- |
| the note's greedy rule | 2,422 | 6,861 | in Lean |
| a solver, planning round of 26 December | 2,334 | 6,773 | in Python |
| this step | 2,001 | 6,440 | in Lean |

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The check

`client_iff` holds for any list: if it passes REP53's check `quick`, the orders decide. So a new list needs only its data and seven lemmas, one for each field. All hold under the normal limits, and no smaller instance was needed. A list that passes has the empty tail, and each field in some tail (`explicit`).

**The data.** The digits 1 to 7 are the fields, and a zero is between two tails. So `120305671` is `12`, `3` and `5671`. That is a compact input for a verifier, about 14 KB. `Written` checks that each number comes back from its tails, so no digit is lost or misread. Other digits, two zeros together and a zero at the end are noticed (`noticed`).

**Time.** For the 2,001 tails each field takes the kernel 6 to 7 seconds, together 47. For the 2,422 it takes about 8 each. The example `swap_same` takes 39 seconds, since it computes all 6,440 orders. These are single runs. The whole of `REP63Best` builds in under two minutes.

## 3. The search

**The note's rule** is written again in `scripts/rep63/tails.py`, from its description. It gives the same 2,422 tails as the note's program.

**The shorter list** comes from `scripts/rep63/cover.rs`, in two stages.

* **With a symmetry.** The list is made of whole classes of tails that a renaming of the fields joins. This leaves fewer choices. With the first four fields in a circle, runs from different starts ended at 2,062 tails. Without any symmetry the same time gave 2,200.
* **Without it, from there.** Most further runs found nothing. A few went down in one long fall, to 2,043, then 2,005, then 2,001. Three last runs of 90 million steps from there found nothing.

The search is a local one with weights. It takes a tail out, puts others in for what is open, and gives more weight to what stays open. I tried 21 symmetries. The budget was about four processor hours, declared before the long runs, and it is used up. More time may well find a shorter list. The exchanges that the brief suggests are what this search does, but from a better start than the greedy list.

The list has 21 pairs, no single field and 35 triples. That is what a table at the bound would have, too. The surplus is in the longer tails.

**How good is it?** For six fields, where 326 is the least number, the same program stops at 333 in 4 seconds. For seven, 2,001 is 2 per cent above the bound of 1,958.

## 4. Controls

* **A tail left out** (`missing`). Without `12564` nothing serves one of the demands, and the list fails. `unserved` says so in general.
* **A tail twice** (`doubled`) still passes, for every tail, and costs an order more.
* **A copy in the place of a needed tail** (`exchanged`): as many tails, and the list fails.
* **Programs** (`swap_same`, `swap_differs`). Two of seven fields that depend on one coin can be asked for in either order, checked by all 6,440 orders. With two coins a client sees a difference.
* **Without Lean.** `tails.py` reads both lists from the modules and checks each demand.

## 5. What is left

* **The least number of tails for seven.** P1: once REP61 and REP62 are in main, 1,958 is proved as a lower bound for the condition without a further assumption. P2: a better lower bound. The gap to 2,001 is about 2 per cent.
* **Eight fields** need at least 13,700 tails by the counting bound. The check would take about ten times as long.
* **No use in the command.** The orders are for proofs by hand. No executable procedure changes.
* **Not covered:** clients that choose the next field by what they have seen, results of other types than a bit, and clients that run the piece at each use.
* **Trust.** As in REP29, REP46 and REP53: the theorems are about C6's source language and its translation. That CLeaP's generator is this translation is not proved (REPORT-C6).

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP63Best Cleap.Tests.REP63Note
python3 scripts/rep63/tails.py                    # both lists, and the note's rule
rustc -O -o /tmp/cover scripts/rep63/cover.rs     # the search, about 9 minutes
/tmp/cover 7 1230456 12 45000000 > a.txt          # 2,062
/tmp/cover 7 0123456 3 25000000 a.txt > b.txt     # 2,043
/tmp/cover 7 0123456 106 40000000 b.txt > c.txt   # 2,005
/tmp/cover 7 0123456 110 40000000 c.txt > d.txt   # 2,001
python3 scripts/rep63/tails.py --lean < d.txt     # the lines in the module
```

Machine: four cores of an Intel Xeon at 2.1 GHz, 15 GB of memory, Linux.

**Shared files changed:** none. The three modules are registered as examples, each by a file of its own. No declaration is generated. No production, CI, command or policy change.
