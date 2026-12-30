# Report: step REP176 (across the protected region)

30 December 2026 · Claude for Timothy Barbour · Brief: [TASK-LEAN-AFTER-1440.md](../TASK-LEAN-AFTER-1440.md), REP176 (PR 1508) · Base `9af8c3685439b64c221a5cb0a1358998bd9e1d58` · Lean 4.36.0 · Modules `Cleap/Bridge/REP176Bids.lean`, `Cleap/Tests/REP176*.lean` · Script `scripts/rep176/cross.py` · Trace [REP176](../trace/REP176.md)

## 1. Answer

**The region is settled by program: nothing shorter is there.** Step REP142's list has 1,988 tails. In step REP163's region against the first control 929 of them stay, and 1,059 may be exchanged. The question was how few tails can replace the 1,059.

* **By the script it is 1,059.** A shorter list falls into one of 558 cases, and in each of them weights in whole numbers show 1,059 tails or more. So 1,987 can't be reached while the 929 tails stay. This is not in Lean.
* **Lean proves 1,055** (`region_bound`): a full list with these 929 tails has 1,984 tails or more. Step REP163's bound was 1,054, checked by a script only.
* **Each protected tail matters.** With 300 tails near it free, leaving out one of the 56 protected tails always costs one to four tails more, except for `6754312`, which can be exchanged for nothing.

So a list with 1,987 tails has to leave out one of the 929 as well. The bounds don't change: seven fields need 1,961 to 1,988 tails, or 6,400 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The statements

```lean
theorem region_bound {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) : 1984 ≤ ws.length
theorem shorter {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ frozen, w ∈ ws) (short : ws.length < 1988) :
    1984 ≤ ws.length ∧ (∃ w ∈ Stay.stay, w ∉ ws) ∧ 14 ≤ (gone (plain tails) (plain ws)).length
```

`Full` is step REP163's: different tails that serve all demands. `frozen` has the 929 tails that stay (`region_reached`).

## 3. The proof

Give the demands weights, so that no tail carries more than a *cap*. Then a full list has at least as many tails as all weights hold caps. That is step REP163's argument. The best weights give 1,053.14 for this region.

**Cases give more.** If a tail is known to be missing, it may carry more than the cap. If a tail is known to be there, it counts as a whole one, and its demands need no weights. So a case with some tails there and some missing has its own weights and a better bound. Four cases are enough for 1,055:

| Case | There | Missing | Bound before rounding |
| --- | --- | --- | ---: |
| 0 | `53126`, `427653`, `5423` | | 1,054.12 |
| 1 | `53126`, `427653` | `5423` | above 1,054.5 |
| 2 | `53126` | `427653` | above 1,054.5 |
| 3 | | `53126` | 1,055.10 |

They don't overlap, and there is no other case. Tails are written with the fields 1 to 7 here, and with 0 to 6 in Lean.

**The check** (`walk`, `walk_sound`). One walk through all 13,700 tails compares each load with the cap, sees that the tails which are there carry nothing, and adds up all weights. Step REP163 needed separate theorems for the loads, for each field's weights and for the list. A case takes 43 s now instead of about 180 s.

## 4. The bounds and searches of the script

The plan was committed before the first run on this region, after trials on the region against the second control. The second plan, `deep`, was committed after steps 1 to 3 and before its first run, and the third one, `finish`, during `deep`. Before the count began, `finish` was tried for 45 s. Bounds are checked in whole numbers. The machine has four cores, and a Lean build ran beside the first steps.

| Step | Result |
| --- | --- |
| `region` | 929 tails stay, 7,196 open demands; all 56 protected tails are in the region |
| `plain` | 1,053.137, so 1,054. The conditions "14 left out" and "a protected one left out" change nothing: the solution of the program leaves out 437 tails already, 29 of them protected |
| `branch` | 1,054.880, so **1,055**. 34 of the 56 cases have 1,059 or more, so nothing shorter is there |
| `deep` | 1,058 after its three hours: 792 cases, 134 of them open, the lowest at 1,057.773 |
| `finish` | **1,059**: 1,060 cases, none open, after 21 minutes of its four hours |
| `verify` | all 558 cases that aren't split were solved again, and have 1,059 tails or more; the cases cover everything |
| `cuts` | 1,053.221: odd sets of demands add little |
| `forced` | the cost of leaving out one protected tail, with 300 tails near it free: 0 once, 1 twelve times, 2 39 times, 3 three times, 4 once. All 56 searches ended with the exact answer |
| `walk` | four runs, 1,115 steps, 20 of them unfinished; 80 moves to other completions with 1,059 tails, none shorter |
| `whole` | not run: the plan asks for it only if cases are left |

**Outside of the plans:** `cases` looks for few cases for Lean. 1,056 needs eleven, about eight minutes of checking. Lean has only the four for 1,055, since neither changes the bounds for seven fields. All 558 cases would take the kernel about seven hours.

**A void run.** The first run of `cuts` found nothing, because its cycles always closed inside one tail. A test with halves showed this. The method was repaired, tested on a ring of five, and run again. The table has the second run.

## 5. Controls

* `small`: with two fields the walk adds up all weights, and allows a load that equals the cap.
* `heavy_refused`, `heavy_omitted`: a load above the cap is refused, unless each tail that has it is named as missing.
* `carrying_refused`: a tail that has to be there must carry nothing.
* The script refuses completions that miss a demand or the empty tail.

## 6. Cost

| Item | Value |
| --- | --- |
| Source | 0.25 MB, 13,700 weights of 16 bits in each of four modules |
| Each case | 43 to 45 s, 6.1 GB; the modules import each other in a row, so one is built at a time |
| The final modules | 1 s and 4 s |
| Finding weights | about 5 s for each case |

## 7. What is left

The first unmet obligation is the same bound in Lean: 558 cases of 43 s, or fewer cases with stronger weights. A search for 1,987 has to leave this region, so it has to change some of the 929 tails too. Step REP163's other two open regions, 1,383 and 1,280 tails with bounds of 1,365 and 1,262, are still open. Their gaps of 18 are more than three times as large.

## 8. Checks and reproduction

With success: `lake build --wfail Cleap.Tests.REP176Cross`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI. `cross.py` says how to repeat each step. Its first list is that of `Cleap/Tests/REP142Best.lean`; `scripts/rep153/` makes the control.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
