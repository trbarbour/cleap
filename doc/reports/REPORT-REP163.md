# Report: step REP163 (an exact improvement region)

29 December 2026 · Claude for Timothy Barbour · Brief: [TASK-LEAN-AFTER-1379.md](../TASK-LEAN-AFTER-1379.md), REP163 (PR 1440) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Lean 4.36.0 · Modules `Cleap/Bridge/REP163*.lean`, `Cleap/Tests/REP163*.lean` · Script `scripts/rep163/region.py` · Trace [REP163](../trace/REP163.md)

## 1. Answer

**No shorter list was found, and Lean proves why one is hard to find near step REP142's list.** A *full* list serves all demands of seven fields.

* **With 56 of its 1,988 tails kept, step REP142's list is a shortest one** (`region_least`). The other 1,932 tails may be exchanged for any others.
* **A shorter list leaves out at least 14 of the 1,988 tails**, and at least one of the 56 (`leaves`). So exchanges of up to 13 tails can't help, whichever tails they are.
* The second list with 1,988 tails and the two distant ones with 1,994 are as rigid: 57, 73 and 72 tails have to stay. This was checked in whole numbers by the script, not in Lean.
* **Three regions are still open**: those where the known list and the controls disagree. Section 4 says how much shorter they could be at most.

The bounds don't change: seven fields need 1,960 to 1,988 tails, or 6,399 to 6,427 orders.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The statements

```lean
theorem region_least {ws : List (List (Fin 7))} (h : Full ws) (kept : ∀ w ∈ Stay.stay, w ∈ ws) : 1988 ≤ ws.length
theorem leaves {ws : List (List (Fin 7))} (h : Full ws) (short : ws.length < 1988) :
    (∃ w ∈ Stay.stay, w ∉ ws) ∧ 14 ≤ (gone (plain tails) (plain ws)).length
```

`Full ws` says that the tails are different, that none has a field twice, and that the list meets the condition of step REP46 for all targets. That includes the empty tail and every deletion demand. `gone` has the tails that the new list leaves out. `reached`: step REP142's list is full, and has the 56 tails `stay` and 1,988 in all.

## 3. The proof

A demand is a field and a tail without it. Each tail serves seven. Give each demand a weight. The *load* of a tail is the sum of the weights of its demands. Two things are checked:

1. The loads of the 1,988 tails add up to no more than all weights.
2. No tail of the 13,700 has a load of more than 65,535, the *cap*. One walk through a trie of the weights checks this (`bounded`, `bounded_sound`).

A full list carries all weights. So the new tails of another full list carry at least the load of the tails that it leaves out. If it is shorter, it has fewer new ones, and each carries at most the cap. Hence the tails left out *lack* at least the cap together (`lacks`). The first weights let all but 56 tails lack less than the cap together. The second ones let no tail lack more than 4,929, and 13 · 4,929 < 65,535.

The weights are the solution of a linear program, rounded down. Nothing relies on how they were found. By that program, whose numbers are rounded, the 1,988 tails always lack 56 caps together. If so, 56 is the least number that weights of this kind can reach.

## 4. The searches

The first plan was committed before the first run. A region is the set of tails that may be exchanged. It begins with the tails that must stay in section 1, and goes on with the nearest ones. The second plan was committed after the first eight runs, before any of its own runs. It has the regions of the brief: the tails in which two lists differ, with all tails that serve a demand that is served more than once. Each search had 300 s and four threads (CP-SAT).

| List | Region | Search: shortest, bound | Time | With weights: at least |
| --- | ---: | --- | ---: | ---: |
| all four | 200 | 200, 200 | up to 1 s | |
| all four | 400 | 400, 400 | up to 6 s | |
| 1,988 (step REP142) | 600 | 600, 597 | 300 s, unfinished | **600** |
| 1,988 (the second) | 600 | 600, 599 | 300 s, unfinished | **600** |
| 1,994 (first control) | 600 | 600, 596 | 300 s, unfinished | **600** |
| 1,994 (second control) | 600 | 600, 600 | 20 s | |
| 1,988 | 800 | 800, 772 | 300 s, unfinished | **800** |
| 1,988 | 1,000 | 1,000, 931 | 300 s, unfinished | **1,000** |
| 1,988 against the second 1,988 | 305 | 305, 305 | 4 s | |
| 1,988 against the first control | 1,059 | 1,059, 929 | 300 s, unfinished | 1,054 |
| 1,988 against the second control | 1,383 | 1,383, 1,150 | 300 s, unfinished | 1,365 |
| First control against the second | 1,280 | 1,280, 1,106 | 300 s, unfinished | 1,262 |

The last column was not in the plans. After the searches the argument of section 3 was used for the demands of each unfinished region alone. All eight took less than two minutes together, and each answer is checked in whole numbers. **It settles five of the eight unfinished searches**: nothing shorter exists there. In the last three a list could be shorter by 5, 18 and 18 tails at most. Whether it can be is open.

The searches of this table didn't yet demand the empty tail, which a full list must have although other tails can serve its demands. That made shorter lists easier, so the bounds hold for full lists too. The review of the pull request found this gap. The script now demands the empty tail, and the four searches with 400 tails and the one with 305 were run again with the same results.

So the weights are far better than the exact search in large regions. The search is needed only where the two bounds differ.

## 5. Controls

* **A lost demand** (`lost`): without the tail `12364` the list isn't full.
* **A weight above the cap** (`heavy`) is refused.
* **A certificate with too few tails** (`needed`): with 55 of the 56 tails the check fails.
* **The distant controls**: section 1 and 4.
* The script refuses a list that misses a demand or the empty tail, or has a tail twice. A search without a completion in its time says so. No list was found that is shorter, so there was no improvement to check.

## 6. Cost

| Item | Value |
| --- | --- |
| Source | 0.13 MB; 13,700 weights of 16 bits in each of two modules |
| Checking the loads of all tails | 31 to 35 s for each of the two modules, up to 7 GB |
| Checking the list against the weights | 142 to 149 s and 170 to 175 s, up to 7 GB |
| The final module | 37 s |
| Finding the weights | 96 to 260 s a round, four rounds for the first list, and one program for the second weights |

These are single runs, partly beside other work. The modules import each other in a row, so only one is built at a time. The first version took 10 GB in one module. Two changes helped: a theorem for the weights of each field (`shares`), and `few_of`, which finds what the other tails lack from the 56 alone.

## 7. What is left

The first unmet obligation is a list with fewer than 1,988 tails, or a proof that none exists. For a search this step says where not to look: a shorter list has to change one of 56 tails, and at least 14 in all. The three open regions are between lists that are far apart. More seeds from the same start don't address them.

## 8. Checks and reproduction

With success: `lake build --wfail Cleap.Tests.REP163Best`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI. The first list is that of `Cleap/Tests/REP142Best.lean`; `scripts/rep153/` makes the other three. `region.py` says how to find the weights and how to write the modules again.

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
