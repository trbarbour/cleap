# Report: step REP79 (a shorter list for seven shared fields)

26 December 2026 · Claude for Timothy Barbour · Brief [REP79](../TASK-LEAN-AFTER-867.md) · Base `71132cff` · Lean 4.36.0 · Module `Cleap/Bridge/REP79Local.lean`, tests `Cleap/Tests/REP79Best.lean` · Trace [REP79](../trace/REP79.md)

## 1. Answer

**6,438 tests are enough for seven shared fields**, two fewer than REP63's 6,440. In REP63's 2,001 tails one new tail does the work of three:

```text
3762541, 7362514, 7365241  ->  7362541
```

1. **Proved in Lean** (`best_iff`, `best_count`): with the 1,999 tails that this leaves, the orders decide every client, for up to seven bits in any nesting.
2. **A general theorem** (`Served.quick`): when some tails of a list that passes are exchanged, only what they did has to be checked again, here 21 demands. All other tails are frozen, and nothing about them is checked again. The condition is also necessary (`served_of_quick`).
3. **No claim that 1,999 is the least.** What the searches didn't find is in section 4. It is about parts of this list only.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. How often each demand is served

A *demand* is a field and a tail without it. A tail *serves* it if it is the same once the field is taken out. So each tail serves seven demands. There are 7 × 1,957 = 13,699, and each has to be served once at least. The numbers come from `scripts/rep79/analysis.py`, which shares no code with Lean or the search.

| | 2,001 tails | 1,999 tails |
| --- | ---: | ---: |
| demands served once | 13,401 | 13,411 |
| twice | 288 | 282 |
| three times | 10 | 6 |
| services left over, for each of the seven fields | 44 | 42 |
| tails that are the only ones for all their seven demands | 1,600 | 1,605 |

**By deletion.** The number left over is the same for every field, since it is the number of tails less 1,957. Almost all of it is where six fields are left once the field is taken out: 33 to 35 of the 42. The other 7 to 9 are where four or five are left. Nothing is left over for shorter ones.

**By support** (the set of fields in a tail). Every two or three fields have one tail, and every four have five. Every five have 19 (14 sets) or 20 (7 sets), and every six have 100 to 102. All seven have 653, before 655. So the list is as short as can be up to four fields, and the exchange is among the longest tails.

## 3. The exchange

It can be checked by hand. After it, the 21 demands of the three tails are served by these:

| Field taken out | `3762541` | `7362514` | `7365241` |
| --- | --- | --- | --- |
| 1 | `3762154` | **`7362541`** | `7136524`, `7361524` |
| 2 | `3765421` | `736514`, `7236514` | **`7362541`** |
| 3 | **`7362541`** | `7625314` | `765241` |
| 4 | `3762451` | **`7362541`** | `7364521`, `7436521` |
| 5 | `3762451` | `736214`, `7536214` | **`7362541`** |
| 6 | `6372541` | `7325614` | `7352641` |
| 7 | **`7362541`** | `3625147` | `3652417` |

The new tail does all seven of its services where nothing else does. Any two of the three could go for it, which saves one, and then the third isn't needed either. REP63's search moved one tail at a time and didn't come across this.

**In Lean** the list isn't written again. It is REP63's, with the exchange. The certificate takes the kernel a few seconds, where the check of a whole list takes 47. The module builds in 82 seconds, mostly for the two pairs of programs.

## 4. The search, and what it didn't find

`scripts/rep79/local.rs` takes a *part* of the list out and freezes the rest. The demands that only the part served are open. It looks for one tail less that serves them all, by a complete search: take the open demand with the fewest candidates and try each. `k` tails have `7 k` services, so a branch ends once more are wasted than are left over. No frozen tail is touched, so no other demand can be lost.

**Every small part.** A part that can be shorter needs seven services left over. And one with nothing smaller inside is connected by the new tails. So the parts to look at can be listed in full.

| List | Parts up to | Searched | Can be shorter |
| --- | ---: | ---: | ---: |
| 2,001 tails | 2 tails | 212 | 3, all by `7362541` |
| 1,999 tails | 4 tails | 8,563,138 | none |

For parts of five tails the budget of 50 minutes ran out before the search ended, so nothing is claimed for them.

**Larger parts, at random.** The budget was fixed at 40,000 parts of 8 to 20 tails with 5,000 nodes each, and 20,000 parts of 40 to 120 with 20,000 each. After each the part is replaced by another choice of the same size, if one is found, so the later parts belong to other lists of 1,999.

| Tails in the part | Parts | Can't be shorter | Not decided | Shorter |
| --- | ---: | ---: | ---: | ---: |
| 8 to 20 | 40,000 | 38,390 | 1,610 | none |
| 40 to 120 | 20,000 | 279 | 19,721 | none |

So for the larger parts this search mostly says nothing. REP63's own search, from three lists of 1,999, found nothing in 100 million steps each. Before this I also spent about an hour of processor time on variants of the local search, and on a constraint solver for a few minutes, with the same result. Two of the first runs reached 1,999 within a second.

**These are local results.** They say that no exchange of so few tails shortens this list, or that these parts can't be shorter while the rest stays. They come from a program, not from Lean, and they say nothing about other lists.

## 5. Controls

* **A corrupted boundary** (`corrupted`). Without the field 1, `3762541` is `376254`, and among the others only the frozen tail `3762154` is so too. If that one is missing, the same exchange is refused. The list then really fails.
* **A repeated letter** (`repeated`). `7362547` in the place of the new tail is refused. So is a tail `11` beside it, although the list still passes. That isn't an order of different fields.
* **No new tail** (`lost`): refused, and the list fails.
* **Programs** (`swap_same`, `swap_differs`). Two of seven fields that depend on one coin can be asked for in either order, checked by all 6,438 orders. With two coins a client sees a difference.
* **Without Lean.** `analysis.py` checks both lists and refuses the three wrong ones. `local.rs` stops if a frozen demand is ever lost.

## 6. What is left

* **The least number of tails.** The lower bound isn't used here. REP71 to REP78 are about it.
* **P1: other starts.** A better list probably needs another start, not more time here. A long search from a different symmetry would be the next thing to try.
* **Not covered:** as in REP63, clients that choose the next field by what they have seen, results of other types than a bit, and clients that run the piece at each use. That CLeaP's generator is C6's translation is not proved.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP79Best
python3 scripts/rep79/analysis.py                              # the tables, and the 21 demands
rustc -O --edition 2021 -o /tmp/local scripts/rep79/local.rs
python3 scripts/rep79/analysis.py --before > /tmp/before
python3 scripts/rep79/analysis.py --after > /tmp/after
/tmp/local near /tmp/before 2                                  # finds the exchange, under a second
/tmp/local near /tmp/after 4                                   # none, 18 seconds
/tmp/local parts /tmp/after 1 40000 8 20 5000                  # none, 20 seconds
/tmp/local parts /tmp/after 1 20000 40 120 20000               # none, about 15 minutes
```

Machine: four cores of an Intel Xeon at 2.1 GHz, 15 GB of memory, Linux.

**Shared files changed:** none. Both modules are registered as examples, each by a file of its own. No declaration is generated. No production, CI, command or policy change.
