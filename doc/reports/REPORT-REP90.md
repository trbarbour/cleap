# Report: step REP90 (1,994 tails for seven shared fields)

27 December 2026 · Claude for Timothy Barbour · Brief [REP90](../TASK-LEAN-AFTER-928.md) · Base `@BASE@` · Lean 4.36.0 · Tests `Cleap/Tests/REP90Best.lean` · Trace [REP90](../trace/REP90.md)

## 1. Answer

**Another symmetry gives a shorter list: 1,994 tails, so 6,433 orders decide every client** of up to seven shared fields, in any nesting (`best_iff`, `best_count`). [REP79](REPORT-REP79.md) had 1,999 tails and 6,438 orders.

| | Tails | Orders |
| --- | --- | --- |
| REP63 | 2,001 | 6,440 |
| REP79, by one exchange | 1,999 | 6,438 |
| **This step, from a fresh start** | **1,994** | **6,433** |

**No claim that 1,994 is the least.** Section 4 says what was tried on this list without success.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The symmetry

REP63's list came from a start with four fields in a circle. REP63 had tried 21 symmetries, each a single renaming. Here a symmetry is a group from two renamings, and each of them may also turn the tails round.

The start that won is close to REP63's: four fields in a circle again (2, 7, 6, 3), but each step of the circle also reverses the tails. Two steps of a plain circle exchange the two fields of a pair, so a list with that symmetry has both orders of such a pair, one more than needed. That holds for this circle too. I don't know why it does better.

After the last stage little of the symmetry is left: 212 of the 1,994 tails have their turned form in the list. It isn't REP79's list with other names for a few tails either: the two have 187 tails in common.

## 3. The search, with its budget

`scripts/rep90/plan.py` states the plan, and was committed before the search ran: at most 3 hours of processor time, three stages, and a stop after the third, whatever came out.

| Stage | Runs | Time | Shortest lists |
| --- | --- | --- | --- |
| 1. Each kind of group once | 212 | 10 s each | 2,070, 2,078, 2,082 |
| 2. The 12 best groups, four seeds each | 48 | 60 s each | 2,054, 2,062, 2,066, 2,068 |
| 3. The 4 best lists, without a symmetry | 4 | 15 min each | **1,994**, 2,048, 2,054, 2,066 |

That is 2.4 hours. The list of 1,994 came from the longest of the four lists that went into stage 3, after 93 million steps of 15 minutes that did nothing for two of the others. So the length at the start says little about where a run ends. A *kind* of group is what `kind` in `plan.py` computes, so two different groups can count as one.

The stages stop by the clock. Another computer can therefore find another list. The list itself is in the module.

## 4. What doesn't shorten it

By the program of REP79 (`scripts/rep79/local.rs`), on this list:

* **No exchange of up to 4 tails** gives a shorter one. All 2,761,908 parts that could be shorter were searched to the end.
* 5,000 random parts of 8 to 20 tails can't be shorter while the others stay. After each part some of its tails were replaced, so these belong to different lists of 1,994.

These are local results of a program. **They say that this search found nothing, not that there is no shorter list.** The plan ended here, and I haven't searched longer.

## 5. How the list is checked

* **In Lean** (`passes`): all demands, one lemma for each field. REP79's local theorem isn't used, since the list wasn't made from an earlier one by an exchange.
* **Without Lean** (`scripts/rep90/check.py`): it makes the 13,699 demands anew and finds each one served. 13,444 of them are served by one tail only.

## 6. Controls

* **A lost demand** (`lost`): `12345` is the only tail that is `2345` without the field 1. Without it the list fails.
* **A tail twice** (`doubled`): the list still passes, with one tail more.
* **A rejected boundary** (`boundary`): REP79's exchange was right for the tails around it there. This list has one of its three old tails, and other tails around it. The same exchange is refused, and the list fails after it.
* **Programs** (`swap_same`, `swap_differs`): all 6,433 orders, computed for two pairs of programs with seven fields. One pair agrees and one doesn't.

## 7. What is left

* **The gap.** REP78 has 6,397 orders as a lower bound, and REP89 joins four steps to 6,398. So the least number is between that and 6,433.
* **More searching.** One run of four went far down, as in REP63. So more runs from more starts may well help. That would need a budget of its own.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP90Best                                # under two minutes
python3 scripts/rep90/check.py                                  # a second
rustc -O -o /tmp/groups scripts/rep90/groups.rs
/tmp/groups 7 0123456,0613425r 5 60 > /tmp/start                # stage 2, 2,068 tails
/tmp/groups 7 0123456 1 900 /tmp/start > /tmp/list              # stage 3, 1,994 tails
rustc -O --edition 2021 -o /tmp/local scripts/rep79/local.rs
python3 scripts/rep90/check.py --tails > /tmp/tails
/tmp/local near /tmp/tails 4                                    # none, under a minute
/tmp/local parts /tmp/tails 1 5000 8 20 200000                  # none, seconds
```

**Shared files changed:** none. The module is registered as an example by a file of its own. No declaration is generated. No production, CI, command or policy change.
