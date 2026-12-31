# Report: step REP192 (absent lists of three and four fields)

31 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-LEAN-AFTER-1570.md` (PR 1635) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Lean 4.36.0 · Modules `Cleap/Bridge/REP192Full.lean`, `Cleap/Bridge/REP192Names.lean`, `Cleap/Tests/REP192Search.lean`, `Cleap/Tests/REP192Four.lean` · Trace [REP192](../trace/REP192.md)

## 1. Answer

**All 72 cases are excluded.** No table for six fields lacks just a list of three fields and a list of four (`three_four`). In the common wording of steps REP191 to REP194:

| Common fields | Lists | Statement | Evidence |
| --- | --- | --- | --- |
| 1 | 12 | `Only 3 4 1 []` | six new certificates |
| 2 | 36 | `Only 3 4 2 []` | step REP150, `no_near` |
| 3, the whole shorter list | 24 | `Only 3 4 3 []` | step REP150, `no_near` |

So 60 of the 72 cases were already in main, which the brief didn't say. The owner of REP191 noticed it. Without a common field the two lists would need seven fields, so there are no other cases.

The statements are for six fields of any type. They say which pairs of lists a *face* can lack. No bound for seven fields changes: 6,400 to 6,427.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Coverage

`counted` lists the names that the second list can have: 12, 36 and 24, and these are all 72 with four fields. `covered` and `classes`: the twelve are six up to reading all tails backwards, and none of the six can be left out.

## 3. A smaller search for the kernel

`Cleap/Bridge/REP192Full.lean` is for two absent lists that are known. A state is three numbers with a bit for each demand: it is full, or has room for one more word at most, or for two. A word can be new exactly if its mask shares no bit with the first number. So one comparison refuses a word, and three operations add one. The earlier searches look at the six demands of a word one by one.

`refutes_sound` holds for any two lists and any number of fields for which the words are numbered. The lists can also serve the same demand, which step REP150's search doesn't allow.

| Search | Time for a step in the kernel, six fields |
| --- | --- |
| step REP186, `refuted₃` | about 4 ms |
| step REP150, with lessons | about 1.5 ms (its report) |
| **step REP192** | about 0.3 ms, and 10 s once for each theorem |

The first and the last row are single runs with certificates of 3,000 to 48,000 steps on the same machine.

## 4. The certificates

`scripts/rep192/search.rs` finds all six in 13 seconds. It looks one word ahead at all open demands, and leaves out each step that the refutation doesn't need. They have **82,534 steps**, from 10,879 to 19,544. The first attempt, with step REP186's program, had found only 3 of the 38 classes of all 72 cases with its limit of 6,000 steps. That limit proves nothing about the others.

The kernel checks them in three theorems of 17 to 18 seconds each, two lists in each, within the plan's 20. The module takes 62 seconds and 4.4 GB.

## 5. Controls

* **A wrong count** (`one_more`, `one_fewer`): two words serve each of the six demands of `0, 3, 4, 5`. If one of these counts is 3 or 1 instead, the certificate for this list proves nothing.
* **What this control doesn't say.** For some other counts the certificate still ends, for example with one word more at five of the six demands of `0, 1, 2`. That is no mistake: it doesn't use these counts, so it proves a little more.
* **Another list** (`not_other`): the certificate for `0, 3, 4, 5` fails for `0, 3, 5, 4`, for `3, 0, 4, 5`, and without its last step.
* **Five fields are too few** (`five_fields`): then a table can lack `0, 1, 2` and `0, 2, 3, 4`.
* The search program finds a table for `0, 1, 2` and `3, 4, 5`, a pair that step REP150 proved possible.

## 6. What is left

For this step nothing. The plan's failure case didn't occur. Next is the join of steps REP191 to REP195. It should keep one copy of the wording: `rename`, `common`, `label` and `Only` are also in REP191, because each step starts on its own.

## 7. Plan, written before the measurements

* **Baseline.** Step REP150's `no_near` already excludes the lists of four fields of which one or two aren't in `p`: 24 + 36 of the 72 cases. The 12 with one common field are open.
* **Scope.** Prove those 12, and state all 72 in the common wording `Only`. A search that reaches its limit proves nothing.
* **Checker.** Two absent lists that are known need no sets of open lists. So a state can be three numbers, and a word is refused by one comparison.
* **Budget.** At most 20 seconds in the kernel for each theorem, and at most 5 minutes for all of them.
* **Failure.** If a class has no certificate within the budget, the report names it and `Only` isn't claimed.
* **Controls.** The same certificate with a wrong count at one deletion; a table that shows that the search doesn't refute what is possible.

The searches with step REP186's program and trial runs of the new check came before this plan. The final certificates and their times came after it.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail Cleap.Tests.REP192Four`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The full build and the self-tests are left to CI.

```text
lake build Cleap.Tests.REP192Four

rustc --edition 2021 -O -C target-cpu=native -o /tmp/search192 scripts/rep192/search.rs     # only to find the certificates again
/tmp/search192 < scripts/rep192/pairs.txt | python3 scripts/rep192/write.py
```

**Shared files changed:** none. No declaration is generated. No production, CI, command or policy change.
