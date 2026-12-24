# Report: step M15 (one sum that excludes a requested value)

24 December 2026 · brief: `doc/TASK-LEAN-AFTER-451.md`, M15 (PR 452) · base: main e9da3fd · prototype: `Cleap/Bridge/M15Sum.lean` · clients: `M15Client.lean` · tests: `M15Tests.lean` · measurement: `scripts/m15` · trace: `doc/trace/M15.md`

**The gain that step M13 measured is real, and it can be had with a small checked certificate.** Of the 900 requests that every table leaves open, elimination finds a sum for 839, and three more fall to a supplied one. Each of the 842 is now a theorem that Lean's kernel accepts, in 30 ms at the median.

**One thing stands in the way of simply adding the certificate to `valueClash`: that rule would then claim too much.** Its replies "no rule of the table applies" would be wrong, since a sum may exist where its search counts as exact today (F1).

No rule, table, certificate or default is changed by this step. Whether to add the certificate is Tim's decision (section 7).

## 1. The check (M15.1)

A request has an environment `ρ`, a term `e` and a value `v`. The check builds the rows from these three itself, with `valueSystem ρ e v`:

1. the guards, in their order;
2. the result is at most `v`;
3. the result is at least `v`.

A certificate is a list with one multiplier for each row. The check adds the rows up, each times its multiplier. It accepts if no unknown is left with a negative coefficient and the constant is positive: then the rows can't all hold for natural numbers.

| Asked for | Where |
| --- | --- |
| What the rows say | `valueCons_rows`: the last two hold exactly where the result is the requested number. `rows_one` shows the four rows of `pinned` |
| Dimensions | `valueSystem_length` (each row is over all unknowns); `combine_none_length` (one multiplier for each row) |
| Signs | `combine_none_negative`; `negative_unsound` shows the solution that a negative one would exclude |
| The bound zero | the check reads the point zero only, and takes no bound from the certificate |
| Soundness | `valueSumOk_excl`: with `Total v`, only `¬ Derives ρ e v`. It is `valueSumTree_excl` at a tree of one node (`refutesSum_one`) |
| The reason of a refusal | `why?`, which agrees with the check (`why?_none`) |

**An equation that isn't read.** `valueSystem` reads the result where it is one private number, perhaps with a constant. Otherwise its rows are the guards alone. A sum of those is still sound, but it is about every value and belongs to `freeN`, so the check refuses it as `unread` (`unread`, `unread_guards`).

**The type of a certificate names its request**: `SumCert ρ e v`. So it can't be put in a store whose key is the guards. `pinned_has` shows that this matters: 1 is excluded, and the guards of `pinned` have a solution.

## 2. The controls (M15.2)

`pinned` says `u + v + a ≤ w` and `w + a ≤ u + v + 1`, with the result `a`. Its certificate at 1 is `[1, 1, 0, 2]`.

| Control | Result | Evidence in `M15Tests` |
| --- | --- | --- |
| `pinned` at 1 | excluded | `pinned_one`, `closed` |
| `pinned` at 0 | a result, with all unknowns 0; no list at all is accepted there | `pinned_zero`, `pinned_zero_none`, and the reply |
| The certificate of 1 at 0 | refused: the sum says `-1 ≤ 0` | `other_values` |
| The same at 2 and 3 | accepted, so a proof there too | `other_values` |
| A changed guard (`+ 2`) | refused at 1, which is a result; accepted at 2 | `changed_guard` |
| A changed environment (`+ k`, `k` public) | accepted for `k` = 0 and 1, refused for 2, where 1 is a result | `changed_environment`, `retried` |
| Wrong length, a negative multiplier, exchanged or changed ones | refused, each with its reason | `malformed` |
| The result `a + b` | refused as `unread` | `unread` |
| Without `valueClash` in the table | not tried | `off`, `after_off` |
| An answer of the table | kept with its certificate or its numbers, also where a sum exists | `kept`, `after_old` |

`after` runs the experiment beside a table's reply, only where that is open and the table has `valueClash`. That it keeps every earlier answer is a theorem for all requests (`after_old`), so there is nothing to sample. A value with a derivation is never excluded, whatever a proposer says (`after_of_derives`).

## 3. The 100,000 requests (M15.3)

The sets A, B and C of step M13, each system asked for 0 and 3. The totals of `REPORT-M13` are found again: 1,763 open without `freeN`, 720 closed by it, 143 more by elimination, 900 left in 627 systems. `scripts/m15/residual.tsv` has one line for each of the 900, with its certificate or its numbers.

| Set, value | Open | One sum | By cases | A result | Left |
| --- | --- | --- | --- | --- | --- |
| A, 0 | 258 | 236 | 0 | 3 | 19 |
| A, 3 | 170 | 147 | 2 | 3 | 18 |
| B, 0 | 121 | 120 | 0 | 0 | 1 |
| B, 3 | 113 | 109 | 0 | 2 | 2 |
| C, 0 | 121 | 114 | 0 | 2 | 5 |
| C, 3 | 117 | 113 | 0 | 1 | 3 |
| **All** | **900** | **839** | **2** | **11** | **48** |

**Three of the 48 have a sum that elimination missed** at its limit of 5,000 combinations: `A:12374` at 0, and `A:18771` at 0 and 3. I took the multipliers from Z3, and the check accepts them (`supplied.tsv`). Of the other 45, by Z3, 37 have a solution that no search finds, and 8 have solutions in fractions only, so no sum excludes them.

**Two figures of `REPORT-M13` need a correction.** It counted every refutation with one node as a sum. The library's own search can also end with one node, a cycle or a climb, and that runs first there.

| | `REPORT-M13` | Of these, a cycle or a climb | A sum over raised bounds | A sum at zero, as here |
| --- | --- | --- | --- | --- |
| By elimination | 840 | 81 | 0 | 839: the other 759, and 80 of the 81 |
| By pairs | 120 | 81 | 39 | 22 |

So **pairs find 22 of the 839, not 120.** The conclusion is the same and stronger: elimination does nearly all the work. The request where the two totals differ is `A:18771` at 3, one of the three above.

**Every certificate reads the equation**: without its last two multipliers none of the 839 refutes anything (`check.py`). They are about one value, not about the guards.

**The limit matters more here than for the guards alone**, since the equation adds two rows. For 20 of the 143 requests that `freeN` closes by elimination, elimination with the equation finds nothing, though the same sum with two zeros would do. So a rule with this certificate doesn't replace `freeN`.

## 4. Checked again, three ways

| Way | What it covers |
| --- | --- |
| The rows from the request against those of the text of the system | all 1,763 open requests (`Measure.lean`, `same`) |
| `check.py`, whole numbers in Python, which builds the rows from the text and shares no code with Lean | the 839 sums and the 11 results |
| Z3, for whole numbers and for fractions | all 900. It agrees with every outcome |
| `Replay.lean`: a theorem `¬ Derives …` for each | the 839 sums and the 3 supplied ones, with `propext` and `Quot.sound` only |

## 5. Size and cost

| | Median | 99th percentile | Largest |
| --- | --- | --- | --- |
| Kernel, for one theorem (ms) | 30 | 48 | 60 |
| Nodes of the proof, the request repeated in it | 1,089 | 1,377 | 1,401 |
| The same with sharing | 438 | 544 | 552 |

A certificate has 4 to 7 numbers. The largest is at most 8 for 687 of the 839, and 14,256 once. In five certificates both rows of the equation have a multiplier; one signed number for the equation would do, but would need a rule of its own for its sign.

**Compiled, for the 900** (microseconds, library code at `-O0`): elimination takes 20 at the median to propose and 2 to check, at most 3,271 and 22. Pairs take 173 and 2,580, at most 1,733 and 8,233. Pairs make up to about 2,000 proposals, and `valueSumOk` builds the rows again for each; a rule should build them once.

These are times of one machine with 4 cores, the compiled ones with four runs beside each other.

## 6. Findings

**F1. `valueClash` can't take the certificate without a stricter claim of exactness.** `chased` says `u + a ≤ w` and `w ≤ u`, and is asked for `a = 1`. No guard can be shared out, so the search counts as settled and the reply is "no rule of the table applies (the checker is exact for the table at this input)". Yet `[1, 1, 0, 1]` excludes 1 (`chased_exact`). Today that reply is right, since no certificate of the table does it. With sums among the certificates it would be false, and the library's proof of exactness would fail to compile. Of the 1,763 open requests 203 have that reply, and 196 of them have a sum.

`noSum` is a condition that does suffice: the search has numbers that satisfy the guards and the equation (`noSum_exact`).

**F2. The library's search already refutes 81 of the 900, and the result is dropped.** With the equation beside the guards it ends at once in a cycle (53) or a climb (28). `valueTree?` returns only trees that begin with a split, and leaves single leaves to other rules. No rule reads a cycle or a climb with the equation where `valueClash` doesn't find it. `chased_cycle` is the smallest example. The sum covers 80 of the 81, so this needs no rule of its own if the sum is added.

**F3. The equation is read only where it is a difference.** That limit is for cycles. A sum has no need of it: a result such as `a + b` could have its two rows too. `pinnedSum` is an example that stays open for this reason alone. None of the 100,000 requests has such a result, so I have no measure of what it would bring.

## 7. What a rule would need

The smallest change to the interface, if Tim wants it. Nothing of it is done here.

| Part | Change |
| --- | --- |
| Certificates | One constructor in `ValCert` and one in `LineCert`, a list of whole numbers, under the root `valueClash`. No new root, so no table changes |
| Scope | "this value is excluded". So the search for "no result" never sees it |
| Check and soundness | `valueSumOk` and `valueSumOk_excl`, as they are |
| Search | After the two that `valueClash` has, so every certificate of today stays. Inside one table a later rule may lose its turn to it: `freeN` comes after `valueClash` in the tables measured, and with elimination it closes 863 of the open requests, of which 843 have a sum with the equation too. Trying the sum only after the whole table is open, as `after` does, avoids that |
| Exactness | Stricter (F1): settled, and `noSum` or no equation read. Some replies would say "no certificate found" where they say "no rule applies" today |
| Text, reader and writer | A row of the inventory, the text of the certificate, and the places in `NegTableGen` that read and write certificates |
| Proposer | Elimination with a limit. Step M14 works on one. With pairs alone 22 of the 839 are found |

**Recommendation: add it, after step M14 has settled a limit for elimination, and tried only where the table is open.** It closes 839 of 900 requests that nothing answers now, at 30 ms for a proof. Without elimination it isn't worth a constructor.

## 8. Choices made

- **An equation that isn't read is refused**, though a sum of the guards alone would be sound.
- **"Open" includes "no rule applies"**, not only "no certificate found". Otherwise 94 of the 839 would never be tried.
- **The proposers are tried one after the other**, the next only where nothing was accepted (`find?`).
- **`elim`, the generator and the tables are copies** of those of `scripts/m13`, as the plan asks.

## 9. Checks, trusted inputs, and what is open

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`. The measurement: `scripts/m15/run.sh DIR`, `python3 scripts/m15/check.py DIR --z3`, `scripts/m15/replay.sh DIR`, half a minute to a minute each. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`, and the self-tests and type check of the integration scripts, none of which this step touches.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M15Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for the theorems. **Only measured:** the counts and times, which rest on Lean's compiler and on `scripts/m15`. That 37 requests have a solution, and 8 only one in fractions, rests on Z3, which is not in the repository. No theorem uses it.

**Open:** the 45 requests that no sum excludes and no search answers; what F3 would bring; and whether real queries look like the generated ones.
