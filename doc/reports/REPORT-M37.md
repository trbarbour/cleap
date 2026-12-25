# Report: step M37 (one useful remainder without the whole period)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-588.md`, M37 (PR 625) · base: main e246aad, Lean 4.36.0 · model and proofs: `Cleap/Bridge/M37One.lean` · tests: `M37Tests.lean` · measurement: `scripts/m37` · trace: `doc/trace/M37.md`

**One remainder can be proved by itself, for the price of one value and whatever the period is. For rules that exclude every value of a remainder, one theorem then covers endlessly many values. None of the recorded requests has such a remainder with a period above 1, so for those it saves nothing over step M28.**

- **Exact:** for the values `r + P·t` the claim says for which `t` the rules exclude, and it misses none.
- **Periods:** the ones that are large enough for some rules are exactly the multiples of one least period. That it is the least can be checked.
- **Cost in Lean's kernel:** 21 to 23 ms at every period from 8 to 10¹² in the family of the brief. The whole set takes 53 ms at period 8 and 3.3 s at 512.
- **No positive claim:** a value outside the class, or one that the rules don't exclude, gets an answer that says just that.

No rule, table, certificate or default is changed, and nothing is cached.

## 1. The statement

`g` are the rules of a derivation. A `Class` is a period `P` and a remainder `r`, with a proof of `r < P`, so a period 0 can't be written down. `one` runs the rules once on the rows of `r + P·t`, with `t` as one more unknown, as in step M28.

| `one` returns | What it means | Theorem |
| --- | --- | --- |
| a span `S`: no `t`, all, from one on, or up to one | `t` is in `S` **exactly where** M23's check accepts some derivation with these rules for the value `r + P·t` | `one_iff` |
| the span "all" | returned **exactly where** the rules exclude the whole class | `one_all` |
| an error at the step of the constant | `P` isn't large enough for these rules. Nothing is said about any value | `one_error` |
| any other error | the rules can be used at **no** value, of this class or another | `one_error` |

**For a client**, `checkOne` checks a claim about one class. `value_of_one` turns it into `¬ Derives …` for a value whose remainder and quotient fit. `Checked.ask` is the same as a function with three answers:

| Answer | Meaning |
| --- | --- |
| excluded | with the proof |
| other class | the claim isn't about this value |
| not excluded | the value is in the class, and no derivation **with these rules** excludes it (`Checked.missing`). Other rules may |

`uncovered_of_derives`: no accepted claim covers a result.

Taking all remainders gives M28's set again (`one_reach`).

## 2. Large enough, and least

**Whether a period is large enough depends on the rules and not on the remainder** (`enough_one`). Two such periods can be added and subtracted (`enough_comb`), so all of them are the multiples of the least one (`enough_iff`). `isLeast` checks this for a given period by trying its divisors only.

Three things are easily confused here:

| Property | Example in `M37Tests` |
| --- | --- |
| Large enough: all that a claim needs | 6 for the even values of `w + 2u + 2v = 7`. Each class is then a third of one by 2 (`larger`) |
| The least for the rules | 2 there. 1 and 3 are refused (`not_dividing`, `evens_periods`) |
| The least for the **values** | another matter: two sets of rules both exclude exactly the values from 8 on. One has a division and needs an even period, the other needs none (`least_of_rules`) |

M28's estimate, the product of the divisors, is large enough and can be far from the least: 600 against 20 for A:13958.

## 3. Examples and controls

| Case | Result | In `M37Tests` |
| --- | --- | --- |
| `w + 2u + 2v = 7`, remainder 0 by 2 | all even values excluded by one claim | `evens_excluded`, `asked` |
| Remainder 1, which has the results 1, 3, 5, 7 | the rules exclude nothing, and the claim "all" is refused | `odd_class` |
| Results and excluded values in one class | with other rules: 9, 11, … excluded, 5 and 7 not. A claim that has 7 is refused | `mixed_class`, `seven_uncovered` |
| Periods 1 and 3, which 2 doesn't divide | refused, with the division that fails | `not_dividing` |
| Rules that fit at no value | the other kind of error | `useless` |
| 7 changed to 8 in the request | the claim about the even values is refused, and 2 is a result. The odd ones are excluded now | `changed_request` |
| A:13958 | the remainder 0 by 20 covers the value 0 **only** | `far_periods` |
| `x + m·u = m + 1` for `m` = 2, 5, 12, 128 | the least period is `m`. All multiples of `m` are excluded. The remainder 1 has results | `line_periods` |
| The same with `m` = 10¹² | checked at once. The set of all remainders would have 10¹² parts | `huge` |

**The first boundary is A:13958.** In REPORT-M32 I wrote that a theorem about one remainder would cover endlessly many values. That holds where the span is "all" or "from one on". Here it is "up to 0", so the claim is worth no more than the single value.

**The other recorded requests don't gain either.** Of the 852 recorded derivations about a value, 848 have the period 1 (REPORT-M28, section 5), so one remainder is M28's whole set. The other four have the periods 2, 2, 4 and 20, and in each of them a remainder has at most one value (`M28Tests.sets`).

## 4. The kernel

Medians of five runs in milliseconds, on one machine. "Use" is the theorem about a value from a claim that was checked before.

| Request | One value, own derivation | One remainder | Use | All remainders | Use |
| --- | ---: | ---: | ---: | ---: | ---: |
| A:13958, period 20 | 47 | 45 | 0.5 | 284 | 0.7 |
| `m` = 2 | 18 | 18 | 0.3 | 22 | 0.4 |
| `m` = 8 | 24 | 23 | 0.5 | 53 | 0.5 |
| `m` = 8, for the value 800 in place of 0 | **100** | 23 | 0.5 | 52 | 0.5 |
| `m` = 32 | 24 | 23 | 0.5 | 161 | 0.7 |
| `m` = 128 | 23 | 22 | 0.4 | 623 | 0.7 |
| `m` = 512 | 25 | 23 | 0.5 | 3,332 | 0.9 |
| `m` = 10¹² | 22 | 21 | 0.4 | not possible | |

**A single derivation gets dearer with the value**, since the kernel counts a requested number up in ones. A claim about a class doesn't.

**Size of the proofs**, as nodes written out, and different nodes among them. The request is counted in each.

| Request | One value | One remainder | All remainders |
| --- | ---: | ---: | ---: |
| A:13958 | 4,969 / 426 | 2,977 / 323 | 3,145 / 342 |
| `m` = 8 | 1,601 / 213 | 1,109 / 180 | 1,133 / 187 |
| `m` = 128 | 1,601 / 213 | 1,109 / 180 | 2,573 / 307 |
| `m` = 512 | 1,601 / 213 | 1,109 / 180 | 7,181 / 691 |

A claim is smaller than a derivation because the rows are left out.

**When does which pay?** No assumption about the requests is needed beyond two counts: `n` different values are asked for, and they lie in `c` classes that have a use. A value that is asked for again needs no new theorem.

| Way | Cost |
| --- | --- |
| Single derivations | `n` · one value |
| One claim for each class that is met | `c` · one remainder + `n` · use |
| All remainders at once | the set + `n` · use |

- **One class against single derivations:** the first value is a tie, and from the second different value **in the same class** the claim is cheaper. With one value in each class nothing is gained.
- **The set against claims for each class:** the set is cheaper once enough different classes are met: 2 for `m` = 2, 3 for 8, 8 for 32, 29 for 128 and 149 for 512. From 8 on these are between 23% and 38% of the classes.
- **For A:13958** neither pays, since only one value is covered at all.

## 5. What I'd do

1. **Use `checkOne` where a client asks for several values of one class and the period is large.** Up to a period of about 8, M28's whole set is as good and simpler.
2. **Give the claim its span to read.** "All" and "from one on" are worth stating as a theorem of the request. "Up to one" is not.
3. **Nothing needs to be adopted now.** The recorded requests give no reason to. Whether a table should state such a theorem is still a question for a design round, as in REPORT-M32, section 6.

## 6. Acceptance and trust

| Brief | Evidence | Kind |
| --- | --- | --- |
| Exactly when the rules establish exclusion on the class | `one_iff`, `one_all`, `one_error` | theorems |
| How a client checks one value, and no claim outside | `value_of_one`, `Checked.ask`, `Checked.outside`, `uncovered_of_derives` | theorems and types |
| Sufficiency against minimality | `enough_iff`, `isLeast_iff`; section 2 | theorems; examples in the kernel |
| One remainder, the set and single derivations, for A:13958 and the family | sections 3 and 4 | examples in the kernel; measurements |
| Nondividing period, wrong remainder, changed premise, a class with results | section 3; the script has the kernel refuse the first three once more for A:13958 and each `m` | examples in the kernel |
| Proof size and break-even | section 4 | counts and measurements |

**How sure the times are:** five runs in turn, on one shared machine with four cores. Most lie within 15% of their median, and the worst is 54% above it. The ties are within that error, and the other conclusions rest on larger differences. The counts of classes at which the set wins would move with the machine.

**Trusted:** Lean's kernel. The examples use `decide +kernel`. No search takes part.

**Not claimed:** that the least period of the rules is that of the values, or that a client asks for values in this pattern.

## 7. Checks

**To repeat the measurement**, after `lake build`: `scripts/m37/run.sh DIR`, half a minute. It runs under the project's own Lean settings (`lake lean`).

**Run locally**, all with exit code 0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`. **Left to CI:** the groups of `scripts/test-checks.sh`, and the self-tests of the integration scripts, none of which this step touches.

**Shared files touched:** `Cleap/Bridge/AuditAllImports.lean` and `Audit/InventoryExamples.lean`, regenerated by `lake exe inventory --write`.
