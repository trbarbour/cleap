# Report: step M69 (which unknown goes first, by the conditions that would be left)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-726.md`, M69 · base: main cf83846a, Lean 4.36.0 · experiment: `Cleap/Bridge/M69Score.lean` · tests: `M69Tests.lean` · measurement: `scripts/m69` · trace: `doc/trace/M69.md`

**The number of conditions that would be left is a poor guide to the cost of the next question. The modulus of these conditions is a good one.** This is about systems where no order takes all hidden unknowns out with rows only, so that some condition on a remainder stays.

- **The choice never changes an answer.** Two orders can't contradict each other, whatever their ends are (`ask_agree`). They differ in cost, and in whether there is an answer within the limits.
- **What predicts the cost** is the number of all remainder cases, the modulus to the power of the unknowns that are left. On two made sets it names the cheaper of two ends in 96% and 97% of the pairs. With large coefficients it is 69%. The count of conditions does so in 52% to 54%, which is close to a guess.
- **Choosing by the modulus** costs least of the four scores on all three made sets, counted where every way answers everything.
- **Asking the original rows first is cheaper still.** With small coefficients the finder alone needs a third of the work of the **best** order, and leaves 53 of 6,672 questions open. The elimination is worth its price for those: choosing by the modulus answers 52 of the 53.

**Recommendation:** for a question about one value, ask the finder on the original rows. Where it gives up, eliminate, and choose by the modulus. No rule, table, finder or default is changed by this step.

## 1. The score and the policies

Step M53 takes hidden unknowns out one after another and stops at the first condition on a remainder. Each unknown that could go next gets a score from what it would leave:

| Part | Meaning |
| --- | --- |
| conditions | conditions on a remainder |
| modulus | the modulus of these conditions, 1 if there is none |
| bits | binary digits of the largest number |
| retained | unknowns that still occur |

The brief names all but the modulus. I added it because step M45's search has modulus-many cases for each unknown that is left.

A **policy** says which part counts first. The others break ties, and then the written order. `plan` takes the best unknown, and goes on for as long as only rows are left. The plan is only a proposal. Step M53's driver runs it.

**The question** is whether `m` is a value of the first unknown. `m` is put into what is left, and step M45 goes through the cases.

## 2. What is proved

| Theorem | Says |
| --- | --- |
| `conditions_zero` | a score without conditions means exactly that only rows are left |
| `pick_least` | the choice is one of the candidates, and none has a smaller key |
| `remains_iff` | what is asked is all that is left, with every condition |
| `asked_iff` | some numbers for the other unknowns satisfy what is left with `m` **exactly when** some solution of the original rows starts with `m` |
| `ask_agree` | so the answers of two orders agree wherever both answer, for all limits |
| `ask_witness` | a point of what is left gives a solution of the original rows, with each kept number at its own place |
| `run_first`, `planned_first` | the first unknown stays if it isn't in the order |
| `derives_iff_says` | the answer is the answer for the original term, in step M29's grammar |

**The score isn't used in any of these proofs.** A bad score costs work and never an answer that is wrong.

## 3. Examples and controls

| Example | Result | Theorem |
| --- | --- | --- |
| `a ≤ 19t ≤ a + 3`, with `a ≤ 2s`, `3a - 10 ≤ 2s`, `2s ≤ a` | without `t` one condition with the modulus 19, without `s` two with 2 | `far_scores` |
| The policies on it | conditions, bits and retained take `t`; the modulus takes `s` | `far_chosen` |
| Their cost | the same answers, with 19 cases or 2 for each value that is refused | `far_answers` |
| The same with at most 10 cases | one choice answers, the other stops. A stop is never a no | `far_limited` |
| The conditions forgotten | the rows alone allow 2, which isn't a value | `careless_wrong` |
| `a = 2s` in place of the bounds on `s` | for 18 both orders give `s = 9`, `t = 1`, and 17 is no value of the term | `near_witness`, `near_values` |
| An order that takes `a` itself out | refused by `KeepsFirst`; the answer would be about `s` | `first_needed` |
| A limit on rows that no candidate meets | nothing is taken out, and the rows stay | `too_wide` |
| Equal keys | the written order decides | `ties` |

## 4. The measurement

`scripts/m69/run.sh` runs all orders and all policies on step M44's three sets, and on a new one of 300 systems, where one hidden unknown has the coefficients 0, ±1 and ±p with a prime p from 7 to 23. Only systems without a complete order are counted. Each gets the questions for the values 0 to 7. The limits are 200 rows, 256 cases and step M45's own limits. **Cost** is the cases plus the finder's steps.

I had looked at raw lines of the first set before I fixed this. After the first counts I added the number of all cases, and the comparison of ends after one link.

**Questions without an answer, and cost over all questions:**

| | 45 requests | Coefficients up to 3 | Coefficients up to 9 | Large modulus |
| --- | --- | --- | --- | --- |
| Systems without a complete order | 12 | 834 | 1,389 | 110 |
| Questions | 96 | 6,672 | 11,112 | 880 |
| Original rows, no elimination | 17; 629 | 53; 16,379 | 272; 31,372 | 12; 2,136 |
| Written order | 0; 1,251 | 105; 111,408 | 3,564; 1,009,579 | 63; 28,743 |
| Conditions first | 11; 696 | 152; 75,092 | 3,002; 730,764 | 56; 14,393 |
| Bits first | 3; 805 | 56; 82,305 | 2,529; 965,672 | 52; 24,702 |
| Retained first | 11; 696 | 152; 75,102 | 3,002; 730,764 | 56; 14,393 |
| **Modulus first** | 11; 711 | 80; 69,104 | 2,500; 814,262 | 48; 8,174 |
| Best of all ends | 0; 626 | 0; 54,601 | 2,249; 504,523 | 0; 7,011 |
| Worst of all ends | 15; 2,909 | 441; 164,147 | 4,721; 1,493,249 | 201; 44,279 |

The totals include the questions that stop, so a policy that stops early can look cheap. **Where every way answers everything** the costs are comparable:

| | Coefficients up to 3 | Coefficients up to 9 | Large modulus |
| --- | --- | --- | --- |
| Systems | 761 | 743 | 80 |
| Original rows | 13,939 | 12,272 | 1,440 |
| Written order | 96,011 | 132,995 | 16,223 |
| Conditions first | 64,598 | 83,747 | 9,305 |
| Bits first | 65,323 | 89,346 | 11,068 |
| **Modulus first** | 55,023 | 67,433 | 4,652 |
| Best of all ends | 44,495 | 64,501 | 3,705 |

**Which of two ends of a system is cheaper.** The share of pairs that a score puts in the right order, where it isn't equal for both. An end without an answer counts as dearer.

| | Up to 3 | Up to 9 | Large modulus |
| --- | --- | --- | --- |
| Conditions | 52% | 53% | 54% |
| Bits | 47% | 47% | 45% |
| Modulus | 51% | 50% | 56% |
| Retained | 73% | 77% | 70% |
| **All cases** | **96%** | **69%** | **97%** |
| After one link only: conditions | 57% | 57% | 53% |
| After one link only: modulus | 96% | 64% | 94% |

The modulus alone says little about ends of different length, since each unknown that is left multiplies the cases. After one link the same number of unknowns is left everywhere, and there it decides.

**The questions that the original rows leave open:**

| | 45 requests | Up to 3 | Up to 9 | Large modulus |
| --- | --- | --- | --- | --- |
| Open | 17 | 53 | 272 | 12 |
| Answered with conditions first | 15 | 52 | 209 | 11 |
| Answered with bits first | 15 | 53 | 260 | 12 |
| Answered with modulus first | 15 | 52 | 253 | 11 |
| Answered by some order | 17 | 53 | 264 | 12 |

**Large coefficients are the other obstacle.** Many stops come from step M45's limit of 1,000 for a coefficient, and not from the cases. The bits help there: with coefficients up to 9 that policy has 656 such stops, against 1,000 with the modulus first and 1,592 with the conditions first.

**The written order is the best policy on the 45 requests**, where only 12 systems count. It leaves no question open.

**Checks of the runs.** The script makes each chain, score and choice again with its own code. It puts each solution into the original guards. Where the answer is no, no order says yes, and a search through hidden numbers up to 8 finds no solution. All 7,881 ends agree.

This is a finite computation on generated systems. It says nothing of real queries. No times were measured.

## 5. What this suggests

- **P1. The finder on the original rows comes first**, for a question about one value. An elimination pays only where that gives up, or where what is left is wanted for its own sake.
- **P2. Choose by the number of all cases**, with a bound on the coefficients. A candidate above step M45's limit of 1,000 should come last, since it is refused anyway.
- **P3. Fix one remainder at a time.** The cases are the cost, and the step M61 of the last round studies how to look at fewer of them.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M69Tests`; `scripts/m69/run.sh DIR` (about five minutes after `lake build`).

**Run locally**, all with exit code 0, on Lean 4.36.0 and main cf83846a with this step: `lake build --wfail` (2,361 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the script. **Left to CI:** `scripts/test-checks.sh a` to `d`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M69Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M69Tests`. **Finite checks, not proofs:** section 4, where the program runs as compiled code.

**Open:** that no score bounds the cost from above is shown only by examples. Values above 7 weren't asked.
