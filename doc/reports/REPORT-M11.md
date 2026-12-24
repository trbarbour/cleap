# Report: step M11 (guards that stay undecided, three more cures)

24 December 2026 · brief: `doc/TASK-M11.md` (PR 404) · new modules: `Cleap/Bridge/M11Edges.lean`, `M11Trial.lean`; the search is in `M9Cases.lean` · client: `M11Client.lean` · tests: `M11Tests.lean` · trace: `doc/trace/M11.md`

**Status: M11.1 to M11.3 complete. T1 to T6 pass.** Of 50,000 generated systems, 4,958 were open after step M10 and 1,304 are now. No answer and no "no" changed.
- **Near the root:** no definition or statement changed. One reply's wording did, in `NegTable.lean` (section 5).
- **Axioms:** `propext` and `Quot.sound` only, pinned in `M11Tests`.
- **What to read first:** finding F1, where the brief's T2 expects something that can't happen, and proposal P1, a small change that would answer most of what the budget now leaves open.

## 1. What the replies say now

`2a + 5 ≤ 2b` with `b ≤ a + 2`:

```
certified: no result at this input, by the rule guardsClash (tree guardsClash(cycle of 2 differences); every total output excluded)
reason: the guards contradict one another: a + 2 ≥ b (guard 2), b ≥ a + 3 (guard 1 divided by 2); together a ≥ a + 1
```

`1 ≤ a`, `c + a ≤ d`, `d ≤ c` (`later` of `M10Client`):

```
reason: the guards contradict one another: d ≥ c + 1 (guard 2 and the lower bounds after 4 rounds), c ≥ d (guard 3); together d ≥ d + 1
```

`3 ≤ a + b + c` with each at most 1:

```
has a result: 2, with a = 1, b = 1 and c = 1
```

(The result is `a + b`.) `4 ≤ a + b + c` with each at most 1 has none, and stays open with the reason that it had.

## 2. The measurement

The three sets of `REPORT-M10`, generated again from the same seeds. "Changed" compares the whole outcome with that of step M10: the numbers of a witness, and every node and place of a certificate. The solver Z3 was run outside this repository.

| | A | B | C | All |
| --- | --- | --- | --- | --- |
| Systems | 20,000 | 20,000 | 10,000 | 50,000 |
| Open after M10 | 2,854 | 945 | 1,159 | 4,958 |
| Open now | 542 | 336 | 426 | 1,304 |
| Outcomes of M10 that changed | 0 | 0 | 0 | 0 |

**By part.** Each row is beyond the ones before.

| Part | A | B | C | All |
| --- | --- | --- | --- | --- |
| M11.1, division: "no result" | 99 | 0 | 101 | 200 |
| M11.3, four rounds: "no result" | 47 | 8 | 52 | 107 |
| M11.2, trial for three: an answer | 2,166 | 601 | 580 | 3,347 |

- **Z3 finds no solution for any of the 17,157 systems that are refuted.**
- **D8:** 107 is more than 30, so M11.3 was built. One round gives 86, two 99, four 107 and eight 109. An edge for each bound itself, beside those that use it, adds nothing.
- **What is still open:**

| Reason | Systems | With a solution |
| --- | --- | --- |
| Points used up | 484 | 269 |
| Too many ways | 339 | 81 |
| Still climbing | 294 | 0 |
| Three unknowns or more | 187 | 36 |

**Cost.** The test modules of steps M8 to M10 take as long as before (24, 24 and 25 s). M7Tests took 15 s instead of 12, on a machine that was also busy with other modules. Compiled, the search takes about as long on systems that M10 refuted; on the 4,958 that it left open and the 338 that its trial answered, it takes 5.7 s instead of 2.1, so 1 ms each. In the kernel an open system with three unknowns takes about 0.4 s.

## 3. Which trial (M11.2, D4 and D5)

The budget was fixed before the comparison: 200 turns, that of M10's trial. The systems are the 3,534 that M10 leaves open for three unknowns, of which 3,383 have a solution. "Capped" is the family of the review, `d ≤ a + b + …` with each unknown at most 3. It has 288 systems with three unknowns and 1,536 with four, and each has a solution. "Weighted" is 600 systems of one guard with coefficients 1 to 3 and caps up to 150, each with a solution.

| Trial | A, B, C | Points checked | Turns | Capped, 3 | Capped, 4 | Weighted |
| --- | --- | --- | --- | --- | --- | --- |
| One raised, then two at a time | 3,347 | 32,212 | 33,624 | 252 | 1,156 | 486 |
| All vectors by growing total | 2,503 | 263,057 | 266,178 | 249 | 1,081 | 107 |
| The least raises by growing total | 3,288 | 37,241 | 39,293 | 288 | 1,532 | 368 |
| First and third taking turns | 3,340 | 38,110 | 39,733 | 288 | 1,510 | 495 |
| **First, then third (built)** | **3,347** | 34,894 | 36,288 | 288 | 1,511 | 490 |

- **"All vectors" can be read in two ways.** Taken literally most vectors don't make up what the guard lacks, or raise more than it needs. The third row keeps only the raises that are enough and of which none could be one less. It finds more, with a seventh of the points.
- **The rule of D5 alone would choose the first row**, the simplest within a tenth. But it can't pass T3, since `3 ≤ a + b + c` with each at most 1 needs all three. The last row has the most witnesses on the measured systems, equal with the first, and passes.
- **The counts 252 and 1,156 are the ones that the review reached by hand** for witnesses on at most two unknowns.

## 4. Findings

**F1. A wrong rounding doesn't refute a system that has an answer.** T2 expects it to. Rounded down, `2a + 5 ≤ 2b` becomes `a + 2 ≤ b`, which is weaker than the guard. So one direction of the theorem fails, and refutations are lost, but nothing false is said. What does refute a system with an answer is "the quotient and one more" for an exact multiple: `2a + 4 ≤ 2b` would become `a + 3 ≤ b`. The tests have both mutants.

**F2. Division changes the edges and nothing else.** Raising an unknown by what a guard lacks rounds up already, so the climb and the ways to share are the same for the divided guard.

**F3. A bound after more rounds never makes an edge lighter.** So the check has one vector, the last, and no list of rounds. A certificate can't ask for another number of rounds, because there is nowhere to write it (T5).

**F4. `2a = 2b + 1` is now refuted without the rule `parity`.** Two tests used it as the example that stays open. `M11Client.odd`, `2a + 1 = 2b + 2c`, has taken its place in the test of a rule that is left out.

## 5. Choices made, and disagreements

- **The finder looks among M10's edges first**, then among all. So every certificate that M10 found is found still, the same one (criterion 1). `cycleIn?_isSome` says that the finder is still exact.
- **The second trial comes after the first**, and only where some guard pushes up three or more. `searchMore_of_found` and `searchMore_refuted` are the two halves of D6.
- **A requested value gets the trial too**, where before a system without a guard for two unknowns wasn't searched at all.
- **The list of least raises is cut after 400 vectors.** So `100 ≤ a + b + c` with each at most 40 stays open, though it has an answer (P2).
- **One text changed in `NegTable.lean`.** The reply for such a witness said "the ways to share between two of them", which is false for three. It says "ways to share between them". The brief lists no change there.
- **T2** is as in F1.

## 6. Replies that changed

| Where | Before | Now |
| --- | --- | --- |
| `M7Client.parity` | undecided, still climbing | no result, a cycle of two differences |
| `M8Client.threeUp` at 1 | undecided, three pushed up | a result, with `c = 1` |
| `M10Client.later` at 1 | undecided, still climbing | no result, a cycle of two differences |
| Every witness by shares | "the ways to share between two of them" | "ways to share between them" |
| `A5Tests` (inventory) | | what counts as a difference |

## 7. Proposals

| # | Proposal |
| --- | --- |
| P1 | **Where the 100 points are used up, let the cases that are left take turns in the trial**, each as a list of its own. I ran this outside the library: it finds an answer for 216 of the 481 systems that M10 left open for this reason, out of 268 that have one. Kept as one list, as now, they give 5. It is one line, needs no certificate, and would run in more cases than the trial does now. |
| P2 | Let the trial use the upper bounds that the guards give for single unknowns, so that large equal shares such as 40, 40 and 20 are reached. |
| P3 | No certificate for three unknowns yet: only 151 of the 50,000 systems would need one. |
