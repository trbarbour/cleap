# Report: step M10 (guards that stay undecided, two cures)

23 December 2026 · brief: `doc/TASK-M10.md` (PR 382) · new module: `Cleap/Bridge/M10Edges.lean`; the trial is in `M9Cases.lean` · client: `M10Client.lean` · tests: `M10Tests.lean` · trace: `doc/trace/M10.md`

**Status: M10.1 to M10.3 complete. T1 to T6 pass.** The eight systems of the brief's table have the results that it asks for.
- **Near the root:** nothing changed.
- **Axioms:** `propext` and `Quot.sound` only, pinned in `M10Tests`.
- **What to read first:** the measurement in section 2. Of the systems refused for "three unknowns", about 96% have a solution, so a certificate for them would answer few.

## 1. What the replies say now

`1 ≤ a + b`, `c + a ≤ d`, `d + b ≤ c`, which M9 left undecided:

```
certified: no result at this input, by the rule guardsClash (tree guardsClash(tree of 3 nodes, 2 cases refuted); every total output excluded)
reason: every case is refuted:
  guard 1 lacks 1 at a = 0, b = 0, c = 0 and d = 0, shared between two private unknowns in 2 ways, each refuted:
    from a = 1, b = 0, c = 0 and d = 0 on, the guards contradict one another: c ≥ d (guard 3 and the lower bounds), d ≥ c + 1 (guard 2 and the lower bounds); together c ≥ c + 1
    from a = 0, b = 1, c = 0 and d = 0 on, the guards contradict one another: d ≥ c (guard 2 and the lower bounds), c ≥ d + 1 (guard 3 and the lower bounds); together d ≥ d + 1
```

`c + a + 1 ≤ d` with `d ≤ c`:

```
certified: no result at this input, by the rule guardsClash (tree guardsClash(cycle of 2 differences); every total output excluded)
reason: the guards contradict one another: d ≥ c + 1 (guard 1 and the lower bounds), c ≥ d (guard 2); together d ≥ d + 1
```

`100 ≤ a + b` with both at most 60:

```
has a result: 100, with a = 60 and b = 40
```

`1000 ≤ a + b` with both at most 505 has eleven witnesses between two ways that are tried. It stays undecided, for the same reason as `100 ≤ a + b` with both at most 10, which has none. The reply claims nothing for either.

## 2. The measurement (M10.3)

Generated systems of 2 to 4 unknowns and 1 to 5 guards. Set A is that of `REPORT-M9`. Each system that is left open was then given to the solver Z3, outside this repository, to learn whether it has a solution.

| Set | Coefficients | Constants | Systems |
| --- | --- | --- | --- |
| A | −3 to 2 | −9 to 9 | 20,000 |
| B | −1 to 1 | −9 to 9 | 20,000 |
| C | −2 to 2 | −120 to 120 | 10,000 |

**First reasons of the open systems, before and after:**

| Reason | A | B | C | Of those left, with a solution |
| --- | --- | --- | --- | --- |
| Three unknowns or more | 2,264 → 2,263 | 638 → 637 | 634 → 634 | 2,188, 604 and 591: 96% |
| Still climbing | 460 → 328 | 407 → 9 | 428 → 268 | 1 of 605 |
| Too many ways | 212 → 140 | 18 → 14 | 444 → 184 | 51, 0 and 30: 24% |
| Points used up | 123 → 123 | 276 → 285 | 72 → 73 | 97, 136 and 35: 56% |

- **No "no" and no witness changed** (acceptance 1). Z3 finds no solution for any of the 16,850 systems that are refuted.
- **M10.1 doesn't touch the refusals for three unknowns**, two of 3,536 excepted, and those two are answered by the trial.
- **They are mostly questions that have an answer.** In set A 1,876 of the 2,188 have a solution whose numbers sum to at most 5. So what is missing is a witness; see P1.
- **In the programs of the tree** one reply is refused for this reason, `threeUp` of `M8Client` (`1 ≤ a + b + c`), which was written for the purpose. It has an answer.

## 3. Findings

**F1. A certificate can't bring a weight, a bound or a guard of its own.** It names an edge by its place in a list that the check computes from the guards and from the numbers that the case began with. So the mutants of T2 can't be written down as such. The tests show that the list has no such edge, and that a walk which checks in one case is refused in the other.

**F2. The rule for a cycle at the root needed the edges too.** A tree must begin with a guard that is shared out, so `c + a + 1 ≤ d`, `d ≤ c` is a certificate of `guardsClash(cycle …)`. Its check now has the lowered edges at the bounds zero, after the edges it had. Certificates written before still check, since no place in the list moved. That search stays exact, for the larger set of edges.

**F3. A cycle found in M9 may be shown by other edges now**, as there are more. In the tests none is.

**F4. The callers didn't change.** `searchFrom` has the type and the theorems that it had. `settled_exact` and what rests on it go through as they were, since a system in which the trial found numbers has no refutation. The reply to a requested value gets the trial as well.

## 4. Choices made, and disagreements

- **The trial runs after the search** (D6 against criterion 1). D6 wants the ways and the pending cases to take turns. If they did so during the search, a trial could give a witness before the one that M9 gives. So the search goes first, unchanged and with its own 100 points. Only if it ends open, and some guard had too many ways, the trial has 200 turns. There the lists take turns, one of them the cases that the search had no points for.
- **The trial's type is `Option`** (D5), and `searchWith_refuted` says that a refutation is the search's own.
- **The order within the 64 ways** is one from the start, one from the end, one from between, and so on. The unknown with fewer ways is raised.
- **An edge uses the bounds that the case began with** (D7), and none that the climb reached. This is safe by construction, and gives something away: `1 ≤ a`, `c + a ≤ d`, `d ≤ c` stays undecided at the root, where the bound on `a` is a guard's (`later` in the client). See P3.
- **A guard that is a difference gives no second edge.**

## 5. Replies that changed

| Where | Before | Now |
| --- | --- | --- |
| `M9Tests`, `chase` | undecided, still climbing | no result, with two cycles |
| `M8Tests`, `100 ≤ a + b` with both at most 90 | undecided, 101 ways | a result, with `a = 79` and `b = 21` |
| A cycle in a tree, wherever one is shown | | begins with the numbers of its case, since its edges may use them |
| `A5Tests` (inventory) | | what counts as a difference, for the cycle and the tree |

Two tests of `M9Tests` that are about the search alone now call it without the trial, and `t5` has another example of a case that is still climbing.

## 6. What remains undecided, and why

- **Three unknowns pushed up**: nothing is tried. Most have an answer (section 2).
- **Too many ways**: 338 systems in the three sets, 257 of them without a solution. For those only a certificate that covers the ways by ranges would help.
- **Still climbing**: 604 of 605 have no solution. Dividing a guard by the common factor of its coefficients first (`2a + 5 ≤ 2b` gives `a + 3 ≤ b`) refutes 200 of them. With the bounds of the first rounds of the climb as well, it is 299. The rest need more, for instance `parity`.

## 7. Proposals

| # | Proposal |
| --- | --- |
| P1 | A trial for a guard that pushes up three or more: raise each alone, then two at a time, with a budget and a type like this step's. It needs no certificate. This is the most frequent refusal, and 96% of those systems have an answer. How many of them such a trial finds isn't measured yet. **I'd do this before the certificate for three unknowns that the review considers.** |
| P2 | Divide each guard by the common factor of its coefficients, and round the constant up. It is one lemma, and refutes a third of what is still climbing. |
| P3 | Let an edge use the bounds after a fixed small number of rounds of the climb, computed by the check. Each round rests only on the one before, so nothing is circular, though the text of D7 forbids it. |
