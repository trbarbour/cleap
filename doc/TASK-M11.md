# Task brief: step M11 (guards that stay undecided, three more cures)

23 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/reports/REPORT-M10.md` (sections 2, 6 and 7), [the review of the Lean work](REVIEW-LEAN-THROUGH-399.md) (section 4) and `doc/DESIGN.md` D41, D43

**Near the root:** none. `Cleap/Bridge/M7Any.lean`, `M8*.lean` to `M10*.lean`, and new `Cleap/Bridge/M11*.lean`.

## Goal and scope

Step M10 measured what is left: 96% of the systems with three unknowns pushed up have an answer, and a third of those that climb have a common factor.

Parts, in stop order, each worth landing alone:

- **M11.1** A guard divided by the common factor of its coefficients.
- **M11.2** A bounded trial for a guard that pushes up three or more, chosen by a comparison.
- **M11.3** Edges that use the bounds after a few rounds of the climb, computed by the check.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** The integration rules of `doc/CHECKS.md` and the procedure of `CLAUDE.md` apply: per-module pins, one file for each contribution, one trace file for the step, no fact about the whole tree in checked-in text. Every command that emits a declaration has a registration test and an injected-failure test with a retry. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

- Both laws of the division are proved, on 4.36.0, with `propext` and `Quot.sound` only (appendix).
- The review counted a small family by hand: capped unknowns with one lower bound on the sum. For three unknowns 36 of 288 systems need all three raised; for four, 380 of 1,536 need at least three. So a trial that raises at most two misses systems that have an answer. These are shapes of answers and not a measurement of our solver.
- Not run: any change of the search or the check.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| D1 | Division | For a positive common divisor `g` of the coefficients of the unknowns: `c ≤ g·L` becomes `⌈c/g⌉ ≤ L`. The guard is brought to this direction first. A guard without unknowns isn't divided |
| D2 | What is shown and checked | The original guard, in every explanation and for every witness. The divided one is used for edges and lower bounds only, and is equivalent to it by a theorem |
| D3 | Old certificates | An edge is named by its place in a list. New edges go after the old ones, or the certificate's form gets a version. Every certificate that is written down now still checks |
| D4 | The comparison (M11.2) | Three trials on the same systems, those that M10 leaves open for three unknowns: raise one, then two at a time; go through all vectors by growing total; and the two in turn. Count the points checked and the turns of the queue apart, since one turn can cost much |
| D5 | Which is built | The one with the most witnesses for a budget fixed before the comparison. If two are within a tenth of one another, the simpler |
| D6 | Its authority | As in step M10: it runs after the search, its type is `Option`, and it can't say “no”. A spent budget leaves the case open, below a negation too |
| D7 | Rounds (M11.3) | **Amends D7 of the brief for M10.** An edge may use a vector of bounds that the check itself computes: from the bounds that the case began with, a fixed number of rounds, each of which reads only the vector before it. Every such bound holds for every solution of the branch, by one invariant proved for a round. No certificate brings a bound or a number of rounds above the limit |
| D8 | Order | M11.3's gain is measured after M11.1. The 299 systems that REPORT-M10 gives for both contain the 200 of the division alone. If fewer than 30 more are refuted, M11.3 isn't built, and the report says so |

## Tests

| Id | Test |
| --- | --- |
| T1 | Division: a negative constant, an exact multiple, a coefficient zero, coefficients of both signs, a guard without unknowns, and `2a + 5 ≤ 2b` with `b ≤ a + 2`, which has no result |
| T2 | A mutant that rounds the wrong way: the theorem fails, and a system that has an answer would be refuted |
| T3 | `3 ≤ a + b + c` with each at most one: an answer, which needs all three |
| T4 | A system with three unknowns and no answer stays open, whatever the budget, also below a negation |
| T5 | M11.3: `later` of `M10Client`; a bound of a sibling; an increase that would support itself; a certificate that asks for more rounds than the limit. The last three are refused |
| T6 | The three sets of REPORT-M10 again: no “no” and no witness changes, and an outside solver finds no answer for any refuted system |

## Acceptance criteria

1. No witness and no “no” of step M10 changes.
2. Every “no” rests on a certificate that the check accepted, and mentions no trial.
3. The report gives, for each part, what it settles beyond the one before, and its cost on the programs of the tree.

## Out of scope

A certificate for three unknowns; ranges of ways; congruences.

## What to report back

`doc/reports/REPORT-M11.md`, `doc/trace/M11.md`.

## Appendix: the division, as run

```lean
/-- the least `m` with `g * m ≥ c` -/
def ceilDiv (c g : Int) : Int := -((-c) / g)
theorem le_mul_iff {g : Int} (hg : 0 < g) (c L : Int) : c ≤ g * L ↔ ceilDiv c g ≤ L := by
  have h : -L ≤ (-c) / g ↔ -L * g ≤ -c := Int.le_ediv_iff_mul_le hg
  have e : -L * g = -(g * L) := by rw [Int.neg_mul, Int.mul_comm]
  rw [e] at h
  constructor
  · intro hc; have := h.mpr (by omega); unfold ceilDiv; omega
  · intro hc; have := h.mp (by unfold ceilDiv at hc; omega); omega
theorem mul_le_iff {g : Int} (hg : 0 < g) (c L : Int) : g * L ≤ c ↔ L ≤ c / g := by
  rw [Int.le_ediv_iff_mul_le hg, Int.mul_comm]
#print axioms le_mul_iff
#print axioms mul_le_iff
#eval [(5,2),(-5,2),(4,2),(-4,2),(0,3)].map fun (c,g) => ceilDiv c g
```
