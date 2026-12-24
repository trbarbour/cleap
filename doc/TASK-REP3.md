# REP3 — Which pair observations survive projection?

24 December 2026 · Claude Code, Lean · Ready in parallel · [Common instructions and base](STREAMS.md#lean-work-after-rep1) · [Integration checks](CHECKS.md)

## Question and ownership

Can a proof about a fully demanded pair be used under a projection? Find the smallest extra premise needed for a concrete generated consumer. Read [the review §3](REVIEW-LEAN-THROUGH-434.md), [C6](reports/REPORT-C6.md), [G17](reports/REPORT-G17.md) and [REP1](reports/REPORT-REP1.md).

Own new `Cleap/Bridge/REP3*.lean` and `Cleap/Tests/REP3*.lean`. Use the merged [probe relation](../Cleap/Bridge/TraceGenerated.lean) and existing examples. Prove any small helper you need locally. Do not import REP2's branch, change REP1, add a command or change a matcher. Share the following example by specification.

## Part 1. Prove the boundary

Take a single binary choice numbered at the same place in each closed term. In A the pair contains the choice. In B the choice contains the pair.

| Term | Whole result in demand order | Second projection |
| --- | --- | --- |
| A = (coin, false) | (false,false), (true,false) | false once with no event |
| B = choice of (false,false) and (true,false) | (false,false), (true,false) | false twice with different alternatives |

1. Write A and B as C6 terms. Prove whole-probe agreement on reachable maps, including the root and each child. Verify equality of whole answers and decision maps. Use `StepsWith` with a suitable value relation, or state the equivalent pointwise result. Fixed labels must be independent of the output being tested.
2. Prove that `snd` distinguishes them. Give valid traces and a proof excluding extra traces, or use a certified complete enumeration. Show precisely which proposed congruence this refutes. The counterexample concerns the use of a whole-result observation under a new consumer. It leaves REP1's fixed-observer theorems intact.
3. Repeat with generated clients. Distinguish the generated match from the owner's [open projection](../Cleap/Std/ProdProj.lean). Record the exact form, supply, level and budget used. Verify the actual answers, decisions and flags. A computational example and a theorem quantified over levels must be labelled separately.

## Part 2. Recover a useful rule

Start with a local proof for the selected field by following the scrutinee syntax. Relate constructor exposure, the decisions used to expose it, and evaluation of the requested field under the extended map. For an outer choice preserve identity, alternatives and continuation on each valid branch. For a known constructor leave the discarded field unforced. Keep cut, failure, guard and unresolved cases distinct wherever admitted. Restrict the fragment explicitly where a rule is missing.

Prove the selected-result comparison for at least one actual generated projection against the reference, starting with `gSnd` at level 2. Try `gFst` as the second client with named code. Use the independently supplied source terms in [the C6 tests](../Cleap/Tests/TraceCount.lean). Derive the demanded places and per-value counts using REP1 when its hypotheses hold. State any fuel threshold and prove its necessity or give the case that prevented generalisation. Only abstract a relation across consumers if both need it.

## Controls and stopping point

- Check an unread choice and, in separate target fixtures where expressible, an unread failure and cut. Probe the same shared field twice and compare with recomputation at two fresh identities.
- Check correlation using a diagonal outer choice. An implementation evaluating the two projections independently must admit a mixed answer that the shared program excludes.
- Separate level zero and successor in the matcher. Keep G17's unknown-pair control outside the closed C6 theorem. Do not import a zero-level disagreement from unknowns as an assumption about closed pairs.
- For a prospective `if` rule test an unselected branch containing a choice. Record which part of the projection proof can transfer. A general `if` implementation is outside this task.

Return the negative theorem even if the stronger rule fails. For the positive part give the weakest proved premises, a failing weakened version, and an example where the stronger relation holds. Identify the interface REP2 could use later and the concrete observer REP5 should include. Keep any unproved generalisation in the report.
