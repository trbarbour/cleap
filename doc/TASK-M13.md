# M13 — Which checked sums add new refutations?

24 December 2026 · Claude Code, Lean · Ready in parallel · [Common instructions and base](STREAMS.md#lean-work-after-rep1) · [Integration checks](CHECKS.md)

## Decision to support

[REPORT-M12 §4](reports/REPORT-M12.md) found many systems on which a sum of guards suffices. Measure the benefit of existing rules in real queries first. Then establish whether checking a sum inside a branch adds enough to justify extending the case language. See [the previous review §3](REVIEW-LEAN-THROUGH-430.md), [A3](reports/REPORT-A3.md), D41 and D43.

Own new `Cleap/Bridge/M13*.lean`, local fixtures and a reproducible measurement driver under `scripts/m13/` if needed. Start from [M12Client](../Cleap/Bridge/M12Client.lean), [AbsCases](../Cleap/Bridge/AbsCases.lean) and [M9Cases](../Cleap/Bridge/M9Cases.lean). Keep the first comparison independent of changes to the search. Keep the prototype opt-in. Coordinate any essential edit of the case checker through its one owner. No new default rule, changed table policy, external solver dependency or new trusted arithmetic.

## M13.1 — Establish the baseline

1. Recover the M10–M12 generators, versions and seeds. Record how to regenerate A, B and C and identify inputs stably. If an original input set is unavailable, say which, use a separate reproducible sample and avoid a paired claim about unmatched systems. Keep the worked examples usable without the large corpus.
2. Run the original `guardsClash` table and the same table with `freeN`, with identical other rules and budgets. Separately try `pairProposer` and `fmProposer` on the root constraints. Replay every proposed vector through the existing certificate checker on the original guards, including any required translation of rows. Distinguish proposal, accepted certificate, applicable table rule and actual answer. Include requested-value calls.
3. Reconcile the M12 figures if using its inputs. Of 1,030 open, 918 were classified unsatisfiable and 112 satisfiable. The reported 913 larger-search successes **include** 719 two-guard successes. The extra opportunity is 194, subject to replay. Identify losses from unsupported forms, conversion, rule selection, resource limits or ordering. Never infer a negative result from an unsuccessful proposer or external classification.

## M13.2 — A branch-local prototype

First try a checked extension on a fixed branch, independent of the production dispatcher. For a current point x, every solution still covered by that branch must dominate x. Encode only the corresponding justified lower bounds alongside the original constraints. Reconstruct them from the checked state. Do not allow the proposer to supply the state or an arbitrary bound. Reuse multiplier arithmetic and prove that a successful leaf excludes every covered solution, in the form required by `Step.next_cover`. Check dimensions, signs, original row order and multiplier alignment. Account explicitly for implicit non-negativity of natural variables.

Use this example to test the distinction, even if an older tactic already settles it.

```text
1 ≤ a + b       a ≤ c       a + c ≤ 1       b ≤ d       b + d ≤ 1
```

All variables equal to one half satisfy the rational relaxation. Split into a ≥ 1 or b ≥ 1. On the first branch derive twice a ≤ 1 from the two guards involving a and c. Use the current bound with the appropriate multiplier. Repeat for b and d. A root sum of the original inequalities alone cannot give this linear contradiction. Record separately what integer rounding or a pre-existing climb already proves.

## M13.3 — Compare and decide

Replay the branch prototype on the cases left by the strongest practical root baseline. Where a full search experiment is justified, run it after earlier decisive results, preserve earlier witnesses and certificates, and check it via the same soundness theorem. Keep cycle-before-climb as a separate timing experiment on witness trials. Never attribute gains from both changes to one. No new three-variable certificate.

| Control | Expected evidence |
| --- | --- |
| Root contradiction | `gap` and `gapSum` show the actual table difference. Include a checked multi-row case missed by pairs. |
| Branch isolation | Drop the last guard. The right branch admits (0,1,0,1). Replaying the left bound there or at the root must fail. |
| Malformed evidence | Corrupt an essential multiplier, swap distinct rows without adjusting weights, inject a foreign bound, truncate a vector and try a negative weight. Choose examples where the proposed sum ceases to certify. |
| Search stability | Compare complete old outcomes, including witness coordinates and certificate contents, and rerun capped, weighted, requested-value and timeout controls. A cut stays undecided without a checked answer. |

Report the generated input recipe and incremental wins by reason and by table, overlap, timeouts, node budgets, maximum coefficient size, proposal and checking times, and kernel versus compiled cost. Include easy successes and long climbs. Give a reproducible minimal example for any regression. Recommend retaining the existing table configuration if the branch prototype only repeats its work. Return a measured negative result rather than enlarging the certificate language without a demonstrated client.
