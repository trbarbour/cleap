# M103 timing exceptions and the M102 decision on M84

On 26 December 2026 Tim approved M103 **including both timing exceptions** and accepted the M102 recommendations on M84. This resolves the request for a decision in [the review](REVIEW-LEAN-AFTER-928.md#command-decisions). Claude handles integration.

## M103 may proceed

Accept [#960](https://github.com/trbarbour/cleap/pull/960) subject to the ordinary integration checks. No further timing run or approval is needed for these two observations.

When every input is written as `Val.ofNat n`, use the general proof of totality. Keep the existing test when the evidence is unavailable. The kernel still checks the reply against the original request via `settled_eq`. This avoids traversing even an unused input of magnitude 10^30. Guards that read large inputs can still reach the recursion limit.

| Request | Increase in median elapsed time over 12 runs | Decision |
| --- | ---: | --- |
| `priced(2, 3) 3` | 978 ms (3.9%) | Accepted |
| `round3H() 5` | 304 ms (3.1%) | Accepted |

All 216 client messages were preserved. Their summed medians fell from 187.108 s to 185.159 s. Both requests were slower in eight of twelve pairs. Variability and the small heartbeat changes leave the cause uncertain. The benefit of eliminating redundant work and avoiding depth failures warrants acceptance even if these increases recur.

Keep the **100 ms reporting rule** for future changes. The two exceptions apply only to these M103 results. Heartbeats supplement elapsed time. Report both exceptions when summarising the [M103 measurements](https://github.com/trbarbour/cleap/blob/b63bb23a9fa61d9a01c91c46b399314d0b92b4fc/doc/reports/REPORT-M103.md).

## M102 and M84

Retain [M84](reports/REPORT-M84.md) and its equivalence proofs for compiled use. Keep the simpler definitions in `#logic_neg_show`. Leave the remaining one-pass search patch and `rowsOnce` out of the command. The earlier decision on the shorter refutation search stands.

[M102](reports/REPORT-M102.md) found that the one-pass change cost 0.8% on 216 client requests and saved 0.5% on 44 generated requests. Neither set reached the planned 5% gain. The measurements are consistent with kernel reuse of repeated terms. **Benchmark the actual command** before proposing a compiled optimisation for it.

[Lean handover](HANDOVER-LEAN.md)
