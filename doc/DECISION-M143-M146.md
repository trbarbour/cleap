# M143–M146 decisions

On 27 December 2026 Tim approved the [four recommendations in #1258](REVIEW-LEAN-AFTER-1201.md#decisions-to-put-to-tim), including the M145 timing exception **if confirmed**. Claude handles implementation and integration. This records approval only. The measurements below come from the studies.

## M143 — Requested sums

Adopt [M143](reports/REPORT-M143.md) for requested values in `#logic_neg_find`. Use the proved flattening of nested bindings and the two rows for the value equation. Check the answer against the original query and input. Excluding nine hours still permits a plan for seven. Preserve the table paths for choices, undefined inputs, supplied answers and all-rules requests. The any-result extension remains a separate experiment.

## M144 — Both causes when the fallback stops

Adopt [M144](reports/REPORT-M144.md). Retain the first cause, the table's stopping stage and limit, known cuts and the remedy. In the shared checking path for `#logic_neg_show` and `#logic_neg_find`, distinguish rejection from an undecided check and propagate cancellation. Test optional-stage errors separately. Repeat timings on the final candidate because the last replay compared messages only. No M144 timing exception was granted.

## M145 — Equal bit limits and one conditional exception

Adopt [M145](reports/REPORT-M145.md) with 1,024 bits each for table entries, round sums and final sums. Keep the other resource limits. The trial settled 59 of 77 hard requests against 57. On `digits:17` both versions fell back to the table, but the wider search spent longer trying additional facts.

| Request | Trial median before | Trial median after | Tim's decision |
| --- | ---: | ---: | --- |
| `digits:17` | 246 ms | 361 ms | Accept the 115 ms increase if confirmed on the final candidate |

Record the paired rerun and its conditions in the implementation report. If it confirms this slowdown, the exception applies without another approval. If it disappears, record that no exception was needed. A materially worse regression or a different request falls outside this approval. Keep the **100 ms reporting rule**, including the other 17 higher medians from the trial. The [M103 exceptions](DECISION-M103.md) remain separate.

## M146 — Name reading after settlement

Adopt [M146](reports/REPORT-M146.md) subject to an isolated timing rerun before landing. In `NegShow.Asked.text`, read operand names after settlement and before recording the reply. Repeat on a quiet machine, including multi-command files and `digits:9`. Verify completed replies and report the first failing operation. If both reads fail, a name error may now appear first. Removing the late limit check can expose an already checked reply beyond the nominal budget. No timing exception was granted here.

Use the [existing briefs](TASK-LEAN-AFTER-1201.md#dispatch) for the combined rehearsal, error handling, wider-cap controls and isolated timing (M152, M153, M155 and M156). Preserve ordinary integration checks and the scope of [M48](DECISION-M48.md).

[Lean handover](HANDOVER-LEAN.md)
