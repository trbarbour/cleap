# CA35 review and recommendations for CA36

[Dispatch](TASK-AGDA-CA36.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Previous review](REVIEW-AGDA-CA34.md)

[Main through #1569](https://github.com/trbarbour/cleap/tree/001d878051e87f7514eb0b44309bd2989dde4260) includes #1507, CA35A–T, CAF22, the guide corrections and Tim’s decision on large amounts. **Keep the public interfaces as they stand.** The most immediate user risk is silently mixing two ways of displaying saved answers. The most promising counting work is to use what a partial ledger can already prove, even when the whole family cannot yet be counted.

## What a caller can rely on

- **Large amounts.** [CA35P][CA35P] proved agreement with the installed client. Tim’s choice landed in #1563. [CA19F.GivenAmount](../agda/clients/CA19F/GivenAmount.agda) re-exports the functions and proofs. Use `number (n , refl)` when the target is a numeral and `computed` otherwise. Keep Client as default and Certified opt-in. The 5 ms at 10⁹ is a measurement of the specialised route. The 2.6 s baseline was at 10⁷. This removes a traversal of the target, leaving draw bounds and the search itself to pay for.
- **Meaning before acceleration.** [CA35A][CA35A] connects the derived decisions to CA31B’s settled result. Quick rows are final even if the status is unknown. [CA35B][CA35B] and [CA35Q][CA35Q] justify separate names and guards. With x at most 2, z = 0 and target 4, excluding (2,2) leaves (2,0) in the output. A relative name also removes the solution at x = y = 1. Retain this as a regression test.
- **Refusal.** [Caller.enough](../agda/clients/CA35Q/Caller.agda) rules out incomplete replies at fuel 2b + c. Unsupported remains possible. The proof excludes a solution by names. The interpreter tries the first exclusion as a guard and can miss equivalent presentations. Even contradictory requests may be refused. Preserve that distinction in the UI. Check whether another guard works before extending the language. Compare finite-fuel statuses separately because moving a guard can change where search cuts.
- **Scope.** The guarded offer falls back to ordinary search. Test a private solver for it before proposing any change to CA19F.Program. [CA35C][CA35C] derives sites and separation for a three-draw chain. Its order proof is still specific to that program. A fixed bound is sufficient for interpreting a value and can be overly restrictive.

## Count what is known

Use [CA35D][CA35D] for a final ledger check and [CA35S][CA35S] for a resumable caller. Let the ordinary limits meet first. If they stay apart, **read the verdict with zero extra probes by default**. Keep exact counting an explicit request with a separate budget and an honest interval on failure.

| Stage on five images over three bits | Exact | Newly exact | Still open |
| --- | ---: | ---: | ---: |
| Ordinary client | 2,801,177 | — | 68,508 |
| Read existing facts | 2,845,817 | 44,640 | 23,868 |
| Allow further probes | 2,850,137 | 4,320 | 19,548 |

These are the report’s weighted figures from 66,372 representatives. The 110,304 additional families in the last review compared two static tests with full information. The 44,640 here include cases the old test could also settle. Neither difference measures elapsed time. The 9,036 probes include unsuccessful attempts. Reordering blocks preserves the union but can change a search plan. Check that separately before extrapolating the representative costs.

**Make partial progress visible.** For twelve disjoint regions, eight probes left 84–96 unchanged and twelve yielded 96. If each completed region contributes one extra unit as expected, eight should already give 92–96. Prove the separation and measure it. Missing cross-pair evidence must keep regions together. The [raw samples](../agda/ca35s/raw.csv) give medians of 281 ms with eight probes, 365 ms with twelve and 32 ms for the standalone test. A standalone test can lose the useful interval. Compare both the information returned and the work to obtain it.

### One more intersection

[CA35E][CA35E] and [CA35R][CA35R] make a convincing case for direct solving on first use. Of 23,129 blocked four-image families, only 24 have empty joint intersection. Checking an existing contradictory cycle can pay on repeated use. Its condition positions depend on the join order. Keep it private. **A positive fourth count is useful too.** It rules out the old multiplicity-three formula but supplies the correction to the next one.

I enumerated all 2,869,685 unordered five-image families with repetition. Start with the eight rows of three bits and intersect with either side of each bit test and each pairwise equality, keeping the 49 distinct nonempty masks. Call a four-subset a candidate if each of its triples has a nonempty intersection. Count by occurrence, even for repeated masks.

| Candidates | Families | Of which no four share a tuple |
| ---: | ---: | ---: |
| 0 | 2,076,084 | 2,076,084 |
| 1 | 635,712 | 240 |
| 2 | 64,856 | 0 |
| 3 | 2,376 | 0 |
| 4 | 0 | 0 |
| 5 | 90,657 | 0 |

If one triple is empty, both four-subsets containing it drop out. This explains the missing row of four candidates. Whenever fewer than five remain, no tuple occurs five times. Write Sᵢ for the sum of all i-fold intersection sizes. Then

**union + S₂ + S₄ = S₁ + S₃.**

I checked the identity against bitwise union in all 2,779,028 families with fewer than five candidates. Each tuple contributes by its multiplicity from one to four. For larger families require a witness in **every** five-subset and all the needed counts. Five identical singleton images break the rule without that premise. With partial information only proved zeros may eliminate candidates. This table says nothing about how often the ordinary client still needs help. Measure the overlap with those 19,548 open cases first.

### Which work to reuse

- [CA35F][CA35F] supports retaining one solved triple for several extensions (193 versus 521 ms for sixteen). Keep the single-union fallback. Retaining four triples regressed on visible names.
- [CA35G][CA35G] gives a monotone lower bound with smaller measured residency. Additional triples helped only 47 of 809 eligible families. Skip proved zeros and measure the cubic table before extending the agenda.
- [CA35H][CA35H] proves agreement on the number for the earlier pair test. Early reasons can differ. A carried triple test needs its own proof against the fresh verdict.
- [CA35K][CA35K] exposes a real distinction between paying once and using the answer. The [ledger](../agda/clients/CA35K/Record.agda) can suppress a second payment while hiding the first answer from a bound. Keep all six orders for queued answers until a single-key replacement proves agreement. Even six entries do not guarantee equally tight limits under every schedule. Reproduce the rare wider intervals before recommending a batch size. Avoid the quadratic preliminary duplicate scan.

## Saved searches

**Address [CA35I][CA35I] first.** The third client fits Saved.Driver. Its print tracks the search, but changing `parts` alone let a continuation print 0,4 and 1,2 where the old display used 4,0 and 2,1. The position remains valid. Concatenated rows can silently change meaning. Keep the renderer fixed across a session today. Test an explicit row schema at the application boundary, retaining existing texts and a documented policy for legacy readers. A matching print alone cannot prove identity.

| Report | Recommendation |
| --- | --- |
| [CA35J][CA35J] | Use one cached reply for a live owner and a single outstanding command. Exact retries grant nothing. A pause supersedes it. No promise across process loss or independent senders. |
| [CA35L][CA35L] | Keep noted ways only under pressure. A fixed question preserves undrawn keys. An unread suffix must survive extension. New fuel can change the question. A quarter-percent gain gives little reason to maintain every wish routinely. |
| [CA35M][CA35M] | Use the safe cap bound without a trace, take the smaller available bound when the end is known, and use exact stops only from an existing trace. Answer totals lose position information. |
| [CA35N][CA35N] | Prefer the indexed private writer for many distinct places. Keep the scan as specification. At 2,048 distinct places the medians were 335 versus 618 ms. Repetition can add a third to allocation. |
| [CA35O][CA35O] | Use a separate checking allowance for heavy refusal workloads. Reserve grant + 2 looks or limit the grant. Successful pages refund them. Exhaustion partway consumes the command without publishing that page. Policy, producer and comparison costs remain separate. |
| [CA35T][CA35T] | Normalise valid external tables for comparison. Skip the pass on writer output. Use strict reading only when a unique encoding is required. [Canonical](../agda/clients/CA35T/Canonical.agda) leaves malformed input unchanged, so equality with its normal form alone cannot validate a text. Keep version 3 private. |

## Integration and usability

[CAF22][CAF22] observed a median slowest study job of 1,308 s and a maximum of 1,404 s across nine runs. A roots share reached 1,429 s. Keep eleven jobs, isolated checks and the 1,800 s limit. Review again at 3,400 files or 1,600 s on a study or roots job, whichever comes first. #1563 also lengthens CA19F’s import chain.

Put expensive closed controls in separately audited leaf modules for new studies now. For existing ones test the two largest contributors, CA30R and CA31D, first. The seven-module experiment measured one job twice in each configuration. The eleven-job benefit is projected and roots still checks every proof. Preserve discovery, diagnostics, inventories and traces. Defer a shared change until the comparison includes roots.

[CAU1][CAU1] fixed repeated edits and recovery instructions in #1523. The [guide](GETTING-STARTED-AGDA.md) is ready for Tim to try. Claude exercised steps 1–7 on an emulated NixOS guest, omitting two long proofs. Steps 8–9 still need that guest check. Keep the working revision pinned.

**Review scope.** I checked landed reports, traces, inventories, selected declarations, drivers and batch heads, recalculated the cited CA35S timing medians and ran the independent mask enumeration above. [CI for #1563](https://github.com/trbarbour/cleap/actions/runs/52774992362) passed. I did not rerun Agda, compiled benchmarks or the guest. No shared adoption or policy change is requested.

[CA35A]: reports/REPORT-CA35A.md
[CA35B]: reports/REPORT-CA35B.md
[CA35C]: reports/REPORT-CA35C.md
[CA35D]: reports/REPORT-CA35D.md
[CA35E]: reports/REPORT-CA35E.md
[CA35F]: reports/REPORT-CA35F.md
[CA35G]: reports/REPORT-CA35G.md
[CA35H]: reports/REPORT-CA35H.md
[CA35I]: reports/REPORT-CA35I.md
[CA35J]: reports/REPORT-CA35J.md
[CA35K]: reports/REPORT-CA35K.md
[CA35L]: reports/REPORT-CA35L.md
[CA35M]: reports/REPORT-CA35M.md
[CA35N]: reports/REPORT-CA35N.md
[CA35O]: reports/REPORT-CA35O.md
[CA35P]: reports/REPORT-CA35P.md
[CA35Q]: reports/REPORT-CA35Q.md
[CA35R]: reports/REPORT-CA35R.md
[CA35S]: reports/REPORT-CA35S.md
[CA35T]: reports/REPORT-CA35T.md
[CAF22]: reports/REPORT-CAF22.md
[CAU1]: reports/REPORT-CAU1.md
