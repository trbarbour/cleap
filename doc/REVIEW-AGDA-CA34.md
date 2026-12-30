# CA34 review and recommendations for CA35

[Dispatch](TASK-AGDA-CA35.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Previous review](REVIEW-AGDA-CA33.md)

[Main through #1505](https://github.com/trbarbour/cleap/tree/7e6261fac493e606c37f0c6597398a549b8a5fa4) contains #1439, CA34A–T, CAF21 and both guide updates. Keep the installed defaults. The next useful work is to make dependent questions unambiguous to callers, finish removing the large-target traversal and exploit the intersections already known in a counting session.

## Decisions already delivered

- [CA34N][CA34N] landed through #1493 and #1501. [CA31I.Place](../agda/clients/CA31I/Place.agda) uses builtin natural equality. Single and multiple saved places now avoid seconds of work comparing equal billion-unit fuels. The separate CA32N shelf comparison remains outside this change.
- [CA34I][CA34I] was adopted in #1502. [Saved.Driver](../agda/clients/Saved/Driver.agda) serves coins and the guide’s connector client. The reports record byte agreement, including old saved texts. The [guide](GETTING-STARTED-AGDA.md) now uses one revision for all nine steps, with an explicit restore after step 5. The reader’s saved-search code fell from 54 lines to 28. No second adoption patch is needed.
- [CAU1][CAU1] records Claude’s four-minute warm-store run, not a first session by Tim. The run covered the printed blocks but omitted the prose-only edits. Keep a thread for first use. Test those edits on a fresh checkout and make recovery instructions as reproducible as the normal path.

## Source questions and computation

[CA34B][CA34B] derives draw sites from translation evidence for the connector and change. Continue deriving sites, but require a proof connecting them to each supported observation. A value link alone permits a different tree. [CA34A][CA34A] and [CA34Q][CA34Q] show why the distinction matters for bundle, where y is drawn up to x.

**Name the question the program actually asks.** Depth k asks whether y equals x − k in every branch with x > k. The first question means y = 1 at x = 1 and y = 2 at x = 2. At z = 0, answering no to that question removes both the target-4 and target-7 solutions. A caller asking to exclude y = 1 would want to retain the latter. No alternative global key list implements the general request. If x is fixed, or only one positive x remains, the ordinary naming rule can work. Otherwise expose relative questions or use an explicit condition. The [derived result](../agda/clients/CA34Q/Mapped.agda) concerns plain search. Extend it through the client before offering an interface.

[CA34C][CA34C] settles the balanced-sum experiment. Sharing a short description leaves the solver visiting every use. Keep CA33C’s pre-expansion cutoff as a study parameter and the ordinary fallback. A useful new experiment needs a consumer that actually reuses work.

[CA34P][CA34P] is worth pursuing privately. A natural number accompanied by evidence of its lifted value avoids reading the numeral back. [Right](../agda/clients/CA34P/Right.agda) connects the changed route to the old one. The CA32Q variant took 3.85 ms at 10⁹ on small draws. The installed client still gathers keys from the target and took 437 ms at 10⁷ even with the number supplied. Prove that the specific numeral contributes no keys and remove only that walk. Retain the existing path for computed targets. No general claim about large draw bounds follows.

## Counting decisions

**Stop developing the two numerical filters for four blocks.** [CA34D][CA34D] realises CA33E’s whole interval by actual finite sets. [CA34E][CA34E] shows that for blocks the upper endpoint is the smallest triple. [CA34F][CA34F] proves the positive product bound. [CA34R][CA34R] then proves that either the answer was already forced or both endpoints pass these tests. On 8,000 families the same 66 fourth questions remained. Rejecting interior candidates cannot change either endpoint. My proposed tests from the previous review have no payoff here.

The scope matters. This does not prove that both endpoints have block realisations with the same fourteen counts in every instance. It does justify moving to evidence from the conditions themselves. For instance, on the visible cube of three bits the four equations x = 0, x = y, y = z, z = 1 have no joint solution, although every triple has one. Replacing the last bit by zero gives one joint solution with all proper counts unchanged. A short chain of equalities can distinguish them.

[CA34H][CA34H] and [CA34S][CA34S] are the preferred private certificate when the caller lacks classes. On the planes plus a wheel the exact answer is 7,918 with no extra solves. Keep CA33R for known valid classes if ledger reads matter. [CA34K][CA34K] closes the duplicate-payment gap. Carry the three-part law into new clients. A solved question acquires a mark, further solves preserve it and the payment test rejects all equivalent questions. The [combined proof](../agda/clients/CA34S/Right.agda) includes split grants and no repeated payment.

### A stronger stopping test from the same ledger

CA34S stops its certificate on four pairwise neighbours. That means every pair overlaps. The four might still have an empty triple. **Accept a proved empty triple as well as an empty pair in every group of four.** Then every tuple occurs in at most three images. For multiplicity r = 1, 2 or 3, the contribution r − choose(r,2) + choose(r,3) equals one. Thus union + pairs = singles + triples. This needs the requisite exact counts, or deductions checked from the ledger. An unknown triple cannot witness emptiness.

I enumerated the 49 nonempty images on three bits obtained by closing the full cube under intersections with fixed bits, bit equalities and bit inequalities. I took every unordered family of five images with repetition, with exact intersection counts.

| First applicable condition | Families |
| --- | ---: |
| Every four contain an empty pair | 1,965,780 |
| An empty triple suffices where the pair test fails | 110,304 |
| Both tests fail, but no four share a tuple | 240 |
| Some four share a tuple | 793,361 |

I checked the counting identity directly on the additional 110,304 families. This is potential certificate coverage. It is **not** a count of avoided solves. CA33F may have already finished and finding missing triples can cost more. First use only known zeros, then compare a separately budgeted attempt to establish missing ones. Keep the original early return. For a minimal positive control use x = 0, y = 0, x ≠ y and the full cube.

[CA34G][CA34G] supports separate forests for the upper bound on sums of products when pair masses are already available. Check each heaviest-forest certificate. Use the shared lower bound first, then keep the better lower bound per term if extra triples justify their cost. Separate lower bounds lost in 13 families. For a few dozen tuples, compare direct enumeration first.

## Saved work and budgets

| Reports | Advice |
| --- | --- |
| [CA34J][CA34J] | Use a single current owner where delivery can repeat. A stale command is refused and a refused command spends no turn. An earlier owner value can still fork. A lost reply needs explicit recovery. Do not describe this as unconditional exactly-once delivery. |
| [CA34L][CA34L] | Normalise paths at undrawn keys for independent sharers. Keep the existing representation. Across 8,540 histories, 49 of the 330 occasions when all sessions wished but their paths diverged had common places. Measure maintenance cost before wider use. |
| [CA34M][CA34M] | The last page determines the reserve. With T = 8, D = 9 and cap 4, both [1,4,4] and [4,1,4] need 21, while [4,4,1] needs 24. Use `early` for a larger first page in transitions. Room, answers and early exhaustion need separate checks. |
| [CA34O][CA34O] | Use the three budgets for unreliable responders. A refusal consumes a command and a refusal allowance. The allowance must be positive even to attempt the next good page. Limit work spent checking refused rows separately if the product of row and refusal budgets is too large. |
| [CA34T][CA34T] | Deduplicate by place, since distinct ranks can share a place. Reading each first row on 256 requests drawn from 16 ranks took 117.17 ms versus 292.65 with CA33T. Keep the older writer when all places differ. Before proposing a format, remove the quadratic writer scan and specify how noncanonical but valid input is handled. |

**Memory correction.** [CA33J](reports/REPORT-CA33J.md) was corrected in #1443. Infrequent complete collections hid deferred addition. At 16,384 grants the revised peak is 779 kB. CA34J’s eager total stayed at 265 kB in the three measured sizes. Use frequent full collections in dedicated residency runs, separate from normal timing. The numerical proof of a budget does not establish a heap bound.

## Integration and evidence

Use [CAF21 §10][CAF21] and #1500 for the corrected replay. Log gaps had assigned CA25Q about 70 seconds where it needed roughly 470. #1496 already simplified its proof and moved to eleven study jobs with the same 1,800-second limit. The corrected 1,220-second median and 1,328-second ninetieth percentile are projections. Compare them with actual eleven-job runs before changing the allocation again. Measure complete process lifetimes and repeated imports, especially CA30E.Controls.

I reviewed reports and traces, inspected selected source and adoption changes, and recomputed medians from 707 seven-round groups in C, G, H, I, J, L, M, N, O, P, S and T. I ran the separate finite enumeration above. Agda checks and compiled measurements are Claude’s. I did not rebuild or rerun the benchmarks.

[CA34A]: reports/REPORT-CA34A.md
[CA34B]: reports/REPORT-CA34B.md
[CA34C]: reports/REPORT-CA34C.md
[CA34D]: reports/REPORT-CA34D.md
[CA34E]: reports/REPORT-CA34E.md
[CA34F]: reports/REPORT-CA34F.md
[CA34G]: reports/REPORT-CA34G.md
[CA34H]: reports/REPORT-CA34H.md
[CA34I]: reports/REPORT-CA34I.md
[CA34J]: reports/REPORT-CA34J.md
[CA34K]: reports/REPORT-CA34K.md
[CA34L]: reports/REPORT-CA34L.md
[CA34M]: reports/REPORT-CA34M.md
[CA34N]: reports/REPORT-CA34N.md
[CA34O]: reports/REPORT-CA34O.md
[CA34P]: reports/REPORT-CA34P.md
[CA34Q]: reports/REPORT-CA34Q.md
[CA34R]: reports/REPORT-CA34R.md
[CA34S]: reports/REPORT-CA34S.md
[CA34T]: reports/REPORT-CA34T.md
[CAF21]: reports/REPORT-CAF21.md
[CAU1]: reports/REPORT-CAU1.md
