# CA30 review and recommendations for CA31

[Briefs](TASK-AGDA-CA31.md#dispatch) · [Handover](HANDOVER-AGDA.md) · [Previous review](REVIEW-AGDA-CA29.md)

[Main through #1257](https://github.com/trbarbour/cleap/tree/c0e7d49f9158c8249a417565d5e62a1fa2ca18a7) includes CA30A–T and CAF17. #1203 incorporated #1202 with a useful correction to CA30P. CA29H already shared the first side. CA30P tested the two implementations still duplicating it. CA29J’s [CSV](../agda/ca29j/raw.csv) now has five headings.

**Keep the installed clients as they are.** The approved certified client landed. I recommend no further shared change this round. The most valuable next test is whether a reader can take a problem from the guide, get a certified result and understand when to use the ordinary client. In parallel, improve the bounds for counting distinct tuples and test how saved searches behave when several callers share resources.

## Which solver to use

- [CA30A][CA30A] delivered [CA19F.Certified](../agda/clients/CA19F/Certified.agda) in #1214 via #1229. It re-exports four modules selectively and defines no second solver. [Agree](../agda/clients/CA30A/Agree.agda) gives equality to both installed clients on chains for every budget and fuel. With prior decisions the exact law refers to ordinary search under those decisions. Keep Client as default, Improved available and Certified opt-in. A package-free offer can still take the ordinary route.
- [CA30B][CA30B] closes the witness question. In `both-after` the guard chooses between two draws and the answer demands both. With three open keys and fuel two, the search can cut without any guard witness. For the guard alone the equivalence holds at one short. For the client, [unknown-witness](../agda/clients/CA30B/Seen.agda) additionally needs unknown evidence, coverage, the price bound and a cut, with earlier decisions already applied. It cannot decide cut from unknown alone.
- [CA30C][CA30C] makes testing a **given** path cheaper. Much of the saving comes from reusing the solver’s support list. The isolated test fell from 416.5 to 43.7 ms on the 120-key example. Finding a good path is another cost.
- [CA30Q][CA30Q] proves [page equality](../agda/clients/CA30Q/Exact.agda) for mixed callers. On the long cut chain the certified, asking and indexed variants all took about 6 ms versus 141 ordinary. Asking helped hidden draws. On the computed case indexed took 146 ms versus 22 ordinary. On dependent draws restarting costs about twice as much as settling skipped work. **70 of 166 indexed unknowns exhausted** without prior decisions. Keep automatic and indexed variants private. Test settlement from the original report before spending more effort on path discovery. This caller gives no population frequencies.

[CAU1][CAU1] still records Claude’s trials. No new first session from Tim is recorded. Keep the [guide](GETTING-STARTED-AGDA.md) thread on the reader’s own saved problem. Give a separate study the job of trying Certified on that problem at current main, without changing the pinned tutorial.

## Counting distinct tuples

Accept [CA30D][CA30D]’s triple correction and equality criterion. Each new image can use its own forest over earlier images. Equality requires the earlier occurrences of each tuple it shows to be connected whenever present. [CA30E][CA30E] optimises the **forest** upper bound when its certificate succeeds. A known useful tree can be far cheaper. [CA30F][CA30F]’s containment shortcut is the right choice for all seven counts of three images. Solve a lone requested triple directly.

Use [CA30R][CA30R]’s ledger for partial information. Singles are outside the allowance. Its [rounds](../agda/clients/CA30R/Spend.agda) intersect bounds at round ends and may overspend relative to an earlier possible stop. The proof gives enclosure at every allowance. In 64 of 5,197 families a larger fresh allowance lowered the lower endpoint. Replanning loses previous information across calls. A resumable client should keep the best endpoints at a reproducible sequence of checkpoints. Counting solves alone conceals the cost of replanning.

### A tighter upper bound from triples

For an image X being inserted and earlier images A and B, the overlap with the earlier union includes both X∩A and X∩B. Hence a safe amount to subtract from |X| is

> max(0, low(X∩A) + low(X∩B) − high(X∩A∩B)).

Use the best of all such candidates and all single earlier overlaps. An unsolved triple has the minimum of the three pair upper bounds as a safe upper estimate. The ledger’s [certain](../agda/clients/CA30R/Ledger.agda) is a **lower** estimate and is unsafe in this subtraction. Never sum competing discounts. Use the parent-before-child order of the existing forest to dominate its discount, or retain the smaller of two proved upper bounds.

With exact singles, pairs and triples this gives the exact union for three images. In CA30R’s triangle the forest stops at four for a union of three. The last image overlaps two earlier ones in disjoint singletons, so subtract two. On the three-bit example the rule reduces the upper bound from eight to seven once the triple is known.

I enumerated all 65,536 ordered families of four subsets of a four-element universe. For each I minimised over the 24 orders, comparing the best single earlier overlap with the best one or two. With exact intersections the first method was exact 58,840 times and the second all 65,536 times. This is a small-universe check. It says nothing about the cost of obtaining the triples.

**A limit on what can be inferred.** Take four images, each containing the bit strings with its bit set. Restrict the universe to even parity in one experiment and odd parity in another. In both, every single has size four, each pair two and each triple one. The even union has seven elements because 0000 is absent from the union. The odd union has eight. No rule seeing just those counts can always decide which. CA30D’s prefix path gives seven as a lower bound and the proposed upper gives eight. This is a useful test for any claim of completeness.

[CA30G][CA30G] supports signed representatives when the weights are swapped with orientation. Check that a tuple is shown before assigning its mass. Weight zero is compatible with membership. Keep independence explicit. A useful extension is nonnegative additive mass on the **same visible tuple** across blocks. Different hidden completions can otherwise give different masses to the same tuple.

## Selection, continuations and resource limits

| Reports | Advice and evidence |
| --- | --- |
| [CA30H][CA30H], [CA30P][CA30P], [CA30T][CA30T] | Use CA29H for individual rank selection and CA30H for batches of routed rows. Preserve duplicates and misses. Only choose the search variant with coverage. The small-search crossover depends on demand. A single distant rank defeats the distance rule. Leave caps and shared rewrites out. Test bounded chunks to trade prefix reuse against live memory. |
| [CA30I][CA30I] | Carry the index through splits in long-name studies. Eight blocks fell from 206 to 68 ms, but one recent lookup favoured the list. Index construction belongs in the comparison. Defer replacing the reader. |
| [CA30J][CA30J] | Prefer typed saved replies in-process. At a data boundary, bind a code to a fixed interpretation of the entire request. Equal bounds cannot identify a continuation. Checking the code consumed 29 of 40 ms for 255 tiny demands. Validate once per batch, retaining all intermediate replies. |
| [CA30K][CA30K] | Use immutable identities for hot forks. A shared prefix cost 256 places versus 8,192. Cold forks share nothing automatically. Avoid evicting a shared entry just because one reference is old. The present charge scan is quadratic in slots and excludes retained old pools. |
| [CA30N][CA30N] | Build private bounded products here. Require both limits explicitly. Entries can be released and visits stay spent. Carry membership only for the same tree, fuel and decisions, or through a proved naming map. The [balance proof](../agda/clients/CA30N/Balance.agda) bounds logical events. Measure heap separately. |
| [CA30O][CA30O] | Check each page and follow its returned offset. A joined check loses evidence of a wrong first flag or split. Preserve the request, both flags and zero-length behaviour. Separate the ability to compose from the ability to make progress. |

### One replay reservation suffices

[CA30M][CA30M] corrects my previous instruction to reserve twice. The suspended search’s rollback replay also covers its final replay. Once consumed, that obligation disappears. Reserve T once before releasing the old search. With insufficient free credit choose explicitly between retaining it and declining before work. A memory-sensitive client should decline.

[CA30L][CA30L] and [CA30S][CA30S] preserve the observable lines and accounting by [comparison with the scanning desk](../agda/clients/CA30S/Right.agda). For 100 open searches, one large page and 1,000 small ones, the combined desk took 492 ms and 5.7 MB live versus 3,526 ms scanning or 152.6 MB retaining the start. One small session slowed from 42 to 55 ms. Prefer CA30S for a **private shared-desk trial**. Defer any public Saved change until a caller demonstrates the need. The remaining costs include slot lookup and replay as T grows.

## Integration and verification

[CAF17][CAF17] supports keeping six jobs. Matched groups of 11 and 13 runs put median whole time at 1,337 and 1,210 seconds. The tail difference remains uncertain. Reassess at 36 comparable runs or near 2,900 files. The [integration log §3.25](integration/merge-log.md) reports 38.5 minutes median first-ready to landing. Its 29.5 runner minutes cover a change’s own last run and exclude the group run. Avoid inferring a saving in total machine cost from that number.

I read the reports and traces, inspected selected Agda definitions and recomputed seven-round medians from the K, Q, R, S and T CSVs (420 groups, excluding S warm-ups). The finite enumeration above is independent. Proof checks and compiled results come from the reports. I did not rebuild Agda or rerun the benchmarks.

[CA30A]: reports/REPORT-CA30A.md
[CA30B]: reports/REPORT-CA30B.md
[CA30C]: reports/REPORT-CA30C.md
[CA30D]: reports/REPORT-CA30D.md
[CA30E]: reports/REPORT-CA30E.md
[CA30F]: reports/REPORT-CA30F.md
[CA30G]: reports/REPORT-CA30G.md
[CA30H]: reports/REPORT-CA30H.md
[CA30I]: reports/REPORT-CA30I.md
[CA30J]: reports/REPORT-CA30J.md
[CA30K]: reports/REPORT-CA30K.md
[CA30L]: reports/REPORT-CA30L.md
[CA30M]: reports/REPORT-CA30M.md
[CA30N]: reports/REPORT-CA30N.md
[CA30O]: reports/REPORT-CA30O.md
[CA30P]: reports/REPORT-CA30P.md
[CA30Q]: reports/REPORT-CA30Q.md
[CA30R]: reports/REPORT-CA30R.md
[CA30S]: reports/REPORT-CA30S.md
[CA30T]: reports/REPORT-CA30T.md
[CAF17]: reports/REPORT-CAF17.md
[CAU1]: reports/REPORT-CAU1.md
