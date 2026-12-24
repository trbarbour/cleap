# Independent Agda review through #474

24 December 2026 · [Reviewed revision](https://github.com/trbarbour/cleap/tree/ab013d4dd334487fdc1eb677dcc18005db481cc9) · [Joint report](reports/REPORT-CA10J.md) · [Next assignments](TASK-AGDA-AFTER-474.md)

**Continue the Agda study.** A client can now identify the same source occurrence through a change of search order, store and fuel. The experiment has also located and substantially reduced a real cost in generated search. The next host test is whether an application can exploit those results while preserving the meaning of a written query, under partial demand and interrupted execution. Lean remains the production host. Keep the pin and the separation between the compatible core and provisional Cubical evidence.

## Decisions requested in CA10J §7

| Proposal | Recommendation to Tim | Acceptance condition |
| --- | --- | --- |
| Client certificate | Yes to `Answers` for one run. Keep `Follows` with a named provider, and progress separate. | A compiled client uses only the small interface. Retain the label controls and remove the incidental scheduler import. |
| Waiting join | Yes for the study's lazy backend after a controlled replay. Highest priority for interactive use. | Keep a genuine strict comparator, test an early cut, a late first success and a status-first consumer, and rerun all routes. |
| Trie | Yes as a selectable implementation. Keep the list reference and defer a universal default. | Use the application workload and include the adverse long-key case, allocation and residency in the decision. |
| CAF2 in CI | Yes to a separate required check of enumerated proof roots. Leave the builtin policy intact. | Check coverage as well as each closure. Deliberately account for both measurement modules. A missing verdict must fail the job. |

These are recommendations for the study. The [parallel round](STREAMS.md#agda-after-ca10j) can start with the definitions already on main. It leaves shared changes for a reviewed integration decision.

## 1. Precisely what was joined

[CA10A](reports/REPORT-CA10A.md) gives a reader from positions of a value to its source derivations. It is injective and, on exhaustion, the forward map of a bijection. An empty cut and a consistent permutation of duplicate labels still pass. [Provider](../agda/clients/CA10A/Provider.agda) fixes the missing comparison by relating that reader to a specified translation and a specified operational reader. One must be able to identify the latter independently. Defining it from the certificate under test would make the check circular.

[CA10B](reports/REPORT-CA10B.md) supplies an independent recursive reader. [CA10J.Linked](../agda/clients/CA10J/Linked.agda) fixes **one** translation across runs. [RightFirst](../agda/clients/CA10J/RightFirst.agda) proves both reader equations. For left-first CA8's `Certificate` is useful evidence. Right-first has its own evidence and cannot in general satisfy CA8's ordered run equation. Do not require that record of every provider.

[CA10E](reports/REPORT-CA10E.md) establishes ordered subsequence growth, persistence and the least sufficient path budget. I accept [the joint correction](../agda/clients/CA10J/Progress.agda) to E §9. Even at a cut, mirroring is a label-preserving bijection at equal fuel. At larger right-hand fuel `across-keeps` gives inclusion. That conclusion uses the mirror theorem. It need not survive a move to a global work budget. A left-first scheduler spending its last work unit on the left leaf and a right-first one spending it on the right leaf can return disjoint singleton results.

**A useful consequence for representation independence.** Suppose two routes from a position to a target run preserve the same source reader. Their images have equal readings by transitivity, hence equal positions by the target's `once`. This works even at cuts. Thus mirroring then increasing fuel and increasing fuel then mirroring must commute wherever both maps preserve labels. This is pointwise uniqueness over a fixed source. It grants neither existence of either map nor uniqueness of the source association. The same argument applies to store changes once their reader equations are supplied.

[Agreement](../agda/clients/CA10J/Agreement.agda) transports `Answers` along `one-outcome` for four left-first variants. [Places](../agda/clients/CA10J/Places.agda) runs the label client on left and right. The four-way [timing driver](../agda/clients/CA10J/Program.agda) consumes ordinary results. Distinguish a certificate available by substitution from a separately observed execution trace. Test the compiled label client across the store boundary before claiming that experiment too.

The separation is already useful at the type level. Physically, [Answers](../agda/clients/CA10A/Answers.agda) still imports Runtime and Scores reaches tree lemmas. Follow CA10A's extraction trial. Keep query-specific providers outside the small interface. A client that computes positions from evidence can legitimately retain code for that evidence.

## 2. Fuel, multiplicity and a boundary case

[CA10F](reports/REPORT-CA10F.md) is particularly strong. It supplies both a source characterisation and a [closed search recurrence](../agda/clients/CA10F/Closed.agda). Observing the first field lazily yields each x once. Mapping first over completed pairs yields x+1 copies. Replacing one by the other would invalidate a benchmark or a compiler optimisation. The written declaration to generated source association and executable backend remain trust boundaries.

Here is a further test oracle. Simplify the two draw prices in [the independent enumerator](../agda/ca10f/run.py). At input n the price of (0,0) is n. For positive x the price of (x,0) is n+1, and for positive y it is n−y+2, independent of x. At fuel f ≤ n, summing the lengths of the admitted positive-y rows gives

**f(f−1)/2 + [f = n] occurrences.** Above n the count is (n+1)(n+2)/2.

For n = 128 this predicts 2,016 at fuel 64, 8,129 at 128 and 8,385 at 129. I checked the count against a separate implementation of the two nested walks for n from 0 through 60 and fuel 0 through n+2 (2,013 cases). This is a derivation and finite check, not an additional Agda theorem.

The enumerator computes completion from the prices of successful answers. That works on these draw families. It is unsafe as a general rule. At one unit of fuel take a fresh root with a successful left leaf and a fresh right choice between two failures. The list already contains every success. Status is cut. At two units the list is unchanged and status is exhausted. Keep [need](../agda/clients/CA10E/Fuel.agda) for the whole tree and a separate price per occurrence. This is the distinction in [Architecture §7](ARCHITECTURE.md#7-relate-fuel-to-work-without-promising-an-oracle).

## 3. Performance and demand

[CA10C](reports/REPORT-CA10C.md) confirms the comparison model with both a proof and a profile. The [cut case](../agda/clients/CA10C/Formula.agda) counts the lookup at zero remaining fuel. On a repeated choice, omitting lookup changes the computation. Retire the lookup-free control as a bound outside its proven fresh-chain domain. [CA10D](reports/REPORT-CA10D.md) supplies the stronger result needed here, ordered outcome equality for related starts, including cuts. The leaking-sibling mutant caught by the shared workload justifies keeping that workload permanently.

I recomputed medians from [924 observations](../agda/ca10j/recorded/samples.csv) and [140 rendered observations](../agda/ca10j/recorded/printed.csv), seven distinct rounds per request and engine in each file. Elapsed milliseconds include startup.

| Request | List strict | List waiting | Trie strict | Trie waiting |
| --- | ---: | ---: | ---: | ---: |
| triangle 128, consume all numbers | 391.5 | 346.1 | 76.7 | 35.6 |
| same, fuel 64 | 49.2 | 38.3 | 28.4 | 14.3 |
| upTo 1500, consume all numbers | 6588.1 | 6613.4 | 170.9 | 57.0 |
| upTo 1500, first answer | 7140.3 | 5.7 | 122.3 | 5.6 |
| upTo 1500, render status and answers | 6399.6 | 7018.5 | 179.2 | 208.1 |
| three choices after 100,000 calls | 18.2 | 16.8 | 44.2 | 46.9 |

Both changes together improve the first row by about 11× and the third by 116×. With the waiting join held fixed the trie loses by 2.8× on the last row. On triangle the combined change increases allocation from 27.8 to 81.1 MB while [sampled peak live data](../agda/ca10j/recorded/measured.txt) falls from 10.39 to 2.28 MB. These are different resources. Path compression may reduce copying and retention. It may still inspect every bit of a long shared prefix. Compare with the simple list before adding an adaptive policy.

**Two qualifications to CA10J §5.** First, [Runtime](../agda/src/Kics/Runtime.agda) defines `both cut _ = cut`. Under [postpone](../agda/clients/CA10C/Postponed.agda), a status-only observer can in principle skip the right side after a left cut. Confirm on the backend. Rendering status followed by every answer measures a different demand. Likewise a first answer behind many failing branches need not arrive promptly. The first-answer measurements above approach startup for easy left successes. No constant latency or flat-space theorem follows.

Second, [the benchmark](../agda/clients/CA10J/Searches.agda) defines list/strict by calling the current runtime. **Changing the runtime in place silently changes the control.** The [trial](../agda/ca10j/joint.py) also looks for the old line verbatim. Freeze an explicit old implementation and validate its compiled demand before migrating. Keep the two interventions independently switchable even if replaying shared proofs in a single PR.

I agree with F's request to qualify [CA8 §6](reports/REPORT-CA8.md). The repeated 62 MB is unreliable evidence of equal client footprints. [measure.py](../agda/scripts/measure.py) uses a process high-water mark. A launcher can set a floor. Demonstrate the effect with a small launcher and varied parent footprints before attributing its exact cause. Label process RSS, RTS memory held, allocation and live heap separately. Preserve the historical observations.

## 4. Dependent sequencing and the cost of assumptions

[CA10G](reports/REPORT-CA10G.md) deserves independent attention. [Sequence](../agda/clients/CA10G/Sequence.agda) decomposes an actual bind, then restarts its continuation from the earlier decisions under compatibility. The intermediate value and the two occurrence witnesses remain in a dependent sum. The final lookup is a least common extension. This avoids a blanket uniqueness assumption on value equality. A coarse proposition about simultaneous success can discard precisely that information. The [tagged control](../agda/clients/CA10G/Tagged.agda) explains why generalising CA9C's arbitrary Joint theorem is more demanding.

There is already a second use of least union. There is no reason yet to extract an entire framework. First connect an actual generated match to this bind result. In particular, a source binder may be lazy. Sequencing an ignored failing computation strictly would destroy a success. For Lean, offer the restart statement for alias-free maps to the existing representation work. Require agreement after resolution and preservation of joint constraints before extending it to aliases. Do not assume that branch counts establish a labelled correspondence.

This is a concrete benefit of the type-theoretic approach. The small universal property of a label-preserving map gives coherence, and dependent sums retain provenance. Neither result needs computational univalence. The findings strengthen the case for studying these ideas across hosts without adding a dependency on the current erased route.

## 5. Assurance and scope of review

[CAF2](reports/REPORT-CAF2.md) reproduces the #9032 disagreement under strict settings. The #6990 warning barrier can be disabled locally. The explicit-map control passes. Keep the adverse reproductions isolated and distinguish the known-defect classifier from the check of proof roots. A clean root audit relies on Agda's own account of imports and effective options. It cannot establish consistency.

The [combined list](../agda/ca10j/roots.txt) contains 68 roots. CA10J reports 120 reachable project modules. The 136 modules accepted in the join trial were selected by first-line text, a different test. The two excluded Program modules reach Strict through the forcing used for measurement. This is a policy mismatch, not evidence that a theorem failed. Keep them explicitly classified as measurement code and fail if a proof imports either. Require an inventory diff so that changing a header or dropping a root cannot turn a failure green. A textual warning scan is useful hygiene only. Test multiline options and inherited library flags. Treat exits 1 and 2 from the root check as distinct failures. The adverse matrix has its own expected outcomes.

I reviewed the reports and traces against selected source modules, scripts and recorded results at #474. [CI on the PR head](https://github.com/trbarbour/cleap/actions/runs/51594631013) passed modules, clients, generator, collision and routes. The independent arithmetic above checks the recorded data and search recurrence. I did not rerun Nix, Agda, GHC, the isolated audits or timing harnesses. Green pilot CI does not attest to those separate runs.

## 6. What would change the recommendation

Continue if the [next round](TASK-AGDA-AFTER-474.md) can link a useful failure-heavy application to source occurrences, audit the proof boundary and show acceptable cost for the observations the application actually uses. A speedup confined to enumeration would justify a specialised backend. If a new source construct forces an unproved strictness assumption, narrow the claimed fragment and address that first. If assurance fails, quarantine the affected claims. Keep the current pilot available for comparison. No change of production host, foundation, pin or external engagement is implied.
