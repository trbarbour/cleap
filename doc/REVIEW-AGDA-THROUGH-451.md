# Independent Agda review through #451

24 December 2026 UTC · [Reviewed main](https://github.com/trbarbour/cleap/tree/13da230ec2a699225f8abf48038cd8f566b4593b) · [Claude's joint review](REVIEW-CA8-CAF1.md) · [Parallel assignments](STREAMS.md#agda-after-the-joint-review)

**Continue the compatible Agda core as a candidate host through a bounded CA10 round.** Trial the smaller `Answers` interface for clients. Retain CA8's provider evidence and make stronger observations opt-in. Keep full and erased Cubical work as checked experiments. Hold the pin, add no new erased theorem clients, and leave Lean as the production host. This round tests the proposal before any permanent interface or host decision.

## 1. How far the evidence goes

I read the five reports and traces, inspected the relevant definitions, scripts and CAF1 observations, and checked the two arguments printed in #451 against the source interfaces. The [CI run on #448](https://github.com/trbarbour/cleap/actions/runs/51547935325) passed all five parts introduced by [#449](https://github.com/trbarbour/cleap/pull/449). Its logs confirm 98 accepted files, 78 expected refusals, the compiled search clients and the recursive collision. The joint review's appendix is Markdown. Those jobs do not check the appendix, the isolated compiler matrix or the timing claims. I did not rerun Agda, Nix or the compiler builds. I independently counted the identifier comparisons below.

| Work | Verdict and qualification |
| --- | --- |
| [CA8](reports/REPORT-CA8.md) | Accept. [UpTo](../agda/src/Search/UpTo.agda) constructs a translation for variable numerals and the duplicate pair. [Certificate](../agda/src/Search/Certificate.agda) uses `find-sound` to separate positions even on cuts and reconciles the exact and sound maps. The link starts at [source-of](../agda/src/Search/Sources.agda). It does not verify arbitrary written queries or the executable toolchain. |
| [CA9A](reports/REPORT-CA9A.md) | Accept. [one-question](../agda/clients/CA9A/Labels.agda) reconstructs the map from two named observations. [Canonical](../agda/clients/CA9A/Canonical.agda) takes preservation and uniqueness as obligations. Use the pattern where a second route really needs coherence. A third implementation is a useful prompt to consider generalisation. Two can already justify it. Keep the structure-specific proof local. |
| [CA9B](reports/REPORT-CA9B.md) | Accept for the [client grammar](../agda/clients/CA9B/Clients.agda). The induction handles data-dependent continuation after lookup. Conversely one lookup suffices to distinguish unequal observable states. The empty law establishes the starting relation. A client with access to raw length, pop or history needs a different contract. Use normal forms for deterministic presentation and a quotient only when equality itself is consumed. |
| [CA9C](reports/REPORT-CA9C.md) | Accept with the premises of [pairs≅](../agda/clients/CA9C/Pairs.agda). The fixed-decision `Joint` laws and local uniqueness of value equality proofs matter. [Bridge](../agda/clients/CA9C/Bridge.agda) needs an exposed pair for its source result. Keep the compatible-pair argument and the least union. Defer moving lemmas into shared code until a second use survives review. |
| [CAF1](reports/REPORT-CAF1.md) | Accept the adverse results for tested configurations. Limit “no available Agda” to the tested matrix. No affected pilot theorem was individually refuted. The compatible core avoids the demonstrated routes on the inspected dependency graphs. That is a narrower claim than consistency or compiler correctness. |

I agree with the five corrections in #451 §5. In particular, CA5's crossover was extrapolated. The present dependent clients still need observation equations. The studies justify explicit maps for these clients. They leave the general mathematical value of univalence open. Revisit transport for a concrete client with a missing capability, or reassess the toolchain when the evidence changes. A fixed compiler alone supplies no use case.

## 2. What the smaller certificate buys and what it forgets

Write M for the positions returning a fixed value and S for its source derivations. The proposed `founded` maps M to S. `once` makes that map injective. On exhaustion `all` supplies a bijection and `agrees` fixes its forward map to the one already given. Hiding tree and scheduler lets a client compare the generated search with the source evaluator. Composition through S proves equal completed bags and equal commutative folds. Injection into a finished run is stronger than mere inclusion of values.

**One new consequence.** Hold `founded` fixed. Any two proposed inverse lookups on an exhausted run return the same position for each source derivation. Both positions map to that derivation by the inverse laws and `agrees`, so `once` identifies them. This is the [fixed-reader argument](NOTE-REPRESENTATION.md#canonical-maps-in-lean) again. It determines the inverse pointwise. It does not determine the reader.

Two controls should accompany the new interface.

* **A consistent permutation passes.** For CA8's two equal answers, swap the two source occurrences in both `founded` and the bijection, adjusting its inverse. All four fields still hold. [Consumer.wrong-listing](../agda/src/Search/Consumer.agda) rejects a different experiment, swapping the enumeration while keeping the reader fixed. To attest which branch actually ran, require a commuting equation with a separate trace or a particular provider's occurrence map. Do not derive provenance from cardinality or from the four fields alone.
* **A provider that always returns an empty cut passes.** Both maps out of empty membership are vacuous and exhaustion is impossible. Even nonempty cuts need not be nested at different budgets. Retain a separate progress theorem for each scheduler. For this finite search, seek occurrence inclusion as fuel grows and eventual exhaustion. No global liveness claim follows for infinite search.

Keep `Certificate.this-run` for the present scheduler. A second scheduler cannot in general supply it. Give the alternative its own relation to the run and build `Answers` directly. The published `reference` is a useful independent evaluator. Feeding it the same source leaves the trusted source association untouched. Keep the API small by placing the scoring corollary in a client module and inspect emitted imports before claiming any link-size saving.

## 3. Performance has a concrete suspect

The [generated equations](../agda/expected/generated.txt) and [query wrapper](../agda/src/Search/Programs.agda) settle an important part of the cost question. The first choice of `upTo n` starts at `left []`. Each recursive right descent calls at `left (right s)`. In [Kics.Runtime](../agda/src/Kics/Runtime.agda) the bits are prepended. At depth d the identifier is the word 01 repeated d times followed by 0. Every earlier word is a proper prefix in the **comparison order**. Each left result is a deterministic numeral.

Consequently on a fully forced, sufficiently fuelled run with n choices, at depth d the missing lookup scans d bindings. Comparing with depth j below d visits 2j+1 matching bits and makes one final length check. Summing gives d² matching bits at that lookup. Across depths 0 through n−1 the model gives

* n(n−1)/2 bindings scanned,
* n(n−1)(2n−1)/6 matching bits,
* (n³−n)/3 calls of `sameID`, counting terminal calls.

| n | Bindings scanned | Matching bits | Calls including terminals |
| ---: | ---: | ---: | ---: |
| 600 | 179,700 | 71,820,100 | 71,999,800 |
| 1,500 | 1,124,250 | 1,123,875,250 | 1,124,999,500 |

I generated those words independently and compared every earlier word with each new one. The call ratio is about 15.63. CA8's plain elapsed ratio is about 14.57. This explains why cubic growth is plausible without fitting an exponent to two samples. The calculation counts source calls under the stated evaluation. Profiling remains necessary. GHC optimisations, numeral observation, allocation, list construction and [rendering](../agda/clients/Asking.agda) still need separating. At an open choice even zero fuel entails lookup before cutting.

A persistent bit trie makes a lookup and insertion follow one path. On this workload the sum of path lengths is quadratic. Prefix sharing in the final trie need not prevent quadratic allocation when updates rebuild paths. A store change can leave answer materialisation dominant. Require agreement at the same fuel, including cuts, before crediting a speedup. Restrict any stop decision to the measured bottleneck and representative workload. One synthetic chain cannot settle host viability.

CA8's timings also distinguish checking from execution. The certified and erased builds each check in about 120 seconds against 31 for plain. The 0.63 MB executable difference does not identify what the linker retained. Measure generated dependencies and binary contents separately. The reported timing ranges do not establish a general zero runtime cost for evidence.

## 4. Stores, compatibility and Lean

The `JointStores` sketch correctly bridges CA9B's lookup orientation by symmetry. Its `either-side` compares running the **same sequential client** from two lookup-equivalent initial unions. It does not by itself model search, where both children must inherit separate extensions of the same parent. A shared mutable table leaking a decision from the first branch can satisfy ordinary single-history examples and fail here. Require a branching test and a relation on successor states. Appending behind an existing binding is valid only when the decision agrees or is absent.

For partial reports the missing-left-right pattern explains the obstruction to a single equality key. If one left report is compatible with both right alternatives, their keys would coincide. A second left report cannot then accept just one. This rules out that pullback presentation on the original sides. Total reports and other categorical presentations remain available. Distinguish the relation selecting pairs from the operation forming their least common extension.

For [REP4](TASK-REP4.md) retain a small independently checked Lean client lemma. Spend the effort on reachable states in [DecisionMap](../KicsLean/Search.lean). Raw equality sees alias orientation. Marginal possible values lose joint constraints. Neither is the complete observation. Check the no-shadow invariant for each producer before using it to reason about `hasAlias` and length-bounded `canon`. Distinguish lookup at a raw key from model agreement after resolution. Preserve the tests for a history-sensitive observer.

For [REP5](TASK-REP5.md) use least union and restriction as inputs to a theorem for its named grammar. Hiding a conflicting key defeats the converse. Test both projections of the same scrutinee with [REP3](reports/REPORT-REP3.md), including a choice before the pair constructor. Keep the four counts 2, 2, 1, 0 and the three-compatible-pairs witness. Check labels as well as counts. Offer the search-independent statement to Q22 as a separate corollary after identifying the source reader. These are recommendations to the Lean stream.

## 5. Foundational decision

The [recorded matrix](../agda/caf1/recorded/observed.txt) includes both false/true disagreements on the pin. The [runner](../agda/caf1/run.sh) suppresses `UnsupportedIndexedMatch` in its diagnostic matrix. The joint review's strict rerun establishes a different observation. Fatal warnings catch the reported #6990 example there, while the #9032 import still allows the disagreement. Record both policies in a durable test. Suppressing the warning is appropriate only for isolated diagnosis.

At review, Agda [#9031](https://github.com/agda/agda/issues/9031), [#9032](https://github.com/agda/agda/issues/9032) and [#6990](https://github.com/agda/agda/issues/6990) remained open, as did proposals [#9033](https://github.com/agda/agda/pull/9033) and [#9034](https://github.com/agda/agda/pull/9034). [#8974](https://github.com/agda/agda/issues/8974) was closed. The combined candidate still exhibits #6990 in CAF1's permissive run. Do not upgrade on this evidence.

I endorse #451's proposed comment change at the next edit of `agda/scripts/check.sh`. Include #8974 and describe the primitive-name scan as hygiene. An ordinary use of Glue can expose the problem without a client mentioning the primitives.

Two gaps deserve action. The current dependency check focuses on `Search.Consumer`. The other primary roots need their own closure evidence. Also, the judge recognises specific bad output and accepted declarations. An arbitrary compile failure in a negative program is not evidence of the intended semantic refusal. Separate “defect observed”, “control or infrastructure failed” and “targeted regression excluded”. Even passing every known probe would give only the last of these.

## 6. Next decisions

Start the [eight independent assignments](STREAMS.md#agda-after-the-joint-review) on the landed baseline. Trial the interface and the alternative search in parallel. Combine them only after individual review. Compare performance using the same workloads and keep the baseline implementation available. At the joint decision retain the compact interface if independent clients use it without accidental scheduler dependencies. Adopt a store only with proved agreement and a reproducible gain on the intended workload. If assurance fails, quarantine the affected claim. If the benefit is too small, keep the reference and report the limiting cost. Any production adoption, foundational change or upstream message remains Tim's decision.
