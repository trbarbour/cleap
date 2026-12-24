# CA9C — How should sharing and partial demand compose?

24 December 2026 UTC · Assigned to Claude Code · [Parallel work and common checks](STREAMS.md#five-parallel-agda-assignments)

**Test a categorical account of successful occurrences against CLeaP's existing fixed-decision argument.** Identify exactly when a product or pullback describes a pair of computations, and what replaces equality of reports when one side need not demand a choice.

Own `agda/clients/CA9C/`, `agda/test/refused/CA9C/` and optional standalone checks in `agda/ca9c/`. Start from main with landed CA7. Use [CA4B](reports/REPORT-CA4B.md), [CA5](reports/REPORT-CA5.md), [Orders](../agda/src/Orders.agda) and [the category note §§6–8](NOTE-CATEGORY-THEORY.md). Work independently of CA8, CA9A, CA9B and CAF1.

## 1. Begin with successful occurrences

Use a finite fragment with two branches, failure, pairs, shared binding and partial observation. Represent successful occurrences with the alternatives they actually read. Distinguish equality of returned values from identity of occurrences. Name the objects, maps, equality and observations of each proposed universal property. An elementary presentation by functions and pointwise equations suffices.

* Under disjoint choice regions and complete demand, give pairing, projections and uniqueness for independent occurrences. State where independent allocation enters the proof.
* For total reports on a fixed shared domain, form pairs whose reports agree. Give the commuting square, factorisation from every compatible pair of maps in a common context and pointwise uniqueness. Show how the diagonal arises for two uses of the same coin.
* Establish the needed proof irrelevance of compatibility locally or represent compatibility by a decision with unique positive evidence. Counting arbitrary witnesses of agreement must not change the answer count.

## 2. The case that should defeat equality of final stores

Model finite partial decisions with an explicit extension order. Relate representations by lookup if their order of writes differs. State compatibility as agreement on the intersection of domains. Prove that compatible assignments admit a least common extension given by union, unique at the chosen equality, and that incompatible assignments cannot have a common extension. Use the existing lookup convention and state any consistency or freshness invariant.

Prove that restricting the merged assignment to a fixed subset commutes with merging the restrictions, under the stated hypotheses. Give a counterexample to inferring global compatibility from restrictions that hide a conflict. Distinguish a least upper bound of partial assignments from the pullback of total reports.

Construct the comparison between compatible occurrence pairs and the chosen demand semantics in both directions. Require inverse laws for the stated fragment, preserving values and demanded branch labels. Remove any dependence on arbitrary completions of unobserved choices. Prove at least one bridge to an existing CA4B definition or lemma on a shared example. If the proposed correspondence fails, give the smallest counterexample and a corrected restricted theorem. Identify any evaluation-order information that has to be handled separately.

## 3. Controls with independent predictions

| Example | Required distinction |
| --- | --- |
| Two fully demanded fresh coins, then a shared coin used twice | Four independent pairs versus the two diagonal pairs |
| Fresh pair observed only at its first component | Two first-component occurrences. The unused coin contributes no factor. |
| One empty assignment and one left decision on the same potential domain | Compatible despite unequal reports. With both empty, completing the missing bit artificially doubles the count. |
| Opposite demanded alternatives at one shared identity | No compatible pair |
| Two choices both yielding zero | Preserve both occurrences even though the distinct answer is unique. Swapping labels defeats a label-sensitive client. |
| Failure before a coin and the reverse order | At zero fuel both return an empty list. Check exhaustion versus cut using the existing `Orders` example. |

Include a non-strict example with failure in an undemanded component. Do not extrapolate equality of successful occurrences to equal finite budgets, scheduler behaviour or progress.

## 4. What can observers forget?

For finite completed results compare lists, bags and finite sets via folds. Exhibit the singleton map, unit and combination laws. Prove that a fold into a commutative monoid respects permutation and that idempotence also permits duplicate removal. Show uniqueness of the extension from singleton scores in the representation used. State the equality and decidability hypotheses. A relation on lists with well-defined folds suffices. Avoid introducing a new quotient library.

Give concrete observers separating reordering from duplicate loss. Explain why these forgetful maps supply no reconstruction of discarded order or multiplicity. Use the compatible core for the main reasoning and identify any genuinely additional Cubical result separately.

## Evidence and decision

Follow the [common checks and handoff](STREAMS.md#five-parallel-agda-assignments) in a separate PR. Write `doc/reports/REPORT-CA9C.md` and `doc/trace/CA9C.md`. Link every verdict to a definition, proof, executable result or precise obstruction. Distinguish formal results from examples and proposed generalisations.

Compare the resulting proof with CA4B's fixed decisions, lookup agreement and reconstruction. Identify a reusable lemma, a redundant abstraction or an obstruction. Bound the claim to the fragment proved. Propose a regression or simplification for Lean and Agda without editing either shared implementation.
