# REP5 — Which observations suffice for a language of clients?

24 December 2026 · Claude Code, Lean · [Ready in parallel](TASK-LEAN-AFTER-451.md#rep5) · [Common instructions and base](STREAMS.md#lean-work-after-rep1) · [Integration checks](CHECKS.md)

## Aim and dependencies

Use [Yoneda and observable behaviour](NOTE-YONEDA.md) to ask a precise question about a finite CLeaP fragment. Can agreement on a tractable family of tests guarantee agreement in **every context of a named grammar**? A positive theorem for a small grammar and a separating example for an extension are both valuable. Start from [REP3](reports/REPORT-REP3.md). It does not depend on REP4 or an Agda result.

Own new `Cleap/Bridge/REP5*.lean` and `Cleap/Tests/REP5*.lean`. Use [C6](reports/REPORT-C6.md), [TraceGenerated](../Cleap/Bridge/TraceGenerated.lean) and [the REP1 review](REVIEW-LEAN-THROUGH-434.md). Keep the model executable and the production language unchanged. No general category theory dependency.

## REP5.1 — Calibrate the mathematical claim

Write down the inputs, legal substitutions, observations and reconstruction test before proving anything. Give a small Lean proof of the two-branch example in [the note §4](NOTE-YONEDA.md). Fix two independent labelled eliminators. For an arbitrary conversion prove that preserving all result observations is equivalent to the intended pointwise conversion, using the distinguishing pair of labels. No inverse is required as a hypothesis. Show that the crossed map is invertible and commutes with uniform postprocessing yet fails this test. Explain which step needs a generic distinguishing observation.

For the CLeaP part identify the variance of each map. If invoking Yoneda formally, specify the category, representable functor, naturality and generic element. Otherwise describe the proof as a separation or context argument. Real clients may lack the identity observer on internal data.

## REP5.2 — Establish a small exact result

**Amendment after REP3.** Include a constructor-demanding constant consumer alongside whole result and projections. Replay `diagonal_agrees` and `diagonal_seen` with and without it. Contrast a constant that ignores the hole. Check whether each consumer can actually be expressed by C6. If necessary give separate grammars for C6 and its extension by this observer. Use [exposes_iff](../Cleap/Bridge/REP3Demand.lean) only with its hypotheses at a fixed map and prove any passage to reached maps and contexts. Compare the shared-use extension with [CA9C](reports/REPORT-CA9C.md).

1. Start with closed finite Boolean terms and pairs from C6, one typed hole and fresh surrounding bindings. Define an inductive grammar for a first family of consumers. Include returning the whole result, projecting either field and postprocessing an observed Boolean by a deterministic truth table. Give typing and composition rules. Fix whether the result records values, occurrence counts, ordered events or a combination. Make the observation of each result type explicit.
2. Define contextual agreement by quantifying over well-typed consumers of that grammar. Separately propose a finite basis, for example the whole-result observation and the observations reached by typed projection paths. Specify the actual result of each test independently of the candidate relation. Show each basis test is definable. Prove sufficiency for every context by induction or normalisation of consumers, including closure under legal postprocessing. Derive necessity by instantiating contexts. Do not assume an arbitrary expression computes its postprocessor strictly. If it can ignore its argument, account for this in the semantics.
3. Work with reachable partial decisions. Count events by demanded occurrences, keeping alternatives and fixed places when those are observable. Specify any renaming of internal IDs independently. When contexts introduce fresh places, explain how they remain distinct from the hole's sites. Comparing all total assignments can multiply the unused choices.
4. Tie the model to actual C6 evaluation with proved equations or a verified embedding for the stated fragment. If only a smaller theorem succeeds, name exactly the grammar and observers covered. Keep reachability, successful enumeration, search fuel and node budgets separate. An unbounded semantic theorem gives no equal-budget guarantee.

## REP5.3 — Extend one boundary at a time

Add a binding that shares the hole's computation and permits two uses, then a construct that invokes the same code afresh. State whether each is a context with a single syntactic hole. Try both orders of field demand. If the first basis fails, give the smallest separating context and the extra observation it needs, such as the joint residual decision state after a first demand. If it survives, prove the extension. For partial maps, investigate compatible union and restriction only to the extent needed for this argument. Prove compatibility on overlap and avoid counting witnesses of compatibility.

| Regression | What it tests |
| --- | --- |
| REP3's A and B | Full-pair demand can agree while second projection changes multiplicity. |
| One shared coin versus two independent coins | Separate field marginals can agree while the joint result differs. |
| One value versus two equal alternatives | Membership loses multiplicity. |
| C6's compensating mutant and REP1's exchanged sites | Counts and alternative lists can hide the origin of a demand. |
| Failure first versus slow choice first | Empty output at zero fuel can conceal exhaustion versus a cut. State which observations detect this. |

For each row give a witness context or explain why it is outside the grammar. Enumerate a small bounded sample to look for counterexamples, recording the bound, enumeration order and minimality criterion. Finite testing supplements the proof. Deliver one quantified theorem or a precise refutation of the proposed basis and a proved restricted result. Recommend only the observations with a demonstrated client. No claim of full abstraction for unrestricted Lean or CLeaP.
