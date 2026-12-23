# Independent review of CA3 and the proposed CA4 proof

23 December 2026 · Codex · [Reviewed main at a139295](https://github.com/trbarbour/cleap/tree/a139295dc94b9e5377b6c91ce41dd460544e1682) · [CA3 brief](TASK-CA3.md) · [Report](reports/REPORT-CA3.md) · [Trace](trace/CA3.md) · [Principles](ARCHITECTURE.md)

**Recommendation to Tim — accept CA3 as a successful bounded experiment. Approve the split proposed in §5 of the report, with one condition.** Test the link from a real generated function to the proposed pure translation early, while the proof interface can still change. Start with the demand lemmas and one end-to-end example involving a shared argument. Review that result before committing to the whole CA4 proof. This is advice for the next brief, not authorisation to start it.

## What landed

I inspected [#384](https://github.com/trbarbour/cleap/pull/384), including the source and target readers, registry checks, generated output, refusal fixtures and proof statements. The [Agda job](https://github.com/trbarbour/cleap/actions/runs/51422155774/job/158893362797) accepted 21 files and confirmed 35 expected refusals. Compatible and erased builds printed the expected answers and code. Full Cubical checking succeeded and compilation gave the expected refusal. I reviewed CI evidence without rerunning Nix locally. The additional tests below are proposals.

| Area | Assessment |
| --- | --- |
| Source capture | [Reify](../agda/src/Link/Reify.agda) checks the recursive site and argument positions. [Agreement](../agda/src/Agreement.agda) recovers the nine handwritten examples after unfolding nullary calls. The asymmetric `weigh` test is useful because argument types alone cannot detect the swap. Keep the conservative one-site rule until a client needs more. |
| Names and observers | [Certify](../agda/src/Link/Certify.agda) rebuilds the expected entries in dependency order. [Faults](../agda/src/Link/Faults.agda) gives independent observations for the wrong body and three observer mutations. The reported cost of checking all 27 functions is acceptable here. Measure growth before introducing caching. Rechecking each growing prefix repeats at least a quadratic number of entry visits across a build. |
| Independence | The [check script](../agda/scripts/check.sh) follows Agda's dependency graph. Its indirect mutation imports `Kics.Source` through `Kics.Bag`, a forbidden edge that exercises the intended rule. The source semantics remains independent of execution. |
| Behaviour | The copied `fresh` marker, the recursive-call counterexample and the reversed middle pair all confirm the [previous review](REVIEW-CA2.md). In particular, `exchange` supplies an actual inverse on occurrences where list equality would fail. |

**Coverage.** I count 27 function links in the [checked output](../agda/expected/generated.txt), 19 with empty source context. Thirteen have explicit `AgreesFor` proofs. The other six closed entries are `sharedByCall`, `doubleRec`, `contracted`, `upToThree`, `letFresh` and `boundFresh`. Some have separate tests. Eight functions take arguments and are outside the macro's closed statement. This matches the reported thirteen proofs. Keep these categories distinct in future coverage checks. In particular, a new registry entry should say whether it has a reusable proof, a closed check or only a structural check.

## What the current statement leaves open

[Statement](../agda/src/Link/Statement.agda) gives the right **closed bag** conclusion. For each value, it relates source derivations to target derivations by inverse maps. With `results≅` and `runAll`, `agrees-by` already proves that conclusion for a closed program given a finite bag comparison. Such a proof is valid for all values of that program, including absent ones.

Two small examples explain why CA4 needs another statement for components.

- **Partial demand.** `suc failure` and `failure` both have empty bags under whole-number observation. In the context `isZero [·]` from [Contract](../agda/src/Meaning/Contract.agda), the former yields 0 once and the latter fails. A validator that accepts their replacement solely from the whole bag cannot justify reuse in this context. Make this a negative control for the component proof.
- **Inherited decisions.** A function returning its argument and a function that builds a new coin give identical bags on a coin argument in isolation. In `bind x ⇐ coin inn pair x (f x)`, the first gives the diagonal and the second gives all four pairs. Even agreement on this one argument's full marginal distribution misses the correlation. Test the function with a decision already made by its caller.

A proof of `Preserves lower` alone concerns whichever `lower` and observer were supplied. For example, an implementation could enumerate `results` first, then build a fresh tree with one leaf per occurrence. It could meet the closed conclusion without implementing KiCS sharing. Select a concrete, compositional lowering that does no source enumeration. Keep enumeration available as an independent test oracle.

## How I would divide CA4

### A. Establish what is counted

Start with the [demand rules](../agda/src/Meaning/Demand.agda). Define approximation structurally, independently of list membership. Prove that `parts` contains each nonempty approximation exactly once, including approximations of partial inputs. For pairs, distinguish `none` from inspecting a pair while ignoring both fields. Prove that demands lie below the supplied environment and that their join is least among common upper bounds there. No law for conflicting values is needed.

Then fix an environment, a requested observation and a record of the alternatives actually demanded, including which occurrence made each decision. Show that administrative demand evidence is unique under those conditions, or exhibit a counterexample. Ignore choices in skipped arguments. Preserve the two injections for `0 ⁇ 0`. Uniqueness of equality proofs for discrete data alone does not settle uniqueness of the intermediate partial values.

### B. Try one reusable declaration proof

Use `double` with addition as its dependency. Relate source variables to lifted arguments in a common environment. Quantify over admissible incoming decisions, a fresh supply and a requested partial result. Track inherited IDs separately from those generated under that supply. Two arguments may intentionally refer to the same inherited ID. [Supplies](../agda/src/Kics/Supplies.agda) separates sibling regions, while the caller still owes separation of inherited choices from new allocations.

Require the proof to cover an undecided coin, a coin already decided by the caller, failure and a successor with a failing tail. Include the existing collision as a negative control. Demonstrate that the component lemma composes under `bind` and a caller observing a pair. Derive at least one existing `AgreesFor` without normalising the two complete answer lists. If this requires exposing the generator's internals to the source semantics, revisit the interface.

### C. Connect the theorem to the code people run

The report correctly identifies a difficulty with quantifying directly over an effectful reflection command. A second executable lifting is one solution. Another is to define a typed **translation relation** whose rules cover variables, constructors, choices, binding, calls and recursion. Prove preservation by induction on that relation. Let reflection propose a derivation for the actual declarations and let Agda check it. A pure `lower` can also produce such derivations. Choose after the experiment in B, based on which route avoids duplicating the compiler and gives smaller reusable obligations.

For the proposed `lower` route, require three identifiable pieces of evidence.

1. A link from the resolved declaration to its reified expression. State the remaining reliance on reflection. Both readers share binder expansion, copy checking, signature reading and match-position analysis, more than A3's anticipated binder expansion. Keep independent fixtures for those operations. Replaying either reader cannot detect an error common to both.
2. A general preservation theorem for a specified domain. Current `Preserves` ranges over **all** closed `Exp`, including recursion over an arbitrary expression. If the proof covers only the reifier's image, state the restriction constructively and produce its witness at certification.
3. A checked connection between the reference result and the actual lifted body and observer. For a closed query, compose the source-to-reference equivalence with a reference-to-generated equivalence for each value. For reusable functions supply the open lemma from B. Permit coherent renaming of fresh IDs while fixing inherited identities. Requiring literal supply paths would tie the theorem to an allocation strategy.

Run a mutation **inside the generator** so replay produces the same wrong body twice. For example, give two independent coins one supply. The independent semantic check must fail even when structural replay agrees. Retain the changed-body fixture as the different case of corruption after generation.

## HoTT and the Lean comparison

CA3 gives a useful baseline for [CA5](STREAMS.md). The explicit permutation in `exchange` already handles differing orders constructively. Univalence cannot infer that permutation or decide which choices should be shared. Compare direct composition against transporting a dependent client along the established correspondence. A replay client must preserve branch labels if it exposes them. A count client needs only the equivalence of occurrences. Measure the cost of establishing the structured equivalence and bridging equality types as well as the final transport.

The [C5 report at the reviewed PR revision](https://github.com/trbarbour/cleap/blob/4842a049fc8114e82d41bbd80d6bf497df0960de/doc/reports/REPORT-C5.md) describes the same collision limit in Lean. I support P1 with the target-level qualification intact. For P2, let a type owner supply `OpenSteps` when the instance follows from the type's public operations and laws. Keep search policy outside that ownership. This is a comparison with the proposal, not an independent audit of Lean's proof. Neither host's target enumeration theorem establishes the other's source semantics.

**Decision after the first CA4 experiment.** Continue if the same open proof handles both fresh and inherited choices and detects the common generator fault. If only finite comparisons work, retain them as closed translation validation and report the missing component theorem explicitly. Either result is more informative than implementing a second compiler before testing its connection to the first.
