# Independent review of CA4A and the next correspondence experiment

23 December 2026 · Codex · [Reviewed main at 7e3470b](https://github.com/trbarbour/cleap/tree/7e3470ba6d60c3d7324f6e5608ea0ac8ab712012) · [Report](reports/REPORT-CA4A.md) · [Trace](trace/CA4A.md) · [Previous decision test](REVIEW-CA3.md)

**Recommendation to Tim — accept CA4A and commission a bounded CA4B using a typed translation relation.** Start with several natural-number variables and a single recursion rule applied to the generated `upTo` and `shared`. Test demand order before generalising to arbitrary products. Retain the existing executable generator. Defer a second lifting and general certificate generation until we know what the recursion proof needs. This recommendation leaves authorisation with Tim.

## What the experiment establishes

I inspected [#393](https://github.com/trbarbour/cleap/pull/393), the proof statements and their uses, the generated output, the mutation and the [Agda job](https://github.com/trbarbour/cleap/actions/runs/51447280267/job/158979765392). CI accepted 30 files and confirmed 36 expected refusals. Compatible and erased builds matched the expected output. Full Cubical checking succeeded with the expected compilation refusal. I did not rerun Nix locally. The new controls below are proposed tests.

**The decision test passes.** The open proof for `double` handles an argument whose choices are already decided as well as an undecided argument. The fault in the generator survives replay and fails semantic validation. These are separate results. `double` allocates no choices of its own. `other` allocates a choice and ignores its input. A recursive function that both consumes inherited choices and makes fresh ones is the right next test.

| Claim | Independent assessment |
| --- | --- |
| Source multiplicity | [Approximation](../agda/src/Meaning/Approximation.agda) characterises membership in `parts` by a nonempty structural approximation with inverse laws. The join laws use a common upper bound. This closes the shared-enumerator concern raised after CA2. |
| Administrative evidence | In [Decisions](../agda/src/Meaning/Decisions.agda), `demand-once` gives equal demands for compatible environments, equal requested parts and compatible decisions. With the environment and yield fixed, `unique-derivation` identifies the derivations. [Narrow](../agda/src/Meaning/Narrow.agda) gives the equivalence needed when different uses see different amounts of a binding. |
| Composition | [Component](../agda/src/Link/Component.agda) separates the correspondence (`runs`), its effect on inherited decisions (`seen`) and the origin of output IDs (`holds`). [Double](../agda/src/Link/Double.agda) proves this for the actual generated body. [Caller](../agda/src/Link/Caller.agda) uses the interface under a binding and a whole-pair observation. |
| Independent rejection | The [script](../agda/scripts/check.sh) makes independent arguments share a supply. [SharedSupply](../agda/test/refused/SharedSupply.agda) proves that `freshCoins` loses 1 and `twoOthers` loses an off-diagonal pair. The refutations establish semantic failure even if a particular composition proof could be repaired. Keep both refutations alongside the rejection of `Reuse`. |

I would tighten the trace's phrase “one derivation for each set of decisions” to **at most one derivation for fixed input and observation among derivations agreeing on jointly demanded choices**. `Same?` permits a skipped computation on either side. There is no separate assignment object here, no existence theorem for arbitrary decisions, and no promise that a target trace preserves source branch labels. The proved uniqueness is sufficient to exclude extra multiplicity from administrative evidence.

### Coverage reconciled

[Coverage](../agda/src/Coverage.agda) lists 39 functions. I counted 13 closed proofs in [Reuse](../agda/src/Reuse.agda) and 19 in [Agreement](../agda/src/Agreement.agda). Four names occur in both — `coin`, `sharedCoin`, `sharedPair` and `orderedPair`. That gives **28 distinct closed declarations with proofs**, with 15 covered only by finite comparison. The 11 open entries comprise three unary components, a reusable proof for binary addition via `add-to` and `add-from`, and seven structural checks. The thirteen compositions use several rules. Only some depend on `double-component`.

The census is accurate today. `every-entry` compares names after discarding evidence tags. Relabelling `upTo` as reusable would leave it green. As certificates appear, have each proof-bearing row reference the checked witness for that declaration. Keep finite and compositional proof provenance separately inspectable, since either can inhabit the same `AgreesFor` type. A deliberate relabelling or removal should fail the corresponding coverage check.

## The main design risk — order leaks through the final state

[Runs](../agda/src/Link/Runs.agda) proves `shared-demand` for **one lifted natural** with the same final decision list `ω` on both sides. Prefix demands on a natural are especially well behaved. A literal extension to products with left-to-right joint observation would be false.

Take a pair of independent coins with IDs `i` and `j`, initially undecided. Fix the left field to 0 and the right to 1.

| Demand | Decisions made in order | Final list, newest first |
| --- | --- | --- |
| Right field, then left | `j ↦ 1`, then `i ↦ 0` | `[(i,0),(j,1)]` |
| Both fields together, left first | `i ↦ 0`, then `j ↦ 1` | `[(j,1),(i,0)]` |

The lists differ and every lookup agrees. This is a proposed counterexample to generalising the lemma verbatim. CA4A's natural-number theorem stands. Pair elimination is outside the current surface fragment. The same issue can be exercised with two environment slots without adding syntax.

**Use lookup agreement at the composition boundary.** Keep concrete lists in the runtime. Prove that a continuation gives corresponding runs from states agreeing on the IDs it can inspect, building on `elsewhere`. Preserve freshness for its own region. For exchanging two independent demands, construct inverse maps between runs and show that their final states agree by lookup. Keep state agreement as a law of those maps, so multiple proofs of agreement cannot inflate the count. A quotient of the entire runtime is unnecessary for this test.

Include the converse control with the *same* coin in both slots. The off-diagonal assignment must then be impossible. Independent per-variable runs from the same initial state would incorrectly admit it. Thread one decision state through the environment and prove that a change of traversal order preserves correlations.

## Proposed CA4B brief

1. **Define the judgement before its automation.** Index the translation relation by the typed source expression and the actual lifted computation. Prove the semantic interface by induction on its rules. Tie each application back to the registry's reified term, target and observer. Retain the independent handwritten source examples. A proof about a mistranscribed source term can still pass. Keep the reusable rules independent of the growing example catalogue by moving the small lifted vocabulary and observers they need out of `Kics.Examples` when practical (L25–L26).
2. **Generalise the environment first.** Recover addition through the new interface on two variables. Allow aliased inherited inputs. Require separation for allocations that can be demanded together. Preserve the distinction between a skipped demand and demanding an outer constructor. Test the two orders above before introducing arbitrary product arguments.
3. **Prove one recursive rule twice.** In the successor case, bind the predecessor and one suspended recursive result. A skipped result contributes no choices. Two uses demand their joint part once. For a choice in the scrutinee, retain the original ID and justify reuse of the recursive supply across mutually exclusive branches. Disallow collision between a fresh choice at the current step and a demanded descendant. Apply the same rule to [the generated bodies](../agda/expected/generated.txt) of `upTo` and `shared`, with no special semantic axiom for either.
4. **Check the following controls** by deriving the closed correspondence from the open rules. Use independent finite answers as regression tests only.

| Proposed control | Expected observation | Distinguishes |
| --- | --- | --- |
| `upTo (suc failure)` | A demand for just the outer successor succeeds once. Whole observation has no answer. | Eager evaluation of the recursive result |
| `bind x ⇐ coin inn pair x (upTo (suc x))` | (0,1), (0,0), (1,2), (1,1), (1,0), each once | Inherited decisions mixed with fresh recursive choices |
| The same binding with fields reversed | The transposed bag, even though the recursive computation runs first | A proof relying on the caller deciding `x` first |
| `shared 2` | 0 and 4 once each | Re-evaluation of the recursive result |
| Mutate `upTo 2` so the next recursive choice reuses the parent's ID | The right decision forces right again, losing 1 from the correct bag 2, 1, 0 | A collision across recursion depths that sibling argument tests miss |

**Stop for review** if either recursive case needs a stronger public law. Report the smallest distinguishing caller and whether the missing fact concerns observable behaviour or just the proof's representation of decisions. Extending the unary indices to an environment is expected. Requiring a specific allocation path, exact list order or global ID uniqueness needs separate justification. If both proofs succeed, try reflection-generated evidence for one existing declaration before expanding the fragment.

## Why the relation, and where to test univalence

The relation can describe several correct supply layouts and can mention the generated function directly. A second `lower` remains viable if it simplifies automation, but it would also need a checked connection to each emitted body. The relation still owes evidence that its rules apply to the real body. A constructor accepting the desired semantic theorem as an unexplained premise would merely move that work to each client.

CA4A supplies a better [CA5](STREAMS.md) experiment than counting lines in the tag selector. In `Link.Component`, `along` replaces the base of a dependent sum and uses an explicit coherence argument. Compare its existing proof with a Cubical library equivalence for dependent sums and with transport along univalence. Use the same dependent family and require agreement on the induced maps a caller observes. Count the conversion between builtin equality and paths, open-term reduction and checking time. Credit a reusable library lemma separately from univalence. Keep the executable core unchanged.

The reported increase from about one minute to three and a half minutes warrants timings by mode and mutation before optimisation. Keep the independent fault test. The next architectural decision should turn on whether the recursive rule is reusable and how much declaration-specific proof remains.
