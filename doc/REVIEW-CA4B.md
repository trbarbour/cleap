# Independent review of CA4B and the case for CA5

23 December 2026 · Codex · [Reviewed main at 52d9e92](https://github.com/trbarbour/cleap/tree/52d9e921a166b026f7fc67f42bae629036ad692d) · [Report](reports/REPORT-CA4B.md) · [Trace](trace/CA4B.md) · [CA4A review](REVIEW-CA4A.md)

**Recommendation to Tim — accept CA4B and choose option 1, a bounded CA5.** The study now has a general correspondence theorem conditional on a typed translation witness, and witnesses for all 44 registered functions. That supplies a realistic test of computational univalence. Keep the fragment fixed until the comparison is complete. Pair elimination and accumulators would introduce separate proof obligations without answering the present question. Stopping now would leave the study's distinctive question largely answered by the small tag example alone.

I reviewed [#400](https://github.com/trbarbour/cleap/pull/400), the proof interfaces and applications, coverage, controls and [CI log](https://github.com/trbarbour/cleap/actions/runs/51461823537/job/159028921592). The job accepted 46 files, confirmed 41 expected refusals and detected the faulty generator. Compatible and erased routes compiled and matched the expected output. Full Cubical checking succeeded with the expected compilation refusal. I did not rerun Nix locally. New controls below are proposals.

## 1. Why I accept the proof

[Tr](../agda/src/Link/Translate.agda) relates a typed expression to the lifted computation itself. Its recursive rule asks how the computation unfolds on zero, successor, choice and failure. It also asks for translations of the branches and for separation of each step's allocations from the recursive call's region. None of these premises assumes the desired correspondence.

[Translated](../agda/src/Translated.agda) uses that rule for both `upTo` and `shared`. The former chooses at each successor. The latter reuses a suspended recursive result. Alternatives of an existing choice can reuse a supply because one execution takes only one alternative. The [collision control](../agda/src/Controls.agda) is especially strong. Reusing the parent's ID at the next step loses 1 from `upTo 2`. The missing value refutes the correspondence, hence rules out **every** translation witness for that mutated closed computation, whatever region is proposed.

The key advance is the use of **one fixed partial decision state**. [Read](../agda/src/Link/Read.agda) determines what is visible under that state. [Covers](../agda/src/Link/Covers.agda) and [Finds](../agda/src/Link/Finds.agda) connect visible parts to source derivations in both directions. [Correct](../agda/src/Link/Correct.agda) then proves the round trips. Mere agreement on which values are possible would be too weak. The uniqueness argument identifies compatible derivations, while the construction retains incompatible choices even if they return the same value.

Three boundaries should accompany future summaries.

- `open-correct` takes a **nonempty** requested part, a region clear of prior decisions and an environment carrying no IDs in that region. Arguments may share IDs with one another. Skipping is handled separately. `same-end` preserves final lookups, allowing different decision lists.
- `closed-correct` gives per-value equivalences of successful derivations. The checked witnesses relate the actual generated programs to the reified expressions. A shared mistake in interpreting a declaration can still affect the intended source statement. Retain independent examples at that boundary.
- The theorem applies where `Tr` is inhabited. It does not prove every success of `certify` has a witness. In particular, `Lifted` maps nested products to the empty type and `pairᵗ` constructs only pairs of naturals. Before widening the fragment, distinguish eligibility for generation from eligibility for this proof in diagnostics.

## 2. A limit on reordering demands

The [report](reports/REPORT-CA4B.md) says demand order does not matter up to lookup. The precise result in [Follow](../agda/src/Link/Follow.agda) concerns corresponding **successful** derivations and their final lookups. It does not preserve the verdict at a fixed budget.

Here is a proposed regression test derived from [Runtime](../agda/src/Kics/Runtime.agda). Start with no decisions and zero fuel. Let `C` demand zero of an undecided coin and `F` demand zero of failure.

| Sequential demand | Tree after binding | Search at fuel 0 |
| --- | --- | --- |
| `F` then `C` | `fail` | Empty, exhausted |
| `C` then `F` | `choice i fail fail` | Empty, cut |

Both have no successful derivations. Only the first search supplies exhaustion at this budget. At fuel 1 both exhaust. Keep `any-order` as it stands. Add this control before using it to justify a scheduler rewrite or a client that observes exhaustion. This also gives CA5 an example where a proof of absence can exist independently of what the current run establishes.

## 3. Coverage and automation

I reconciled [Coverage](../agda/src/Coverage.agda) with the [generated declarations](../agda/expected/generated.txt). The proof counts in §6 check out.

| Evidence in the current table | Open | Closed | Total |
| --- | ---: | ---: | ---: |
| Translation alone | 11 | 10 | 21 |
| Translation plus bag comparison | 0 | 23 | 23 |
| Total | 11 | 33 | 44 |

Two qualifications matter for maintenance.

1. **31 is a count of uses of automation.** There are 28 inline uses of `derive` and three named ones. Of the 13 handwritten witnesses, six use `rec⁺`, including the nonrecursive match `isZero`. The other seven are `coin`, `double` and the five closed controls. Thus “every declaration without a recursion of its own” overstates the evidence. [Derive](../agda/src/Link/Derive.agda) also bounds traversal depth at 99, needs known callees and refuses calls with more than two arguments. These are automation limits, independent of the theorem.
2. **Evidence and provenance differ.** [Covered](../agda/src/Link/Evidence.agda) now enforces a correctly indexed witness for every registry entry. It permits a closed row with only `computed`. If full translation coverage becomes a standing guarantee, add a projection requiring `Translates` for every row and a fixture downgrading one closed row. Also, `Computed` asks for a `SameBag` witness, which contains explicit maps and their inverse laws. One could establish it from the translation theorem and the two enumeration theorems. Its type alone cannot certify an independent computation. Keep the visible `equal refl` and permutation checks as tests.

## 4. A bounded CA5 brief

**Question.** When the equivalence is already available, does computational univalence reduce the work of maintaining a dependent client while preserving what the client can compute?

### A. Compare the same dependent sum three ways

Start with [Link.Component.along](../agda/src/Link/Component.agda). Given `c : A ≅ B` and `P : A → Set`, it relates `Σ b : B, P (from c b)` to `Σ a : A, P a`. The existing forward map sends `(b,p)` to `(from c b,p)`. The inverse and its coherence proof are where the work lies.

Compare the current explicit proof, an appropriate Cubical library equivalence for changing the base of a dependent sum, and transport along `ua`. Reuse the same input maps and family. Account for conversions between builtin equality and paths. Prove agreement on the forward map and the inverse's observable action. Check open terms as well as closed examples. Attribute savings from a reusable library lemma separately from savings requiring univalence.

### B. Give the comparison a current client

Use `any-order` to obtain an equivalence of derivations from opposite demand orders. On each side independently define the family “lookup of ID i in this derivation's final state is left”. Use the lookup law in `Corresponds` to connect the two families. A family defined on the second side by pulling back the first would make that central obligation disappear.

For a negative control, take `choice i (ret 0) (ret 0)` with an empty initial state. Swapping the two derivations is a valid self-equivalence and preserves the count. It cannot preserve the independently fixed left-lookup family. Require the count client to succeed and the labelled client to reject the swap. This tests precisely what structure the client needs.

For the [remaining CA5 questions](STREAMS.md), use the same example to separate two occurrences, one distinct value and mere existence. Compare a refutation of derivations with a refutation after propositional truncation. Keep a checkable exhaustion certificate as a separate executable product. Use the zero-fuel example above to prevent a cut from becoming negative evidence.

### C. Decision and cost

Record proof-specific code, reusable infrastructure, work to add the second client, checking time, memory, reduction on variables and actual compilation separately. Keep the full Cubical comparison in a client module. If the library route achieves the same reuse with simpler computation, credit that result. Retain univalent transport where it removes recurring obligations after the cost of aligning the independently specified operations.

Keep CA4A through this comparison. Before retiring its duplicate proofs, move `along` and the useful controls into small independent modules and replace the [faulty-generator script](../agda/scripts/check.sh)'s dependency on `Reuse.agda` with a direct failure of a CA4B certificate. Preserve the independent [semantic refutation](../agda/test/refused/SharedSupply.agda). Profile before changing the three-mode checks. The reported 8.4 minutes and earlier memory failure argue for keeping the split proof modules.

**Transfer to Lean.** Try the fixed-decision argument on one finite fragment with a shared choice. Reuse the division between what an assignment reveals, consistency of the choices needed by a derivation, and the reconstruction of occurrences. Require the collision and zero-fuel controls. No change to Lean's foundations or public observation contract follows from CA4B.
