# Cubical Agda after CA5 and CA6

24 December 2026 UTC · Independent architectural review following [CA4B](REVIEW-CA4B.md)

**I recommend closing active development and keeping `agda/` on main as a checked reference.** Accept [CA5](reports/REPORT-CA5.md) as the bounded experiment requested. I support the direction of [PR #415](https://github.com/trbarbour/cleap/pull/415), with two qualifications for the final account. The study observed no break-even point for univalence. Also, the proposed transfer to Lean needs an explicit argument about event order. Neither issue warrants another Agda step. The decision to close remains Tim's.

I reviewed [#410](https://github.com/trbarbour/cleap/pull/410), the implementation on main at `161a7e7c`, and the proposed [CA6 report](https://github.com/trbarbour/cleap/blob/cf2d1c47bb56392df5425117fe07f018d5c53e21/doc/reports/REPORT-CA6.md) and [trace](https://github.com/trbarbour/cleap/blob/cf2d1c47bb56392df5425117fe07f018d5c53e21/doc/trace/CA6.md). CA6 is a synthesis. For execution I inspected the [Agda job on #410](https://github.com/trbarbour/cleap/actions/runs/51473585020/job/159068706693) and the checks it runs. I did not repeat the Nix build or timings.

## 1. What should survive the study

The strongest result is the separation of three obligations. Give the source an independent meaning. Show that one assignment of decisions makes both sides read the same relevant choices. Then reconstruct individual successful occurrences in both directions, with inverse laws. This last step matters even if every possible answer has already been accounted for. Two occurrences of zero can collapse to one while maps in both directions still exist.

[Coverage](../agda/src/Coverage.agda) currently has 21 entries using `translated` and 23 using `both-ways`. All 44 therefore carry translation evidence. The extra finite bag checks overlap that population. Read CA6 §2 as covering closed observations and the corresponding conditional statements for open terms. Keep the environment, demand and region hypotheses when citing the latter. The result concerns the reified source and the program linked by a witness. It leaves open whether reification captures the author's intention and whether the generator always produces a witness. A future computed-only entry would need to be counted separately.

The [check script](../agda/scripts/check.sh) is part of the evidence. The faulty generator passes its own replay and the independent meaning exposes the error. CI confirmed that control, 53 accepted files, 44 expected refusals and the output comparisons in both compiled modes. The [answer file](../agda/expected/answers.txt) contains 32 exhausted searches, two cuts and two Boolean observations. The last two exercise the explicit moved test. These runs cannot establish the behaviour of the full Cubical clients or the cost of production search.

Keep CA4A's duplicate proofs for now. Extracting [Along](../agda/src/Link/Along.agda) clears one dependency. The mutation check still expects a particular failure for `twoOthers` in `Reuse.agda`. Before any deletion, make the same mutation fail directly at a CA4B translation witness and retain the independent `SharedSupply` refutation. There is little benefit in doing that migration merely to archive the study.

## 2. What univalence bought

[Orders](../agda/src/Orders.agda) gives the experiment its force. Each side defines “went left” from its own final decisions. The lookup theorem supplies `same-left`. Defining the second predicate by pulling back the first would have assumed away the semantic question. Once this law is available, [transport](../agda/src/Univalence/ByTransport.agda) moves a dependent client including its laws in one operation. This is a genuine abstraction benefit for a new record shape.

[Compare](../agda/src/Univalence/Compare.agda) also shows why I would keep the executable core explicit.

- For `along`, the forward and inverse maps agree pointwise for arbitrary input families. The ordinary [library route](../agda/src/Univalence/ByLibrary.agda) packages the difficult coherence argument. Credit that saving to reuse of the dependent-sum lemma.
- For the labelled client, the forward result agrees by a path. On closed data the library inverse computes the first projection, while the whole pair resists `refl`. The transported pair needs `located-closed` even on the example.
- For the record, `decide-transport` compares observations. It does not assert equality of entire records. Both closed Boolean answers reduce by `refl`. Thus neither “transport computes everywhere” nor “transport never computes” describes this example.

Scope the compilation finding to the pinned full Cubical route. CA6 §4 is appropriately cautious about builtin equality. CA5 §4 gives a stronger causal explanation than the experiment isolates. Changing the representation of equality would be a separate experiment, worth doing only if a real client needs that reduction.

### Correct the cost claim in CA6 §§1–2

I would replace the CA5 summary row with **“Uniform reuse worked. The library was shortest for the dependent sum, and explicit code was shorter for the two clients once setup was included.”**

CA5 §3 compares 9 explicit lines with 18 for transport **excluding the implementation of `along`**. That is reasonable for an existing core. Summing all rows of §1 instead gives 46 explicit, 16 library-assisted and 20 transport lines, counting each setup once. This is a different question about starting from scratch. Neither sum measures engineering time or makes the three routes interchangeable for compilation.

For the incremental comparison, assume each of k additional clients costs seven fresh explicit lines. Then compare `9 + 7k` with `18 + k` or `18 + 3k` including a computation equation. Transport first wins at two or three additional clients respectively. That explains the four or five total in the report. **The unit is a fresh implementation obligation.** `ByHand.tested` already abstracts over the correspondence and choice identifier. A hundred more identifiers need no more proofs of those two laws. Conversely, a single intricate dependent record could justify transport. Count distinct obligations and required observation equations before projecting a saving. The experiment establishes neither necessity nor sufficiency of many uses.

The 487 and 427 seconds in CA6 are individual whole-job durations. They include controls and multiple modes. Use them to budget CI. They cannot isolate a compiler speed change or a marginal cost of univalence.

## 3. Which observations survive

[Occurrences](../agda/src/Univalence/Occurrences.agda) is the most useful HoTT example to keep. The swap is a perfectly good equivalence. `still-two` proves that the **number** in `Count` stays two. The second component enumerates occurrences and can permute them. `no-law` rules out preservation of the fixed left predicate over that swap, and `no-families` rules out the corresponding dependent path. A client that cares about labels must ask for that extra law.

The contractible type of distinct values and the contractible truncation of the zero fibre express uniqueness up to paths at different levels. Neither makes the two derivations equal. Refutation survives propositional truncation because its target is empty. This gives Lean a useful design test for each observation. Specify what information may be forgotten before choosing the representation.

The [architecture principle](ARCHITECTURE.md) about finite budgets has a particularly small regression test here. At fuel zero, failure first gives an exhausted empty result and coin first gives a cut empty result. At one the latter exhausts. `certified` proves that a successful absence check suffices. A false check can mean a cut or a found answer. In this finite tree model one could separately use a height bound to force exhaustion and soundness to exclude any returned answer given a refutation. That would supply *some* sufficient fuel. The correspondence alone cannot promise the same fuel, and the height argument cannot be assumed for general Lean search.

## 4. Advice on CA6 §5 and the Lean handoff

Prioritise the [C6 brief](TASK-C6.md)'s K7/K10 tension. Fixed decisions can establish agreement about which choices are read regardless of scheduling. K7 asks for the **next** event and K3 assigns identity by list position. Two independent choices read in opposite orders can agree on every lookup and still have different first places. A bijection of unlabelled derivations cannot discharge that obligation.

1. Try K10 on a shared `let` and a pair with two fresh calls to one source site. Relate live heap cells injectively to target identities, allocate disjoint regions for fresh calls and reuse the cell on a second demand. Exclude unused assignments from the count. Test an undemanded second projection.
2. For K5's chosen left-to-right observer, prove that replay consumes precisely the recorded alternatives in order, matching each next open identity to its source place. If this needs a local step simulation, keep it alongside the fixed-decision lemma. State any weaker permutation result separately. In particular, preserve the C6 compensating mutant with eight results on both sides and different event places.
3. Compose the resulting per-value inverses with [C5](reports/REPORT-C5.md). Treat [#408](https://github.com/trbarbour/cleap/pull/408)'s owner law as groundwork. Keep a generator mutation that passes replay and fails the independent relation, and run the zero-fuel pair before changing search order.
4. Investigate [#321](https://github.com/trbarbour/cleap/pull/321) before adopting the proposed blanket refusal. Compare a lost shared binding, explicit sharing and two intentionally fresh calls through elaboration. If the first and third reach the same syntax, a downstream check cannot infer intent. Put any required annotation or diagnostic where that distinction is still visible, and measure rejection of valid fresh programs.

Keep Lean as the sole production host and its foundational policy unchanged. Retain the pinned [change routing](../scripts/change_routes.py) and controls. On a toolchain change, recheck the expected refusals individually since a newly reducing term may be an improvement. Reopen for a concrete dependent client, a changed backend that removes a relevant obstacle, or a specific Lean proof blocked on a construct a small model could settle. Until then, the next useful evidence is the ordered replay argument in Lean.
