# Report: step CA10G (compatible occurrences for dependent sequencing)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CA10G](../TASK-CA10G.md) · Trace [CA10G](../trace/CA10G.md) · Base `e9da3fd` · Sources [`agda/clients/CA10G/`](../../agda/clients/CA10G)

## 1. Answer

**Yes. CA9C's pairing argument survives when the first value selects the next computation, and it needs fewer premises than before.** For any finite trees `t` and `k a`, any earlier decisions `δ` and any final value `z`, [`dependent≅`](../../agda/clients/CA10G/Sequence.agda) proves

`Derivation δ (t >>=ᵀ k) z ≅ Σ a . Pairs δ t a (k a) z`

with both inverse laws. On the left, the second part starts with what the first has decided. On the right, both parts start from `δ`, and must not contradict each other.

- **No premise on equality of values.** CA9C asked that equations between values have at most one proof. For an actual sequence that isn't needed. It is needed for CA9C's more general theorem (section 3).
- **One premise on decisions, and it always holds.** The second part may begin again from `δ` because the first part has kept `δ` (`final-keeps`).
- **The states at the end agree.** What the sequence has decided is the least common extension of the two reports, up to lookup (`dependent-end`, `dependent-least`).
- **Every occurrence of the first part counts**, also when several lead to one `a`, several `a` lead to one `z`, or `k` ignores the value (`occurrences-then`, `ignoring`).

Everything is in the compatible core with `--safe`. No shared file was changed.

## 2. The proof

It has two independent steps, each by recursion on a tree.

| Step | Statement | Proof |
| --- | --- | --- |
| Cut where `t` ends | A derivation of `t >>=ᵀ k` is a value `a`, a derivation of `t`, and one of `k a` **from the state that `t` left**. The final list is the very same | `then≅`, `then-final` |
| Begin again | If `θ` keeps `δ`, then a derivation of `u` from `θ` is a derivation of `u` from `δ` that doesn't contradict `θ` | `restart≅`, `restart-end` |

**Why decisions of the first part can be removed.** `restart≅` follows `u` choice by choice and compares the two states at each one:

- **Both states have decided the choice.** Then they agree, because `θ` keeps `δ`.
- **Only `θ` has decided it.** From `θ` the choice is followed. From `δ` it is open, so the new derivation takes that alternative itself and records it. The other alternative would contradict `θ`, so there is exactly one way back.
- **Neither has.** Both make the choice in the same way.
- **`u` never meets it.** Then nothing records it. This is how the remaining decisions of the first part disappear.

So whatever the second report holds was in `δ`, or is a choice of the second computation (`second-own`). In the example of `Cases` section 8 the first part hands on two decisions, the second reads one of them, and only that one is in its own report.

The premise that `θ` keeps `δ` can't be dropped (`start-matters`).

## 3. The second route, by tagging

The brief suggested keeping the intermediate value in the answer, so that CA9C's theorem on two fixed sides applies, and then forgetting the tag. [`Tagged`](../../agda/clients/CA10G/Tagged.agda) carries this out in full.

- **The tagged sequence is a joint computation** in CA9C's sense (`joint-keeping`), so `pairs≅` applies for each `a` (`by-tags`).
- **Forgetting the tag loses no occurrence and changes no decision** (`forget≅`, `forget-final`).
- **The two routes give the same pair, for each derivation** (`routes-agree`).

This route doesn't save the first one's work. Forgetting the tag already needs the cut `then≅`, and `pairs≅` needs unique equations for both types of values. The direct route is shorter and more general.

**Where the premise is really needed.** CA9C's `Joint` only says that a tree succeeds exactly when both sides do. It allows a joint tree that has nothing to do with equations in the sides' types. `premise-needed` shows that its theorem without the premise, for three trees with one answer each, would make all proofs of `a ≡ a` equal. The core doesn't prove that for all types. For the actual pair of two computations the premise can go (`both-of≅`), which strengthens CA9C's main case.

## 4. The controls

The expected lists in [`Cases`](../../agda/clients/CA10G/Cases.agda) are written by hand. Each is compared with three computations, including the branch labels: the compatible pairs, the search of the tagged sequence, and the search of the sequence itself.

| Example | Occurrences |
| --- | --- |
| The value selects a second coin, or a constant | 3 |
| One selected computation fails, and the first computation fails | 1, and 0 |
| Choices left open by either part | 3, and 1 where nothing is read |
| The second part reads the first one's coin again | 2, not 4 |
| After 0 the coin should show 1, and after 1 it should show 0 | 0, though each part has answers |
| The value is ignored: two values, one value twice, and both parts twice | 2, 2 and 4 |

**CA9C's examples are instances without restriction.** Its pair of two trees is, by definition, the tagged sequence with a constant `k` (`special`). The counts 2, 2, 1 and 0 and the three compatible pairs come out again, with their labels (section 7 of `Cases`).

## 5. Simplifications that fail

| Shortcut | What refutes it |
| --- | --- |
| Drop compatibility, since both parts succeed on their own | `not-uncoupled`. The occurrence is: intermediate value 0, the coin left in the first part and right in the second |
| Drop the first part when `k` ignores its value | `not-ignored`. Two ways to reach 0 give two answers 5, and the constant alone gives one |
| Replace compatibility by equality of a key | `no-key` |

**Compatibility is still not equality of a key.** One could hope that the dependent form helps, since the second part's key may now depend on `a`. `no-key` excludes this for any type of keys: it uses two occurrences of the first part with the **same** intermediate value 0. The first leaves `i` open and the second decides it, which gives the three-of-four pattern that no equality has.

## 6. What Lean can use

| Agda | In Lean | Verdict |
| --- | --- | --- |
| `then≅`: cut and hand on | `Walk.bind` in [`TraceWalk`](../../Cleap/Bridge/TraceWalk.lean) already hands on the decisions, and `Walk.bind_eq_ok` in [`TraceValues`](../../Cleap/Bridge/TraceValues.lean) cuts a successful run | Exists, for C6's language |
| `restart≅`: begin again | I found no statement in the C6 and REP bridge files that removes a first part's decisions from a second | The argument carries over: a case split on the two lookups at each choice. This is the lemma worth adding |
| Compatibility and least union | Lookup in `DecisionMap` | Only for maps without aliases. With an alias or a bound value, agreement must be stated after resolution, as [the review](../REVIEW-AGDA-THROUGH-451.md) says in section 4 |
| Uniqueness of equations | Automatic in Lean | The difference in section 3 disappears |

I read the Lean files for this table and wrote no Lean.

**What still needs a source bridge.** These theorems speak of search trees. For a source program one must show that its `let` or `case` on a computed value becomes a `>>=ᵀ` whose first part is that value's observation. The generated observer of a pair has this form by definition, but only with a constant `k`. A generated function that matches on its argument works on a lifted value and has no such tree in its code. CA4B's [`Link.Runs`](../../agda/src/Link/Runs.agda) already has the cut for one first part, the observation of a lifted number (`Observed`), and hands the decisions on as `then≅` does. I haven't connected the restart to it.

## 7. Limits

- Trees are finite, and only successful occurrences are compared.
- The correspondence says nothing about order of answers, fuel, or whether a search was cut. The lists in the controls happen to have the same order. No theorem says that they always do.
- The final states agree by lookup. As lists they can differ, since the union may hold a decision twice.
- The theorem is instantiated by examples, not by a generated program.

## 8. Evidence

`agda/scripts/check.sh`, on the pinned toolchain and a clean checkout of commit `61c0aad`, accepted 101 files and confirmed 82 refusals in 10.9 minutes on four cores. That is three files and four refusals more than the 98 and 78 that the review counted. Its other parts passed unchanged: compiled clients, the faulty generator, the recursive collision and the three routes. An earlier run stopped at one of the new refusals. Agda had refused the file as intended, but broke a line inside the text that the file quoted, so the quote is now shorter.

**Refusals.** Four files under [`agda/test/refused/CA10G/`](../../agda/test/refused/CA10G), each with an accepted twin in the same file: a conflicting pair, a second part that belongs to another intermediate value, a lost occurrence, and a restart from unrelated decisions.

**What the proofs rest on.** [`agda/ca10g/closure.sh`](../../agda/ca10g/closure.sh) works on a copy without the Cubical work and without the Cubical library. It takes a fresh dependency graph of each of the three modules, checks that every project module reached asks for `--safe --cubical-compatible` and nothing else, and allows only listed builtins. `Sequence` reaches 13 project modules and 8 of Agda's, which are basic data types. `Cases` reaches more, because its coins come from the generated examples, and so includes reflection. The script also confirms that a forbidden import far below is noticed. There are no postulates, no erasure, and nothing is compiled. The open Agda issues 9031, 9032 and 6990 concern features that these modules can't reach, on these graphs. That is a statement about dependencies, not a proof that Agda is consistent.

**Replay**

```
nix-shell --pure agda/toolchain.nix --run 'cd agda && agda clients/CA10G/Cases.agda'   # the three modules
nix-shell --pure agda/toolchain.nix --run agda/ca10g/closure.sh                        # what they rest on
agda/scripts/check.sh                                                                  # everything
```

**Maintenance cost.** About 590 lines: 208 for the comparison, 176 for the second route, 206 for controls. They depend on `Link.Follow`, `Link.States` and CA9C's `Partial`, `Pairs` and `Universal`. A change to `Derivation` or `final` would touch `then≅` and `restart≅`, which have one clause for each kind of tree and each pair of lookups.

## 9. Recommendation

1. **Take `dependent≅` as the general statement**, with CA9C's pair as the constant case. The two lemmas `then≅` and `restart≅` are what a later proof would use.
2. **For the joint review:** if `Partial` moves into shared code, move `restart≅` with it. This step is a second use of `merge-least`, which the previous review asked for. I moved nothing.
3. **Keep the tagged route as a cross-check only.** It proves nothing more.
4. **For Lean:** state the restart lemma for maps without aliases first, for C6's `Walk`, and offer it to REP5.

No decision from Tim is needed.
