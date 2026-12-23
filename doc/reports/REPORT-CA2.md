# Report: step CA2 (an independent meaning for the Agda study)

23 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-CA2.md` · Trace `doc/trace/CA2.md` · Sources `agda/src/Meaning/`, `agda/src/Kics/`

## 1. Answer

**Source programs now have a meaning of their own, and it agrees with the generated programs on all nine contract examples.** The meaning is a judgement about demand. It knows nothing of trees, supplies, reflection or search. On the runtime side, the three properties the review asked for are proved.

| Question | Verdict |
| --- | --- |
| Does the source meaning give the contract's answers, with the right number of each? | **Yes**, for the six rows and the review's three |
| Can independent computations allocate the same identity? | **No**, proved for sibling supplies. What comes in with the arguments must be apart from the callee's supply, and that premise is left to CA4 |
| Does a full search always end? | **Yes.** The height of the tree is enough fuel (`runAll`) |
| Does an exhausted search lose or double an answer? | **No.** Its positions are, one to one, the derivations of the tree (`exact`) |
| Does every generated program mean what its source means? | **Not proved.** Nine examples agree. The theorem is CA4 |

## 2. The meaning

A binding is evaluated once, to a part of a value: as much of it as somebody looks at. `ρ ⊢ e ⇓ (Δ , p)` says that `e` yields the part `p` when its bindings have the values `ρ`, and that it demands exactly `Δ` of them. The rule that carries the design is the one for `bind`:

- the bound expression is either skipped, or evaluated once to some `q`;
- every use in the body reads that same `q`;
- the uses together must demand exactly `q`.

So an unused choice isn't counted, an unused failure doesn't fail, and a choice read twice is counted once. The same holds below the surface of a value: with one successor demanded, a choice or a failure under it plays no part (`inside-ok`, `inside-failure-ok`).

`results` computes the bag of all answers by recursion on the program. It needs no budget, since every program of this language ends. `results≅` proves that the positions in this bag are, one to one, the derivations of the judgement. A failure in every derivation can therefore be proved in the source, as for `coin + failure` (`failed-sum-absent`).

| Program | Bag, on both sides | A fault it would show |
| --- | --- | --- |
| `coin` | 0, 1 | |
| `bind x ⇐ coin inn (x + x)` | 0, 2 | Fresh evaluation at each use |
| `coin + fresh coin` | 0, 1, 1, 2 | Accidental sharing |
| `one coin`, `one failure` | 1 | Strict arguments |
| `bind x ⇐ coin inn pair x x` | (0,0), (1,1) | Fresh evaluation at each use |
| `bind x ⇐ failure inn 1` | 1 | Strict binding |
| `pair coin (fresh coin)` | all four pairs | Accidental sharing, which neither field shows |
| `bind x ⇐ (0 ⁇ 0) inn pair x x` | (0,0) twice | Merging gives one, fresh evaluation gives four |

`Agreement` states each row as an equation between the source bag and the search over the generated program. Even the order agrees, which is more than is promised.

## 3. Identities

`siblings` proves that what is allocated below `left s` and below `right s` never coincides, and `own-left` and `own-right` that neither coincides with a choice made at `s` itself.

**Global uniqueness is not claimed, and would be false.** Pushing a choice out of an argument gives both of its branches the same supply. That is harmless, since a path takes one of them.

**The premise matters.** `upTo (1 ⁇ 2)` has five answers. If the argument's choice happens to have the identity that `upTo` allocates, the search returns three and reports itself exhausted (`collision`). `Apart` states the premise, and `apart` derives it when the argument was built at the other side of the supply. That the generator always arranges this is seen in its output, and not yet proved.

## 4. Search

CA1 had two maps between positions and derivations. The review showed that this is too weak, and `Kics.Counting` confirms it: a search that returns a single 0 for `0 ⁇ 0` has both maps. `Verdict` now asks for a one-to-one correspondence, which that search can't have (`merged-refused`).

- `exact`: the correspondence, for an exhausted search.
- `find-sound`: in a search that was cut, two reported positions never stand for one derivation.
- `exhausts`: fuel equal to the height is enough. The height also counts a choice that was met before, which the search follows for free, so less may do.

An empty exhausted search still refutes derivations in the **tree** only. To refute a source answer from it needs CA4's direction from source to tree.

## 5. What is trusted, and limits

- The source terms in `Meaning.Contract` are written by hand next to the declarations in `Kics.Examples`. Whether they are the same programs is the reader's judgement. CA3 should take them from the declarations.
- The language is first order, with numbers and pairs only. Functions are closed expressions, recursion is structural, and there are no unknowns.
- That the judgement is the right meaning can't be proved, only argued and tested. In particular, it isn't proved that a set of choices determines how much is demanded. The examples would show a miscount.
- `check.sh` refuses any import of the runtime or the generator into `Meaning`.
- Everything is in the compatible core, checks also as full Cubical Agda, and uses no univalence.

## 6. For the review

**Proposed next step: CA3**, as the review describes it. Take the source term, the observer and the name mappings from the declarations, and refuse a mapping of `twice` to `oneᴸ`, which has the right type and the wrong meaning. The alternative is to prove CA4 first for the handwritten source terms. We prefer CA3, since CA4's theorem should be about terms that are known to be the declared programs.

**For Lean:** "two maps are not a correspondence" applies to any claim there that counts answers. Whether one of Lean's claims has this weakness has not been checked.
