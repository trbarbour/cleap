# Report: step CA11G (a generated match and dependent bind)

24 December 2026 · Claude for Timothy Barbour · Brief [CA11G](../TASK-AGDA-AFTER-474.md#ca11g) · Trace [CA11G](../trace/CA11G.md) · Base `c524fd6` · Sources [`agda/clients/CA11G/`](../../agda/clients/CA11G)

## 1. Answer

**Yes. Every match that the generator certifies is a runtime bind, once one names the right first computation.** That computation is `force`: it evaluates the scrutinee as far as its first constructor and no further. For any certified match `f` with scrutinee `m`, any environment `γ` and any observer `O` that asks for a result, [`Match.link`](../../agda/clients/CA11G/Match.agda) proves an equation between **trees**:

`O (f γ) ≡ force (m γ) >>=ᵀ λ h → O (arm γ h)`

- **It covers every certified match, and not just the examples.** `match-of` takes the scrutinee, the arms and the translations of all three from the existing translation of the match.
- **CA10G then applies.** [`through-match`](../../agda/clients/CA11G/Source.agda) puts the source derivations in one-to-one correspondence with a head, a way of forcing it, and a compatible way through the arm that it selects. This holds for open functions, under any earlier decisions of the caller.
- **The labels agree.** What the translation reads off the source derivation is the least union of the two reports (`match-labels`, from `dependent-least`).
- **Strict sequencing is refuted.** To run a binder first, or to read the scrutinee to its end, each loses an answer (section 4).

The proofs are in the compatible core with `--safe`. No shared file, generator or Lean file was changed.

## 2. What is observed, and what it forces

The value handed to the arm is a `Head`: nothing for zero, or the predecessor of a successor, **unevaluated**. So the intermediate value of the bind is itself a lifted number and not a finished one.

| Candidate for the first computation | Verdict |
| --- | --- |
| `force`, to the first constructor | Right for every observer that asks for a result (`match-is-bind`) |
| `observeNat`, the generated observer | Wrong. It runs `force` again and again to the end of the number (`whole-number`), so it can fail or choose where the match doesn't look |
| Whatever is bound by `bind` | Wrong. A binder is handed over unevaluated and becomes a computation only where it is asked for |

**An observer asks** if it passes on a choice and a failure at the top of the result. The generated observers do, and so does every demand for some part. A demand for nothing doesn't: it succeeds on a match whose scrutinee fails (`asks-nothing`), so the link rightly excludes it.

**The equation needs no function extensionality**, because it is proved by recursion on the lifted scrutinee. The premises are the four equations by which a generated match unfolds, and each holds by `refl`. For a closed program the whole link is a reduction (`self-link = refl`).

## 3. The labelled comparison

The named translation is the program's own certificate, `selfArmsᵗ` for the main example. The chain is `closed-correct`, then the link, then `dependent≅`. For an open match it is CA4B's `Correspondence` in place of `closed-correct`.

`same-arm` adds that both sides take the same arm: the part of the scrutinee that the source derivation demands begins with the constructor that `force` found.

**A finding: the two sides cut a match in different places.** The source counts all that is ever demanded of the scrutinee as belonging to it. The program forces one constructor, and the arm asks for the rest. In `before (suc coin)`, where `before (suc n) = n`, the source demands the coin as part of the scrutinee, and the program reads it in the arm. The unions are the same, and the two halves aren't. So a comparison half by half would be false, and I state none.

## 4. The controls

The programs are in [`Programs`](../../agda/clients/CA11G/Programs.agda) and are lifted by the unchanged generator. The expected lists in [`Cases`](../../agda/clients/CA11G/Cases.agda) are written by hand. For the first six rows, each list is compared, labels included, with three computations: the source meaning, the compatible pairs, and the search of the generated program.

| Program | Shows | Answers |
| --- | --- | --- |
| `bind x ⇐ coin inn arms x x`, where `arms a zero = 1 ⁇ a` and `arms a (suc _) = a` | Two heads lead to 1; the arm reads the same coin again | 1, 0, 1 |
| `shared coin`, an existing match on a computed number | Arms that draw different coins | 0, 1, 0, 2 |
| `onlySuc coin`, whose zero arm fails | A failing selected arm | 2 |
| `onlySuc (suc coin)` | An unselected failure, and a coin that nobody reads | 2 |
| `isZero (suc coin)` | One answer; `observeNat` as the first computation would give two | 0 |
| `before (suc coin)` | The different cut of section 3 | 0, 1 |
| `bind y ⇐ failure inn …`, with `y` unused | A failing binder that still succeeds | 1, 0, 1 |
| `bind y ⇐ failure inn keep y coin` | A failing binder that only one arm would use | 0 |

**What fails if one is strict.** `not-strict` and `not-strict-unused` refute running the binder first, even as far as its first constructor. `not-whole` refutes reading the whole scrutinee: `isZero (suc failure)`, one of the library's examples, would lose its answer.

## 5. Which argument was needed

**CA10G's restart was needed, and CA9C's fixed sides aren't enough.**

- **The arm is not a fixed tree.** `no-fixed-side` shows that no single tree has the answers of both arms of `onlySuc`.
- **The arm meets a choice that the scrutinee has decided.** In the main example the first arm has two answers when it continues from the scrutinee's decisions, and three when it begins from nothing. Compatibility removes the third (`arm-continued`, `arm-alone`, `isn't-compatible`).

If one is content to hand the decisions on, CA10G's cut `then≅` is enough. The restart is needed for two parts that both begin from the caller's decisions, and that is the form in which `dependent-least` speaks. I didn't carry out the tagged route again. CA10G has shown that it needs the cut anyway.

## 6. Where it stops

**A match on a pair has no source side.** The generator lifts it, and the same link holds for the example in [`Boundary`](../../agda/clients/CA11G/Boundary.agda), so no generated equation is missing. What is missing is in the source language: a term that takes a pair apart, a demand rule for it that says which fields are demanded, and a matching translation rule. `certify` refuses such a match today, as the existing file `MatchOnPair` checks.

**Other limits.**

- Nested patterns and matches on two arguments are refused by the generator. One function for each match gets round that.
- The link speaks of a match at the top of what is observed. Behind a constructor, as in `pair x (upTo x)`, it applies to the field where the observer reaches it. I haven't proved a general statement for that.
- Results are numbers and pairs of numbers, since only these have a lifted type.
- Only successful occurrences are compared. Nothing is said about order in general, fuel or a cut search. The lists of the controls happen to agree in order.
- Nothing was compiled or timed.

## 7. Evidence

| Check | Result |
| --- | --- |
| `agda/scripts/check.sh`, on a clean checkout of `3097e17` | Exit 0 in 14.6 minutes on four cores, with the audit below running alongside for part of it: 64 sources and 94 clients accepted, 118 files refused as expected, and the parts `clients`, `generator`, `collision` and `routes` passed |
| `agda/caf2/run.sh roots`, on the same checkout, for all five modules | All five in the compatible core, under `--safe -W error`, reaching 35 (`Match`), 45 (`Source`), 49 (`Programs`), 63 (`Cases`) and 37 (`Boundary`) modules. None excluded |
| Refusals, each with an accepted twin | Five: a failing binder run first, the whole observer, an arm that sees another side of the coin, the arm of another head, an observer that asks for nothing |

**Trust.** The proofs rest on Agda 2.8.0.2 in its compatible mode and on basic builtin types. The generator's reflection is reached too, but its output is checked again by Agda and by the translations. There are no postulates, no erasure and no Cubical dependency. The open Agda issues 9031, 9032 and 6990 concern features that these modules can't reach, according to the audit of dependencies.

**Replay**, from the repository's root:

```
nix-shell --pure agda/toolchain.nix --run 'cd agda && agda clients/CA11G/Cases.agda && agda clients/CA11G/Boundary.agda'
agda/caf2/run.sh roots clients/CA11G/Match.agda clients/CA11G/Source.agda clients/CA11G/Programs.agda clients/CA11G/Cases.agda clients/CA11G/Boundary.agda
agda/scripts/check.sh
```

**Checked, compiled, conjectured.** All statements in sections 1 to 5 that name a definition are checked by Agda. Nothing is compiled. That a pair match needs only the three source rules of section 6 is my judgement, not a proof.

## 8. Recommendation

1. **Use `force` and `Match.link` as the bridge** from generated matches to theorems on `>>=ᵀ`. Later work needn't look at generated code again.
2. **For the joint review:** CA11H's guard on demand should be compared with `Asks` and `force`. Both say when a scrutinee may be run early: when the result is asked for, and only to its first constructor.
3. **Don't extract a framework yet.** The link has one consumer. `least-≈` is now stated in two steps, which is worth joining when `Partial` moves.
4. **Extend the source language to pairs only if a client needs it.** The equations are ready, and the source rules are the work.
5. **For Lean,** I made no change and checked nothing there. REP9's question, a constructor demanded without its fields, is the same distinction as `force` against `observeNat`.

No decision from Tim is needed.
