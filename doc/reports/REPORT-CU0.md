# Report: step CU0 (what compiling univalent transport would take)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-CU0](../TASK-CU0.md) · Trace [`doc/trace/CU0.md`](../trace/CU0.md) · Base `8f37209`

Labels used below: **run** (we ran it), **read** (we read the source at the linked revision), **published** (a paper or its author says so), **conjecture**.

## 1. Answer

**Write the maps explicitly and prove that they agree with transport. Don't build a compiler.** Today's Agda already compiles such maps, including a choice between two of them at run time, and it proves the agreement on variable inputs (run). CLeaP has no client that needs more.

| Approach | For CLeaP | For upstream |
| --- | --- | --- |
| Explicit verified maps | **Build**, as CU1 | Nothing needed |
| Generated maps for a fixed set of type shapes | **Defer** until one relationship has to be carried through three or more different shapes | A library, no compiler change |
| A cubical evaluator at run time | **Don't build** | Follow Kovács's work |
| A general backend for full Cubical | **Defer.** Not needed, and a research project | Collaborate only if Tim wants that research for its own sake |

Three findings matter beyond that table:

1. **The obstacle isn't the check that refuses `--cubical`.** The backend erases types, and a univalent path keeps its map inside a type. With the check out of the way, transport would return its input unchanged. We made a compiled program print `true` where Agda proves `false` (section 2.3).
2. **`--safe --cubical` is inconsistent on our pin and on Agda 2.9.0.** A 17-line file proves an empty type (section 2.6). The compatible core isn't affected by this example, because it can't reach the primitive involved.
3. **Generating code for a dependent pair is harder than generating its parts.** A law that comes with a transported operation is about the transported operation, not about the explicit one (section 4.2).

## 2. Where it fails, and what is missing

Agda 2.8.0.2 is the pin, commit `cccf42fa`. Upstream is `153f16c7` of 16 December 2026, after the release of 2.9.0.

### 2.1 The refusal

- **The entry point.** `ghcPreCompile` raises `CubicalCompilationNotSupported` if the main module uses full Cubical ([2.8.0.2](https://github.com/agda/agda/blob/cccf42fa88eae25ccbe2623f489021d2075f6f73/src/full/Agda/Compiler/MAlonzo/Compiler.hs#L220-L224), [upstream](https://github.com/agda/agda/blob/153f16c7496d2ea88f27288d1cb63a9c88b31ac3/src/full/Agda/Compiler/MAlonzo/Compiler.hs#L230-L233)). A program that only prints a string is refused too (run, `Full.agda`), so the refusal has nothing to do with whether univalence is used.
- **Imported full modules.** They are skipped, not compiled ([2.8.0.2](https://github.com/agda/agda/blob/cccf42fa88eae25ccbe2623f489021d2075f6f73/src/full/Agda/Compiler/MAlonzo/Compiler.hs#L381-L386), [upstream](https://github.com/agda/agda/blob/153f16c7496d2ea88f27288d1cb63a9c88b31ac3/src/full/Agda/Compiler/MAlonzo/Compiler.hs#L391-L397)). That is meant to be harmless, because their names count as erased in a module that uses `--erased-cubical --erasure` ([read](https://github.com/agda/agda/blob/cccf42fa88eae25ccbe2623f489021d2075f6f73/src/full/Agda/TypeChecking/Monad/Signature.hs#L1008-L1020)).
- **A gap in the check.** It looks at the options written in the file ([read](https://github.com/agda/agda/blob/cccf42fa88eae25ccbe2623f489021d2075f6f73/src/full/Agda/Compiler/Common.hs#L160-L167)). With `--cubical` in the library file only, Agda gets past the check, skips the main module, and GHC then stops because `Full.hs` doesn't exist (run). The program is still refused, but late and with a misleading message.

Upstream differs in one way that matters: 2.9.0 adds `--cubical=no-glue`, and both backends compile it. It has paths and transport but no Glue, so no univalence.

### 2.2 One transport, step by step

Take `transport (ua e) a` for an equivalence `e` between `A` and `B`.

| Stage | Transport along `ua e` | The explicit call `to e a` |
| --- | --- | --- |
| Type checking | `primTransp (λ i → Glue B …) i0 a`. **`e` sits inside the type** | An ordinary call. `e` is an argument |
| Reduction in the checker | `primTransHComp` reduces the family [under its interval binder](https://github.com/agda/agda/blob/cccf42fa88eae25ccbe2623f489021d2075f6f73/src/full/Agda/TypeChecking/Primitive/Cubical.hs#L466), sees Glue, and calls [`doGlueKanOp`](https://github.com/agda/agda/blob/cccf42fa88eae25ccbe2623f489021d2075f6f73/src/full/Agda/TypeChecking/Primitive/Cubical/Glue.hs#L143-L271), which applies the function of `e` | Ordinary unfolding |
| Erasure of marked arguments | Nothing is lost yet, if nothing is marked | The proofs in `e` may be marked erased. The two maps may not |
| Lowering to Treeless | **The information is lost here.** Types become a unit value ([`Pi`, `Sort`](https://github.com/agda/agda/blob/cccf42fa88eae25ccbe2623f489021d2075f6f73/src/full/Agda/Compiler/ToTreeless.hs#L540-L541)), and unused arguments are dropped | The maps survive |
| Generated Haskell | `primTransp` is [`\_ _ _ x -> x`](https://github.com/agda/agda/blob/cccf42fa88eae25ccbe2623f489021d2075f6f73/src/full/Agda/Compiler/MAlonzo/Primitives.hs#L290-L292), the same [upstream](https://github.com/agda/agda/blob/153f16c7496d2ea88f27288d1cb63a9c88b31ac3/src/full/Agda/Compiler/MAlonzo/Primitives.hs#L304-L306) | A function call |

The right-hand column is what ran. The left-hand column is hypothetical past type checking, since the backend refuses the program. The last stage at which the map is available is Agda's internal syntax, before Treeless. A backend for transport would have to keep a run-time representation of types that contain maps.

### 2.3 What may be erased

| Mode | What may be erased, and why |
| --- | --- |
| `--cubical-compatible` | Types and arguments marked `@0`. There are no paths between types beyond ordinary equality |
| `--erased-cubical` | The same, and Glue is allowed only where erased. Every type path that reaches run time then relates types with one representation, so transport can be the identity. This is the claim of Abel, Danielsson and Vezzosi (section 3) |
| `--cubical=no-glue` (2.9.0) | As above, since Glue is absent. A **postulated** univalence breaks it |
| `--cubical` | Paths between types may not be erased. The backend refuses the mode |

**Why all paths can't be erased.** `ua id` and `ua not` are both paths from Bool to Bool. Transport along the first keeps `true`, and along the second gives `false`. After erasure the two programs are the same term, so no backend can get both right. The end points don't help, because they are equal.

We turned this into a program. `Wrong.agda` postulates univalence with its computation law, so it isn't `--safe`. Under `--erased-cubical` on the pin, and under `--cubical=no-glue` on 2.9.0, it proves `flipped ≡ false`, compiles, and prints **`true`** (run on both). With the real `ua` the checker refuses the run-time use, since `primGlue` is erased (run). That check is what keeps compiled programs right today.

**A choice at run time is a different and easier thing.** In `Core.agda`, `choose : Bool → Bool ≅ Bool` returns the identity or the swap, and one compiled program does either, depending on its input (run):

| Input: map, bit | Forward | Forward, then back |
| --- | --- | --- |
| identity, false | false | false |
| identity, true | true | true |
| swap, false | true | false |
| swap, true | false | true |

This works because the maps are data. An arbitrary path `p : A ≡ B` brings no maps: they must be computed from the structure of `p`, and that is what the checker's evaluator does.

### 2.4 The rules that look under an interval binder

To transport in a family, the evaluator must know the family's outermost form at an *unknown* interval point. That is why a function from the interval to types can't be kept as an opaque closure.

| Ingredient | Where it is needed |
| --- | --- |
| Interval substitution | To instantiate the family at 0, at 1, and at new variables. For a dependent function or pair, the second part lives over a moving first part, so the evaluator needs the whole line of first parts and not only its end |
| Faces | Glue says "this type on that face, with this equivalence". The rule asks where the face holds, also for all `i` (`primFaceForall`) |
| Homogeneous composition | The Glue rule corrects the base so that it agrees on the faces, using the proof that the fibres are contractible ([read](https://github.com/agda/agda/blob/cccf42fa88eae25ccbe2623f489021d2075f6f73/src/full/Agda/TypeChecking/Primitive/Cubical/Glue.hs#L244-L266)). So the inverse laws of the equivalence are used in the computation, not only its map |
| Transport | [Function types](https://github.com/agda/agda/blob/cccf42fa88eae25ccbe2623f489021d2075f6f73/src/full/Agda/TypeChecking/Primitive/Cubical.hs#L208-L330) move the argument backwards and the result forwards |

**A dependent example** (run, `Pair.agda`). Move `(true , refl)` in `Σ b, true ≡ b` along the swap, to `Σ b, false ≡ b`. The second type's family is itself a path over the moving Boolean. The first projection reduces to `false`. The second has type `false ≡ false`, over that first projection, and on this closed input it reduces to `refl`.

**Higher constructors.** In a type with path constructors, `hcomp` is itself a value. Every function out of the type needs a case for it, and the results on path constructors must agree with their end points. A backend would need values for `hcomp`, and rules for applying a function to them.

**Indexed types.** Transport along a change of index makes a new value, `transpX`, that isn't one of the declared constructors. In our probe the head of a vector `7 ∷ 8 ∷ 9 ∷ []`, transported along `1 + 2 ≡ 2 + 1`, stays stuck on it (run, `Vecs.agda`). CA5 met the same with builtin equality. A backend would need such values and clauses for them. For a type with one constructor per index it could sometimes strip the wrapper, which is a conjecture.

### 2.5 Three things that look alike

| Case | Example | What would help |
| --- | --- | --- |
| **A normal form that is stuck** | `transport (ua e) a` on variables is `transp (λ i → B) i0 (e a)`, not `e a` (run). With Bool in place of `B` it reduces | A lemma: `uaβ`. No backend changes this |
| **A refusal by the backend** | Any main module with `--cubical` | A semantics for the values above |
| **A missing optimisation** | A successor moved to binary numbers by conversion there and back | A native operation with a proof (section 4.1) |

### 2.6 Trust in full Cubical mode

`primFaceForall` isn't stable under substitution, so Agda accepts a closed term of an empty type. [Issue 9032](https://github.com/agda/agda/issues/9032) reported it on 20 December. We ran its file: 2.8.0.2 accepts it with `--safe --cubical` and with `--safe --erased-cubical`, and 2.9.0 accepts it in all three of its modes. A [fix](https://github.com/agda/agda/pull/9034) is proposed upstream and was still open on 23 December. [Issue 9031](https://github.com/agda/agda/issues/9031) reports a second one, through `primGlue`, which we haven't run. A third, [8974](https://github.com/agda/agda/issues/8974), was fixed after 2.9.0.

This doesn't make CA5's proofs wrong. They don't use `primFaceForall` directly, though the rule for Glue does. It does mean that a proof in full Cubical is weaker evidence than one in the compatible core. **Keep what must be trusted in the core.**

### 2.7 Costs, and what would prove us wrong

| Claim | Status | It would be refuted by |
| --- | --- | --- |
| Erasing all type paths is wrong | Shown, by the two paths on Bool | Nothing, while both paths exist |
| A backend needs maps from types at run time | Follows, if arbitrary paths may arrive at run time | A program analysis that resolves every path at compile time. That covers a fragment only |
| Conversion on every step is slow | Measured, section 4.2 | |
| Interval substitution makes compiled code slow | Suspected. Kovács says closed evaluation has no such overhead except at Glue ([published](https://github.com/AndrasKovacs/cctt/blob/fa00f7d6f743b4ec8d6bee57e83b2e95469c6694/README.md)) | Timings of a native evaluator |
| Full Cubical can't be compiled natively | **Not claimed.** We found no proof of that and no compiler | A backend that runs an open function on input read at run time |

An evaluator that finishes on closed terms isn't yet such a compiler. A compiled function meets inputs that weren't there at compile time, and its code must have been made without them.

## 3. State of the art on 24 December 2026

We searched the web, arXiv listings and GitHub's search of issues, pull requests and repositories. **We found no public evidence of a native-code backend that runs transport along univalence**, in Agda or elsewhere.

| Work | Theory | How it runs | Guarantee and limits | Activity | Use to CLeaP |
| --- | --- | --- | --- | --- | --- |
| [Erased univalence](https://www.cse.chalmers.se/~nad/publications/abel-danielsson-vezzosi-erased-univalence-long.pdf), Abel, Danielsson, Vezzosi | Cubical Agda with Glue erased | Agda's backends | Corollary 4.3: a closed natural number that is available at run time reduces to the same numeral before and after erasure. Proved for a small language, assuming Conjecture 4.1. **No claim about Agda itself** (see below) | Draft of 2021. Shipped as `--erased-cubical` | The mode in which explicit maps and erased proofs meet |
| [#4701](https://github.com/agda/agda/issues/4701), [#5393](https://github.com/agda/agda/pull/5393) | The same | The issue asked for the compiler. The pull request added the flag, without compilation at first | | Closed and merged in June 2021 | History of the mode |
| [#6518](https://github.com/agda/agda/pull/6518) | The same | Lets equivalences be used at run time | It separates a **run-time equivalence**, a record of maps that compiles, from **run-time Glue**, a type containing one, which doesn't | Merged March 2023, in 2.6.4 | Exactly what CU1 needs |
| [#3753](https://github.com/agda/agda/issues/3753) "Cubical code cannot be compiled" | Full Cubical | None | | Open since 2019, milestone "icebox", last updated June 2021 | No active work found |
| [#7835](https://github.com/agda/agda/issues/7835) | Erased | | A user had to copy library code to extract a verified parser. The maintainers want the choice of mode to stay explicit | Open, last updated February 2026 | A warning about library use from an executable |
| [#6990](https://github.com/agda/agda/issues/6990) | Erased | GHC | A Boolean proved `false` and compiled to `true`, through a match on erased equality | **Open**, last updated March 2026 | The erased mode has a known hole |
| [Without Glue](https://arxiv.org/abs/2511.21209), Tan, Nuyts, Devriese | Cubical for sets | Agda's backends | No univalence. Aims at computing uniqueness of identity proofs | Paper of November 2025, in 2.9.0 | An option for a core with paths, not for transport along maps |
| [Erased postulates](https://arxiv.org/abs/2609.08578), Danielsson | Type theory with erasure | Formalised model | Erased univalence is unsafe with unrestricted erased matches. Its use with the restricted rule `[]-cong` is future work | September 2026 | The metatheory is still moving |
| [Type theory with erasure](https://arxiv.org/abs/2605.00655), Theocharis, Brady | No cubical | Extraction to the untyped lambda calculus | Correct for the theory covered. A cubical version is only expected | FSCD 2026 | Background |
| [cubical](https://github.com/simhu/cubical), Huber and others | An early cubical set model | Interpreter in Haskell, closed terms | "Experimental". `U : U`, no termination check | Last commit March 2015 | History |
| [Canonicity](https://arxiv.org/abs/1607.04156), Huber | CCHM | Typed reduction | A natural number in a context of interval variables equals a numeral, which can be computed | 2016 | Shows that closed evaluation makes sense |
| [cctt](https://github.com/AndrasKovacs/cctt), Kovács | *Cartesian* cubical | Interpreter in Haskell | No published correctness proof found. Not Agda's theory | Last commit 22 September 2026 | The best evidence on speed |
| [Trocq](https://doi.org/10.1145/3737283), Cohen, Crance, Mahboubi | Rocq | A plugin makes proof terms | Works for relations weaker than equivalences, and avoids univalence where it can | TOPLAS 2025 | The model for generation |

**What the erasure result says.** The language of the paper has universes, functions, pairs, naturals, paths, transport, composition and a propositional truncation. Glue and the higher constructor may be used only in erased code. The proof relates each term to its erasure, and shows that transport and composition at run time may return their input. It rests on Conjecture 4.1, which the authors expect to follow from Huber's work: every well-typed term in a context of interval variables satisfies the predicates that define computability, and canonical forms are injective and disjoint. The paper also shows how to break such a system. If the type argument of transport may be erased, one can write two programs that differ only in erased parts, one provably `true` and one provably `false`. So the rules about erasure carry the result, and not only the absence of Glue.

Two of its remarks bear on our options. The authors avoid a full backend because the rules evaluate under binders. They mention compiled evaluation of open Coq terms as a possible way, and suspect that it would slow down code that isn't cubical. And in their case study (section 6.5) they normalise a conversion *before* compilation, so that only a getter and a setter remain, and then replace the setter by a better one with an erased proof of equality. That is a practical form of generation, with no change to the compiler.

**What the evaluators teach.** Huber's machine acts on the shape of a type and has a value for each way to fill a box ([read](https://github.com/simhu/cubical/blob/53bab8a89246ec658d4a6436534242d0ce15eb35/Eval.hs)). Kovács delays interval substitution, does it only when a value's head is needed, and forces at most one component of a composition when evaluating closed terms. These ideas transfer. The code doesn't: his theory lacks the `∧` and `∨` on the interval that Agda has, and its coercion goes between any two points. He also says that closures have to be data that substitution can enter, and that no abstract machine free of substitution is known. That rules out the simple plan of compiling every binder to a Haskell function.

His own figures for repeated negation along a univalent path are 12.57 s in Agda and 0.0047 s in cctt at 1,000 repetitions ([published](https://github.com/AndrasKovacs/cctt/blob/fa00f7d6f743b4ec8d6bee57e83b2e95469c6694/types23/bench.txt)). They compare two *checkers*, from 2023, so they say nothing about compiled code.

**Who chooses the map, who proves the laws, and what runs**

| Method | Chooses the map | Proves the laws | What runs |
| --- | --- | --- | --- |
| [`uaβ`, `~uaβ`](https://github.com/agda/cubical/blob/b150186d2544e7efeddd31e5d14a8b9ecbb100f7/Cubical/Foundations/Univalence.agda#L208-L212) in our pinned library | The user, as `e` | The user, in `e` | Nothing native. The lemmas say that transport equals `e` and its inverse, by path and not by reduction |
| [Structure identity](https://github.com/agda/cubical/blob/b150186d2544e7efeddd31e5d14a8b9ecbb100f7/Cubical/Foundations/SIP.agda) | The user, with a proof that `e` preserves the structure | The user. Macros derive what that means for common shapes | As above |
| [Representation independence](https://arxiv.org/abs/2009.05547) | The user gives a relation. Two quotients make it an equivalence | The user | The original operations |
| [Univalent parametricity](https://arxiv.org/abs/1909.05027) | Type classes, from registered instances | The user, for each native operation | Either conversion there and back ("black box"), or a term with native operations put in ("white box") |

All four take the intended map as given. None finds it.

## 4. The options on common examples

### 4.1 The options

"One engineer" below means a person who knows the area. The ranges are our judgement, not measurements.

| | Explicit maps | Generation for a fragment | Evaluator at run time | General backend |
| --- | --- | --- | --- | --- |
| Supported | Anything the user writes | Named relationships through functions, pairs and simple data | Any closed term, with inputs turned into terms | All of Cubical, by intention |
| Refuses | Nothing: a missing map is a type error | Opaque paths, higher constructors, indexed types, unregistered or ambiguous relationships | Values with no term, such as foreign ones | Only what it can't compile |
| Trusted code | Agda's checker, its backend, GHC | The same. Generated code is checked like any other | Those, plus the evaluator and the translation to its terms, unless verified | Those, plus a much larger backend |
| To prove | The two inverse laws, the laws of the client, agreement with transport | The same, produced for each instance | The evaluator agrees with Agda's rules | A semantics for open programs, preserved by compilation |
| Skills | Agda | Agda reflection, parametricity | Evaluators for cubical theories | That, plus Agda's compiler |
| Prerequisites | None | A second client shape | A fixed fragment, and a decision on which interval theory | A design accepted upstream |
| Effort | Tens of lines for each relationship | 1 to 3 months for functions, pairs and laws; dependent pairs dominate | 3 to 9 months, one engineer | 1 to 3 years, uncertain. Research |
| Risks to speed | Repeated conversion | The same, hidden from the user | Interpretation, substitution | Types and closures as data everywhere, perhaps also in programs that don't use them |
| Maintenance | Low | Follows Agda's reflection interface | A second theory to keep in step | Follows Agda's internals |
| Where it lives | A library | A library using reflection | A library or external program. To *take* Agda terms it needs reflection | The compiler |
| Decisive test | CU1, below | One dependent record, no hand-written law | One open function on input read at run time, within ten times the speed of explicit code | The same function, compiled natively without a term interpreter |

### 4.2 The common examples

| Example | Explicit | Generated | Evaluator | Backend |
| --- | --- | --- | --- | --- |
| Fixed path, variable data | Works (run) | Works in principle | Works on each input | Would work, or be resolved at compile time |
| Choice between maps at run time | Works (run) | Works if both are registered | Works | Would work |
| Transported unary operation | Works, and may be native (run) | Conjugation only, unless a native operation is registered | Conjugation | Conjugation |
| Dependent pair with a branch witness | By hand, with a law to prove | Hard, see below | Works on closed input | Hard |
| Opaque path, no map supplied | Impossible, by a type error | Refused | Works only if the path is a closed term | The only option that covers it |

**Conjugation and native code.** The equivalence between Peano and binary numerals carries the successor to `to ∘ suc ∘ from`. The native binary successor is `inc`. `Proof.agda` proves, for every input, that the transported successor equals `inc`. The proof is by a lemma, and `refl` is refused (run). In compiled code, starting from zero and applying the operation *n* times:

| *n* | Conjugated | Native |
| --- | --- | --- |
| 1,000 | 0.005 s | 0.004 s |
| 2,000 | 0.04 s | 0.001 s |
| 4,000 | 0.22 s | 0.001 s |
| 8,000 | 0.69 s | 0.005 s |

These are single runs of whole processes, so only the trend counts: the conjugated cost grows three to five times as *n* doubles, and the native cost stays within start-up time. Each conjugated step rebuilds the whole number. A faithful compiler of transport would do the same, so **compiling transport wouldn't remove the need for native operations and their proofs**.

**The dependent pair.** Move an operation `f` together with a law `f (f a) ≡ a`. The first field agrees with the conjugate by a path. The second field is a law *about the transported operation*. Offered as a law about the conjugate it is refused, because the two operations are equal only by a path (run, `CompoundBad.agda`). A generator therefore has to transport the law along that agreement, in the right fibre, for each dependent field. This is the main cost of generation.

**Why `uaβ` can't be made a reduction rule.** We tried. Agda ignores the rule, because its left side already reduces to something else (run). Were it accepted, `--safe` would still forbid `--rewriting` (run), and one would owe a proof that reduction stays confluent and terminating. A path is evidence that a program may use. It doesn't make two terms interchangeable for the checker.

### 4.3 Finding the map is a separate problem

- **The swapped encoding.** `swap` has both inverse laws, checked in `Core.agda`. It fails the observation "the converted tag names the same branch": input `true` gives `false`. CA5's `no-law` proves the general form. Invertibility can't tell the two maps apart, so each relationship needs a law stated independently of the map.
- **Disagreeing routes.** Take a direct conversion Bool → Bool that is the identity, and a composite through another type that is the negation. Both are valid equivalences, and they differ at `true` (`Direct.agda`). `uaCompEquiv` says that the path of a composite is the composite of the paths. It doesn't say that two routes agree. If an instance search picks one, importing a module can change what a program computes, without an error. A generator should refuse two registered routes unless it is given a proof that they agree on the stated observations.
- **When an equivalence is the wrong tool.** A finite store as a list, where the first match wins, and as a table. `[(k,1)]` and `[(k,1),(k,2)]` are the same table, so there is no equivalence that respects lookup. One needs the relation "equal lookups at every key", or a quotient of lists by it. The programs that run stay the same, and each operation needs a proof that it respects the relation. This is the example of [NOTE-REPRESENTATION](../NOTE-REPRESENTATION.md), for CA9.

## 5. Proposal for CU1

**Status:** a proposal. Tim decides whether to start it. Our probes already cover its core in about 130 lines, so it is small.

**Question:** can one checked definition both run on input that arrives at run time and be the subject of an open proof about transport, in CLeaP's own terms?

| Part | Requirement |
| --- | --- |
| Operation | The branch tag of a recorded choice, in two encodings, taken from `Orders` or `Selection` |
| Core | `--safe --cubical-compatible`. Forward and inverse maps, both inverse laws, and a law stated separately for each encoding: the tag names the branch that ran |
| Input | The driver reads the tag *and* which of two equivalences to use |
| Proof | Full Cubical, importing the same core: agreement in both directions, for variable tag and variable equivalence |
| Expected answers | A truth table written from the statement of the law, in `agda/expected`, not from the program |
| Negative control | The swap passes both inverse laws. Its branch law must be refused by the checker, and its compiled output must differ from the table |
| Build | `agda/scripts/check.sh` from a clean checkout. No new toolchain |

**The smallest case that would justify generation:** a record with an operation, a law about it and a witness that depends on its result, needed at three different encodings by programs that run. CA5 estimated that transport breaks even at four or five fresh clients. By the [review](../REVIEW-CA5-CA6.md), what counts is the number of *different* obligations, not of uses.

**Stop** after CU1 if no client in CLeaP needs a second relationship to run, or if CA7 already delivers the table above. CA7 and CU1 overlap: CA7's first two consumers and its driver would do most of this work. We recommend **folding CU1's extra requirement, the choice of equivalence at run time, into CA8**, and not running a separate step.

## 6. Recommendations

**CLeaP**

1. Keep explicit maps in the compatible core, with agreement proofs in a separate Cubical module.
2. For each relationship, state one observation that a wrong but invertible map would fail.
3. Prefer a native operation and a proof over conversion there and back wherever the operation repeats.
4. Don't adopt `--cubical=no-glue` for this purpose. It has no univalence.
5. When the pin next moves, wait for a release with fixes for issues 9031 and 9032. The library must move with it: the CA7 thread found that cubical 0.9 doesn't parse under Agda 2.9.0.

**Upstream research**

A general backend is an interesting problem that nobody seems to be working on in public. It needs a run-time form for types, an answer for higher constructors, and a proof for open programs. We recommend deferring it, and returning only for a use that explicit maps can't serve. The case to look for is a path that is *computed* at run time and that nobody can give as maps.

### Unsent note for the Agda maintainers

*Nothing has been sent. Tim decides whether to.*

> 1. Is there a statement of soundness for `--erased-cubical` that covers the GHC backend as it is now, with `primTransp` and `primHComp` compiled to the identity and with issue 6990 open?
> 2. The documentation says that postulating univalence under `--cubical=no-glue` should be sound. The backend compiles such modules, and transport along the postulate returns its input unchanged. Should the compiler warn?
> 3. The check for full Cubical reads the main file's own options. With `--cubical` in the `.agda-lib` file, compilation stops only when GHC can't find the main module. Is that intended?
> 4. Does anyone work on issue 3753? Would a backend that keeps equivalences in types at run time be welcome as an experiment?

## 7. Limits of this report

- The erasure theorem depends on its unproved conjecture, and it is about a small language. We found no later proof that covers Agda.
- The comments of GitHub issues were read in a stored copy of September 2026 (#4701 and #7835). Titles, states and dates come from GitHub's search on 24 December. The other issues and pull requests were read by their opening text only.
- We read Huber's canonicity paper, Trocq and univalent parametricity in part, and representation independence by its abstract. Of cctt we read the README and parts of the source. We didn't build cctt or repeat its timings.
- GitHub's search also shows other experimental cubical checkers from 2026, one of them (gandr) with an evaluator compared against cctt. We couldn't open its page, and haven't assessed any of them.
- CA7's results weren't available. Nothing here depends on them, except the advice in section 5 on how to combine the two.

## Appendix: probes and commands

All ran in a temporary directory, outside the repository. On the pin:

```bash
nix-shell --pure agda/toolchain.nix --run 'cd <dir> && agda --compile Main.agda'
echo "1 0 0"    | ./Main    # swap, on false: prints "true false"
echo "0 0 4000" | ./Main    # 4,000 conjugated successors: prints the numeral's length, 11
echo "1 0 4000" | ./Main    # the same with the native successor
```

The four small checks need `depend: cubical` and `flags: --cubical --guardedness -W noUnsupportedIndexedMatch` in their library file. `Core.agda` and `Main.agda` share a library file with `include: .`. `Proof.agda` needs `depend: cubical` and Core on its path. `Wrong.agda` and `FullF.agda` need `--no-libraries` only. For 2.9.0 we used nixpkgs `cd291a7750a7ba249c7caabda5f3a65f61d5ba89`, attribute `haskellPackages.Agda.bin`, with the pinned GHC through `--with-compiler`, and replaced the option on the first line of `Wrong.agda` and `FullF.agda`.

<details><summary>`Wrong.agda`: transport compiled to the identity</summary>

```agda
{-# OPTIONS --erased-cubical #-}
module Wrong where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.Equiv
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma
open import Agda.Builtin.IO
open import Agda.Builtin.Unit
open import Agda.Builtin.String
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate putStrLn : String → IO ⊤
{-# COMPILE GHC putStrLn = T.putStrLn #-}

not : Bool → Bool
not true = false
not false = true
not-not : (b : Bool) → not (not b) ≡ b
not-not true  _ = true
not-not false _ = false

transport : {A B : Set} → A ≡ B → A → B
transport p a = primTransp (λ i → p i) i0 a

-- The interface of univalence for these types, as a postulate with a computation law.
postulate
  ua  : {A B : Set} → A ≃ B → A ≡ B
  uaβ : {A B : Set} (e : A ≃ B) (a : A) → transport (ua e) a ≡ equivFun e a
postulate not≃ : Bool ≃ Bool
postulate not≃-fun : (b : Bool) → equivFun not≃ b ≡ not b

flipped : Bool
flipped = transport (ua not≃) true
-- provably false
_∙_ : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
_∙_ {x = x} p q i = primHComp (λ j → λ { (i = i0) → x ; (i = i1) → q j }) (p i)
law : flipped ≡ false
law = uaβ not≃ true ∙ not≃-fun true

show : Bool → String
show true = "true"
show false = "false"
main : IO ⊤
main = putStrLn (show flipped)
```

</details>

<details><summary>`Core.agda`: the maps that run, safe and compatible</summary>

```agda
{-# OPTIONS --safe --cubical-compatible #-}
module Core where
open import Agda.Builtin.Bool public
open import Agda.Builtin.Equality public
open import Agda.Builtin.Nat public using (Nat; zero; suc)

-- Two equivalences with the same end points, as data with inverse laws.
record _≅_ (A B : Set) : Set where
  constructor equiv
  field to : A → B
        from : B → A
        from-to : (a : A) → from (to a) ≡ a
        to-from : (b : B) → to (from b) ≡ b
open _≅_ public
not : Bool → Bool
not true = false
not false = true
not-not : (b : Bool) → not (not b) ≡ b
not-not true = refl
not-not false = refl
same swap : Bool ≅ Bool
same = equiv (λ b → b) (λ b → b) (λ _ → refl) (λ _ → refl)
swap = equiv not not not-not not-not
choose : Bool → Bool ≅ Bool
choose true = swap
choose false = same

-- Peano numbers and bijective binary numerals.
data N : Set where
  z : N
  s : N → N
data B : Set where
  e : B
  one two : B → B
inc : B → B
inc e = one e
inc (one b) = two b
inc (two b) = one (inc b)
twice : N → N
twice z = z
twice (s n) = s (s (twice n))
toN : B → N
toN e = z
toN (one b) = s (twice (toN b))
toN (two b) = s (s (twice (toN b)))
ofN : N → B
ofN z = e
ofN (s n) = inc (ofN n)
cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl
trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q
toN-inc : (b : B) → toN (inc b) ≡ s (toN b)
toN-inc e = refl
toN-inc (one b) = refl
toN-inc (two b) = cong (λ n → s (twice n)) (toN-inc b)
toN-ofN : (n : N) → toN (ofN n) ≡ n
toN-ofN z = refl
toN-ofN (s n) = trans (toN-inc (ofN n)) (cong s (toN-ofN n))
ofN-twice : (n : N) → inc (ofN (twice n)) ≡ one (ofN n)
ofN-twice z = refl
ofN-twice (s n) = cong (λ b → inc (inc b)) (ofN-twice n)
ofN-toN : (b : B) → ofN (toN b) ≡ b
ofN-toN e = refl
ofN-toN (one b) = trans (ofN-twice (toN b)) (cong one (ofN-toN b))
ofN-toN (two b) = trans (cong inc (ofN-twice (toN b))) (cong two (ofN-toN b))
numerals : N ≅ B
numerals = equiv ofN toN toN-ofN ofN-toN

-- The successor moved by conjugation, and the native one, equal on every input.
conjugated : B → B
conjugated b = ofN (s (toN b))
commutes : (b : B) → conjugated b ≡ inc b
commutes b = cong inc (ofN-toN b)

times : Nat → (B → B) → B → B
times zero f b = b
times (suc n) f b = times n f (f b)
size : B → Nat
size e = 0
size (one b) = suc (size b)
size (two b) = suc (size b)
```

</details>

<details><summary>`Main.agda`: the driver</summary>

```agda
{-# OPTIONS --cubical-compatible #-}
module Main where
open import Core
open import Agda.Builtin.IO
open import Agda.Builtin.Unit
open import Agda.Builtin.String
{-# FOREIGN GHC import qualified Data.Text as T #-}
{-# FOREIGN GHC import qualified Data.Text.IO as T #-}
postulate
  interact : (Bool → Bool → Nat → String) → IO ⊤
{-# COMPILE GHC interact = \f -> do { [a,b,c] <- fmap words getContents; T.putStrLn (f (a=="1") (b=="1") (read c)) } #-}
open import Agda.Builtin.Nat using () renaming (_+_ to _+ⁿ_)
show : Bool → String
show true = "true"
show false = "false"
infixr 5 _&_
_&_ : String → String → String
_&_ = primStringAppend
out : Bool → Bool → Nat → String
-- first bit: which equivalence, or for the count the native (1) or conjugated (0) successor
out k b zero = show (to (choose k) b) & " " & show (from (choose k) (to (choose k) b))
out true _ n = primShowNat (size (times n inc e))
out false _ n = primShowNat (size (times n conjugated e))
main : IO ⊤
main = interact out
```

</details>

<details><summary>`Proof.agda`: agreement with transport, full Cubical</summary>

```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module Proof where
open import Cubical.Foundations.Prelude hiding (cong)
import Cubical.Foundations.Prelude as P
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Equality using (eqToPath)
open import Core hiding (_≡_; refl; trans)

toEquiv : {X Y : Type} → X ≅ Y → X ≃ Y
toEquiv c = isoToEquiv (iso (to c) (from c) (λ b → eqToPath (to-from c b)) (λ a → eqToPath (from-to c a)))

-- The map that runs agrees with transport, for a choice and an input that are variables.
forward : (k b : Bool) → transport (ua (toEquiv (choose k))) b ≡ to (choose k) b
forward k = uaβ (toEquiv (choose k))
backward : (k b : Bool) → transport (sym (ua (toEquiv (choose k)))) b ≡ from (choose k) b
backward k = ~uaβ (toEquiv (choose k))

-- The native successor is the transported one.
moved-suc : B → B
moved-suc = transport (λ i → ua (toEquiv numerals) i → ua (toEquiv numerals) i) s
native : (b : B) → moved-suc b ≡ inc b
native b = uaβ c (s (transport (sym (ua c)) b)) ∙ P.cong (λ n → ofN (s n)) (~uaβ c b) ∙ eqToPath (commutes b)
  where c = toEquiv numerals
```

</details>

<details><summary>`CompoundBad.agda`: the law beside a transported operation, last definition refused</summary>

```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module CompoundBad where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
-- A dependent pair of an operation and a law, over any equivalence: the first field is the conjugate, by a path.
Op : Type → Type
Op A = Σ (A → A) (λ f → ∀ a → f (f a) ≡ a)
first : {A B : Type} (e : A ≃ B) (x : Op A) (b : B) → fst (subst Op (ua e) x) b ≡ equivFun e (fst x (invEq e b))
first e x b = uaβ e (fst x (transport (sym (ua e)) b)) ∙ cong (λ a → equivFun e (fst x a)) (~uaβ e b)
-- the second field is a law about that first field, not about the conjugate
second : {A B : Type} (e : A ≃ B) (x : Op A) (b : B) → fst (subst Op (ua e) x) (fst (subst Op (ua e) x) b) ≡ b
second e x = snd (subst Op (ua e) x)
bad : {A B : Type} (e : A ≃ B) (x : Op A) (b : B) → equivFun e (fst x (invEq e (equivFun e (fst x (invEq e b))))) ≡ b
bad e x = snd (subst Op (ua e) x)
```

</details>

<details><summary>`Pair.agda`: a transported dependent pair</summary>

```agda
module Pair where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Vec
-- a tag with a witness of which branch it names
Named : Bool → Type
Named b = b ≡ true
P : (i : I) → ua notEquiv i → Type
P i x = ua-gluePath notEquiv {x = true} {y = false} refl i ≡ x
start : Σ Bool (λ b → true ≡ b)
start = true , refl
end : Σ Bool (λ b → false ≡ b)
end = transport (λ i → Σ (ua notEquiv i) (P i)) start
base : fst end ≡ false
base = refl
second : PathP (λ i → false ≡ base i) (snd end) refl
second = isSet→isSet' isSetBool _ _ _ _
```

</details>

<details><summary>`Vecs.agda`: a stuck transported vector, last line refused</summary>

```agda
module Vecs where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Vec
v : Vec ℕ (1 + 2)
v = 7 ∷ 8 ∷ 9 ∷ []
w : Vec ℕ (2 + 1)
w = subst (Vec ℕ) (+-comm 1 2) v
hd : head w ≡ 7
hd = refl
```

</details>

<details><summary>`OpenAny.agda`: transport on a variable, refused</summary>

```agda
module OpenAny where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Vec
open-any : {A B : Type} (e : A ≃ B) (a : A) → transport (ua e) a ≡ equivFun e a
open-any e a = refl
```

</details>

<details><summary>`Direct.agda`: two routes that disagree</summary>

```agda
module Direct where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Vec
-- direct: identity; composite: not. Both are equivalences.
direct composite : Bool ≃ Bool
direct = idEquiv Bool
composite = compEquiv notEquiv (idEquiv Bool)
disagree : equivFun direct true ≡ equivFun composite true → true ≡ false
disagree p = p
comp-law : {A B C : Type} (e : A ≃ B) (f : B ≃ C) → ua (compEquiv e f) ≡ ua e ∙ ua f
comp-law = uaCompEquiv
```

</details>

<details><summary>`FullF.agda`: a term of an empty type, from Agda issue 9032</summary>

```agda
{-# OPTIONS --safe --cubical #-}
module FullF where
open import Agda.Primitive.Cubical
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.HCompU using (primFaceForall)
open import Agda.Builtin.Unit using (⊤; tt)
F : I → I → I
F x y = primFaceForall (λ i → i ∨ (x ∧ (~ y)))
cover : (x y : I) → IsOne (~ (F x y)) → IsOne ((~ x) ∨ y)
cover x y h = h
data Empty : Set where
boundary : (x : I) → Partial ((~ x) ∨ x) Set
boundary x (x = i0) = ⊤
boundary x (x = i1) = Empty
impossible : Empty
impossible = primTransp (λ x → boundary x (cover x x itIsOne)) i0 tt
```

</details>

