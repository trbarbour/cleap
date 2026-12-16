# Report: step S2 (translation validation)

16 December 2026 · brief: `doc/TASK-S2.md` · code: `Cleap/Bridge/` (Lake library `CleapBridge`)

Source and target now meet. For five queries written as ordinary `@[logic]` declarations, the source observations of step S1 and the denotation of the code the generator emits are proved equal, in both directions and at every fuel. Three mutants of the generated code (lost sharing, added sharing, an eager `let`) are proved to break that equality. A reader from a user's declaration to the source syntax tree is checked against S1's hand-written trees, and covers the capture tests that S1 could not express. Every headline theorem uses at most `propext`.

## 1. Status

### Acceptance criteria

| Criterion | Status | Evidence |
| --- | --- | --- |
| `lake build --wfail` and every check pass | Met | 151 jobs, no warnings; `lake test`, `test-checks.sh`, `check-forbidden.sh`, `check-classical.sh` (now 42 modules), `check-compat.sh`, `check-source-deps.sh` pass locally |
| P1–P4, M1–M3 proved; X1–X3 pass; axioms pinned | Met | Section 1.2; `Cleap/Bridge/Axioms.lean` |
| Only new files, plus the lakefile stanza, TRACE §16 and the report | Met, plus the brief's allowed line in `check-classical.sh` | `CleapBridge` is also in `defaultTargets`, as S1's library is, so that CI builds it |
| This report | Met | |

### Theorems

All in namespace `Cleap.Bridge`. "None" means no axioms.

| Id | Statement | Declarations | Axioms (pinned) |
| --- | --- | --- | --- |
| V4 | Any generated case function on a two-constant type, given its six definitional equations, means `caseS` on a value without holes | `IsCase`, `IsCase.sem` | none |
| V4 | The generated `zero <|> one` at choice ID `i` means the constant the valuation chooses at `i` | `sem_coin` | none |
| P1 | `let x := coin; same x x`: `Obs e1b (enc b) ↔ answers e1b.L b`, observations exactly `zero` | `p1_ts`, `p1_st`, `p1` | `propext` |
| P1p | The same through a pair (`let p := (x, x); same (fst p) (snd p)`) | `SourceTrees.e1p_obs`, `p1p` | `propext` |
| P2 | `same coin coin`: both bits | `p2_ts`, `p2_st`, `p2` | `propext` |
| P3 | `let x := failed; zero`: exactly `zero` | `p3` | `propext` |
| P4 | `match (zero, failed) with \| (a, _) => a`: exactly `zero` | `SourceTrees.e5m_obs`, `p4` | `propext` |
| M1 | Lost sharing: the mutant answers `one`, the source excludes it | `m1_e1pLost(_fails)`, `m1_e1bLost(_fails)` | `propext` |
| M2 | Added sharing: the source observes `one`, the mutant never answers it | `m2_e2bShared(_fails)` | `propext` |
| M3 | Eager `let`: the source observes `zero`, the mutant has no answer | `m3_e3Eager(_fails)` | `propext` |
| X1 | `source% d` is S1's tree for `e1b`, `e2b`, `e3`, and `SourceTrees`' for `e1p`, `e5`; P1 restated about `source% e1b` | `ExtractTests.x1_*`, `p1_decl` | none, `propext` |
| X2 | Shadowed names read to the right binder | `x2_e7`, `x2_shadowPair`, `x2_shadowMatch` | none |
| X3 | A call, a function, `free`, a non-logic name: rejected with a message | pinned `#guard_msgs` | — |

The S→T halves give one coherent valuation that produces the value at **every** fuel (`n₀ = 0`), which is persistence at larger fuel in its strongest form. The queries call no recursive function and contain no holes, so fuel never matters (finding 4). The generated code of the bridge passes the generated-code audit: 69 declarations, all with no axioms.

## 2. Design findings

1. **The generator realises sharing across nested matches by substituting the matched constant, not by inspecting the shared choice again.** In `e1b`, written as `let x := coin; match x with | zero => match x with … | one => match x with …`, the generated inner cases inspect `Bit.L.zero` and `Bit.L.one` (`e1b_inner_known`, by `rfl`). That is sound under call-time choice, and P1 proves it. But it means that E1b as REPORT-S1 §5 proposed it tests the case tree, not the choice ID: the shared ID is inspected once. I added **E1p**, which passes `x` through a pair so that two cases inspect copies of one choice, and proved P1p and its mutant M1. It also changes what "lost sharing" means for `e1b`. There is no second use of `x` left to give a fresh ID, so the mutant must re-evaluate `coin` in each inner case. That mutant means exactly what the generated `e2b` means (`e1bLost_sem_e2b`).

2. **One generic lemma covers every generated case function on a two-constant type, but each match site is its own constant.** `IsCase.sem` proves the meaning of a case from six definitional equations (constants, `choice`, `fail`, `guard`, `cut`), and every generated case function proves them by `rfl` after splitting the recursion fuel (`is_case`). That is the "per-construct lemma and explicit composition" that ADOPTION asks for in E1, and it worked on the first attempt. The cost is one line per match site, because the generator emits a fresh `M1.L`, `M2.L`, … for each `match`. Two mutants that call different generated case functions with identical bodies are not definitionally equal, only semantically equal (M1 for `e1b`). **Recommendation for E1:** let the generator emit the `IsCase` instance with each case function, or emit cases through one shared combinator, so that the composition needs no hand-written lines.

3. **A pair match must be read as a `let`.** `match s with | (a, b) => body` evaluates `s` once, and both pattern variables observe that one value. The reader therefore produces `let p := s; body[fst p / a, snd p / b]`. Reading it as `body[fst s / a, snd s / b]` would duplicate `s`, which is the substitution semantics that S1's N2 rules out. The generator matches the pair directly (`Prod.L.mk` fields) and creates no `let`, but the two agree (P1p, P4). As a consequence, E5 as written in S1 (`fst (zero, failed)`) is not what a user's `match` denotes. P4 is stated against `e5m = let p := (zero, failed); fst p`, with its own source proof.

4. **Fuel and holes are the same question.** Without holes, generated code never narrows, and its meaning doesn't depend on fuel: `sem_e1b` and the others hold for every `n`. The only fuel-dependent equation of a generated case is the hole case (`narrow i k`, where `k` is the recursive call, a `cut` at fuel 0). So the next slice, which adds free variables, is also where persistence becomes a real obligation. Its bound will be the `need` function the reference already has (`KicsLean.Bool.L.need`).

5. **REPORT-S1's lossy decoding (finding 4) didn't arise here.** These queries never produce `cut`, so `fail` and `cut` both mapping to "no observation" never had to be used. It will matter as soon as holes appear (finding 4).

6. **ADOPTION S2's arithmetic extension was already done by R1.** `sumTo k` for every `k`, with a fuel bound, is `Cleap.Tests.SumTo.sem_sumTo`. Its combination with eventual coverage is `covers_iff` (REPORT-R1 §2.2). The source layer has no numbers yet, so there is no source side to pair it with. This should be redone as a paired theorem once the source has naturals or recursion.

7. **The pairs that ADOPTION states E1 and E2 with still can't be query results.** Products are not connected (R2). Pairs inside a query are fine: `deriving instance Lifted for Prod` was enough, and P1p and P4 use them. The paired E1 and E2 with pair results should follow R2.

8. **`@[logic] def d` declares `LogicSkel.d` and `d.L`, but no `d`.** The reader resolves a name through `d.L`, so that the usual namespace and `open` rules apply. This is worth stating in DESIGN's surface section: a user can't `#check d`.

## 3. Choices made

**C1. The target denotation is `KicsLean.answers`, not search.** The brief and ADOPTION ask for the paired theorem before any appeal to the scheduler. Search-level statements follow from existing theorems (`Refining.search_exact`) once a program is good.

**C2. Per-construct lemmas on the generated type, not through `toRef`.** The generated `Semantics` is the reference's, transported (step 3i, J1). The constructor lemmas unfold that once (`sem_choice`, `sem_guard`), and nothing after them mentions `toRef`. So the composition reads like the source rules.

**C3. `IsCase` is a structure of definitional equations, not a class.** Each instance is a theorem about one generated constant, and nothing is resolved implicitly. That keeps every step visible, which matters while the shape of generated code is still changing.

**C4. Hole-freeness is an inductive predicate (`NoHole`), not a type.** Generated code uses one lifted type for every value, so a refinement type would need casts at every call. The predicate is discharged once per choice (`noHole_coin`).

**C5. Mutants are `Program`s in the bridge, not a lifter variant.** A mutated lifter would change the generator, which this step must not touch. Each mutant differs from the generated code at one site. Where that holds by `rfl` it is stated (`e1p_eq`, `e3_eq`); for `e1b` it holds semantically (finding 2). "The paired theorem fails" is stated as a proposition (`LosesSoundness`, `LosesCompleteness`) and proved, not left to a failing tactic.

**C6. The reader is a term elaborator over the skeleton, with structural recursion on a depth bound.** Codex's review of PR 44 found two ways the first version disagreed with the generated code. It beta-reduced an applied `fun`, which duplicates a choice; a source redex is now read as a `let` of its argument, as the lifter binds it (`x1_redex`). And it read every pair `match` as a lazy `let`, although the generated `match` demands the pair; a pair match is now accepted only when its body inspects a field first, which makes the two agree, and is otherwise rejected (`ignoresPair`). Both are reader bugs of exactly the kind the remaining trusted step allows, which is the argument for verifying the reader later. It reads `LogicSkel.d`, which is the elaborated user term with the placeholders, so it does not share the lifter's case trees (ADOPTION: "avoid deriving both sides from a single already-transformed case tree"). It is total, so it needed no exemption from check C1. A `match` on a two-constant type is read by constructor, not by position: the reader asks Lean which alternative a constructor reduces to (`x1_swapped`).

## 4. Proof cost

About 1,100 lines in seven modules: target lemmas 180, source trees 100, paired theorems 310, mutants 160, reader 220, its tests 90 and the pins 55. Everything compiled within a few attempts. The generic case lemma was the only real proof; every query is a few rewrites by it. The reader took the longest, mostly in finding how Lean 4.25 represents `have` (a non-dependent `letE`) and matchers.

## 5. What the next source slice and the bridge need

- **Holes and fuel.** Add the hole equation to `IsCase` (`F (hole i) = narrow i (k …)`), and prove the case lemma under `need σ x ≤ n`, as `KicsLean.N.L.add.L_complete` does. Then the S→T half gets a real threshold, and R1's `sumTo` bound becomes a pairing target.
- **Free variables in the source.** S1's report proposed `let x := free` deriving any approximation, one environment entry shared by every use. On the target side, a free variable is a hole whose value `σ` gives. The bridge then relates one source environment to one valuation. That is the same correspondence that `σ` already plays for choices (V4).
- **Function calls.** The generator emits one lifted function per definition, with recursion fuel. The bridge needs a per-function lemma of the same shape as `IsCase.sem`, ideally generated (finding 2), and the source needs the call rule from REPORT-S1 §4.
- **Pairs as results** after R2, then the paired E1 and E2 as ADOPTION states them.
- **A closure test**, as ADOPTION S2 asks for later: a captured choice shared across calls and a local choice fresh at each call.
