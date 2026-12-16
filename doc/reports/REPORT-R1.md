# Report: step R1 (open answers and a negative control)

16 December 2026 · brief: `doc/TASK-R1.md` · code: `KicsLean/SortCounterexample.lean`, `KicsLean/OpenAnswer.lean`, `Cleap/Tests/OpenAnswer.lean`, `Cleap/Tests/SumTo.lean`

Every required theorem is proved, and G3 is done. The headline result is in `Cleap/Tests/OpenAnswer.lean`:

> `positive := let x := free; let y := free; (x =:= succ y) &> x` is searched by `positive.R.search 1`. The run is exhaustive and reports **one** answer, `succ _1` with `_1` undecided. That one answer has an instance for every positive number (`answer_instances`). For every run that reports exhaustive, the covered values are exactly the positive numbers (`covers_iff`).

The step was branched before steps A1 and S1 merged, then merged with them. After A1, every headline theorem of R1 depends on at most `propext` and `Quot.sound`, which is L13's target. The concrete runs depend on no axioms.

## 1. Status

### Acceptance criteria

| Criterion | Status |
| --- | --- |
| `lake build --wfail` succeeds; `lake test`, `check-forbidden`, `check-compat`, `test-checks` pass | Met (after merging A1 and S1) |
| X1–X3, P1–P6, C1–C5, G1–G2 proved, axioms pinned; G3 done or explained | Met; G3 done |
| No new direct classical use | Met: no `Classical.*`, `open Classical` or `classical` in the new files; A1's audit (R9) reports 0 declarations needing `Classical.choice` |
| Only new files, plus import lines | Met: four new Lean files, two import lines in `KicsLean.lean`, two in `CleapTests.lean`, plus `doc/TRACE.md` §13 and this report |
| `doc/TRACE.md` §13, one row per theorem group, naming L14, L17, L19 | Met |
| `doc/reports/REPORT-R1.md` | This file |

### Theorems and pinned axioms

`∅` means no axioms. `pQ` means `propext` and `Quot.sound`.

| Id | Theorem | Axioms |
| --- | --- | --- |
| X1 | `SortCounterexample.x1`: `D` is well-scoped, and `addBind [] (i, alias j) = some D` | pQ |
| X2 | `x2`: probing `i` as a number and `j` as a pair both give `hole j` | ∅ |
| X3 | `x3`: no ground term decodes at both sorts; `no_model`: hence no `σ ⊨ D` reads both | `propext` |
| K1, K4 | `Covers`; `Refining.covers_iff` (coverage of an exhaustive run = `R`, from soundness plus search-free success) | pQ |
| Absence | `Refining.not_answers_of_empty`; `N.L.sem_approx` (values survive refinement) | pQ; ∅ |
| D10 | `N.L.need_unify`: the guard of `a =:= b` demands no fuel under any valuation | ∅ |
| P1 | `search1_result`: 1 round, 2 nodes, exhaustive, one answer, residual | ∅ |
| P2 | `sem_positive`: the value `succ n` under the explicit coherent valuation, at every fuel `m` | pQ |
| P3 | `search_sound`: every instance of every reported answer of every run is positive | pQ |
| P4 | `covers_iff`: every exhaustive run covers exactly the positive numbers | pQ |
| P5 | `answer_instances`: the one answer has an instance for every `succ n`; also `search_has_instance` (S3) | pQ |
| P6 | `answers_iff`: denotation = positive numbers, without search | pQ |
| C1 | `cyclic_search`: exhaustive, no answers, 1 node; `cyclic_rejected_by_occurs` | ∅ |
| C2 | `cyclic_no_answer`: no answer under any coherent valuation, without search | pQ |
| C3 | `cyclic_absent`: no answer at any fuel, from C1 and E2 alone; `cyclic_not_covered` | pQ |
| C4 | `starved`, `fed`, `starved_covers_nothing` | ∅ |
| C5 | `c5b_exhausts`: rigid identity on a free `Bool` exhausts at fuel 1 | ∅ |
| G1 | `SumTo.sem_sumTo`: for `add a b = k`, the value `a` at every fuel `m ≥ a + 1` | pQ |
| G2 | `SumTo.covers_iff`, and `SumTo.answers_iff` (denotation) | pQ |
| G3 | `SumTo.t1_searchFree`: step 3i's T1 from G1 and soundness, no run | pQ |
| O1–O4 | `#guard` on the rendered answer `S(_1)`; `searchAt_result` (fuel 0, 1, 2); `cyclic_alias_otherwise`; `o4` | ∅ |
| O5 | X1–X3 pinned, as above | |

O3 is done in its light form only. It shows that the occurs check is the only branch of `addAliasF` that refuses the alias. It does not run a mutant search, which would need copies of `addBinds`, `checkConstraint` and the probe in the test module.

## 2. Design findings

**2.1 Exhaustiveness and residual answers interact as the design says.** E2 promises that every value is an *instance* of a reported answer, not that it is reported. `positive` is the clean case: one answer and infinitely many values. `covers_iff` and `answer_instances` are the design's reading, proved. The "stronger reading" in DESIGN.md's exhaustiveness paragraph is false here in the most direct way.

**2.2 Fuel bounds.** P2 holds at every fuel, `m₀ = 0`. G1's bound is `m₀(a, b) = a + 1`. It is the addition's demand on the narrowed variable `x` (`need σ x`), and it doesn't depend on `b` or `k`. The guard contributes nothing, because `need_unify` proves that `=:=` demands no fuel. D10 states this ("`=:=` takes no fuel"), but no theorem proved it before. The search's own threshold `n₀` is existential (E2) and is combined by `max`, as K4 says. So the bound grows linearly in the value of each *narrowed* variable, and not at all in variables that are only bound. Concretely, `sumTo 3` exhausts by fuel 8 (O4).

**2.3 Absence needs monotone values, which the runtime didn't state.** C3 has to rule out a value at a fuel *below* E2's threshold. Refinement only replaces `cut`s, so a value survives it, but no class or lemma said so. I proved `N.L.sem_approx` for the reference and `sem_mono` for the generated type, through the generated `toRef_mono`. **Proposal:** make "values survive refinement" a law, per lifted type, next to `LawfulProbe`. Then `Refining.not_answers_of_empty` needs no hypothesis, and the absence theorem holds for every connected type.

**2.4 The generator gives no `R` to definitions with parameters.** As the brief says, `sumTo.L.mono` is generated but `sumTo.R` is not. Building `R k` by hand needed three things:
- refinement, from `sumTo.L.mono` with the parameter held fixed;
- reflexivity of the generated `N.L.Approx`, which isn't generated (`approx_refl`, 9 lines);
- goodness of the embedded parameter (`ofNat_good`, through `embed_toRef`).

To emit `f.R : (params) → Refining`, the generator needs:
- an `ApproxRefl` instance per lifted type;
- the parameter's embedding as the argument;
- goodness of `embed` for each connected type.

**2.5 Goodness is still hand-written for every query.** `positive_good`, `cyclic_good` and `R_good` each take three lines, from the reference lemmas through `toRef`, as `sumTwo_good` does. This is E1's subject.

**2.6 Residual (K2) is defined for the reference `N.L` only.** `N.L.residual D t` probes `t` under `D` and looks for a hole that `D` leaves undecided. Generated types use it through `toRef`. A per-type version needs a small class (open holes of a resolved value), which R2 will need for pairs.

**2.7 Starved runs.** In C4, budgets 0 and 1 starve `positive`, and budget 0 starves `cyclic`. Each run reports `budgetCut` and not exhaustive, and `Refining.search` runs every round (`perRound` has three entries for `search 4`). These starved runs report no answers, so they cover nothing (`starved_covers_nothing`). In general a starved run may still report answers. S2 then still holds for them (`Refining.answers_of_covers` needs no exhaustiveness), but no completeness or absence claim follows.

**2.8 The cross-sort counterexample (X1–X3).** It is as REVIEW-24-36 §2 describes. I added `no_model`: every `σ ⊨ D` gives `i` and `j` the same term, so no valuation reads `i` as a number and `j` as a pair. Nothing shows that the search builds `D` from a well-typed program.

**2.9 Agreement with the design and the brief.** I found no disagreement.
- K1's "match `Refining.search_exact`" holds: `Covers` is exactly that theorem's left-hand side.
- K3 holds: every source statement uses the skeleton `Correspondence.addS` or plain constructors.
- K5 holds: every valuation is a `Valuation.ofRoots`, coherent by construction.

## 3. Choices made

- **`Covers`** is generic over `Semantics α β`, in `KicsLean/OpenAnswer.lean`, defined once.
- **K4 packaged as one theorem**, `Refining.covers_iff`, which takes soundness and a search-free success theorem as hypotheses. P4 and G2 are each a one-line application.
- **P5 strengthened.** It says that the one answer has an instance for *every* positive number, not only one instance. S3 is also stated.
- **C3 stated as plain absence:** `¬ answers cyclic.R.run v`, at any fuel. This is via `not_answers_of_empty` and 2.3, not via C2.
- **C4** uses `search 4` (rounds 1, 2, 4), so the absence of an early stop is visible.
- **C5** uses fuel 1, the smallest that exhausts. At fuel 0 the rigid call is cut, which is pinned too.
- **O2** uses `searchAt` at fuels 0, 1 and 2. `Refining.search` stops after the first exhaustive round, so its rounds can't show fuel independence.
- **The R1 audit:** `#audit_generated` at the end of `SumTo.lean` counts everything that module imports (107 generated declarations, 80 generated proofs, in A1's format). `Cleap/Tests/Audit.lean` is untouched.

## 4. Proof cost

Sizes are in lines, including statements.

| Proof | Lines | Generator could emit it? |
| --- | --- | --- |
| `need_unify` and its four lemmas (once, runtime) | 76 | Runtime lemma, once per lifted type's unifier |
| `Refining.covers_iff`, `not_answers_of_empty` (once) | 31 | Runtime |
| `N.L.sem_approx` (once per reference type) | 33 | Runtime, as a class law (2.3) |
| `toRef_positive`, `toRef_cyclic`, `toRef_sumTo` | 9–10 each | Yes: `simp` with the round trip, then `rfl`; the shape is fixed by the query |
| `positive_good`, `cyclic_good`, `R_good` | 7–8 each | Yes (E1): the query's case tree selects the goodness lemmas |
| `sem_positive` (P2) | 25 | Yes, given the items below |
| `sem_sumTo` (G1) | 33 | Yes, given the items below |
| `answers_sound` (P6, G2 sound halves) | 18–23 | Mostly: the J3 sound lemmas compose in reverse |
| `answer_instances` | 15 | Not needed by a generator |

To make P2 and G1 mechanical for a new query, E1 would emit or reuse:
1. the query's reference reading (`toRef_q`), by `simp` and `rfl`;
2. a J3 complete lemma with its fuel bound for every lifted function the query calls. Only `add` has one today (`SemLemmas.add.L_complete`, by hand);
3. `need_unify` per unifier (done for `N.L`) and `ensure.L_complete` (exists);
4. a witness valuation built from a source solution, by `Valuation.ofRoots` over the query's root IDs (`idAt k root = prog [k]`);
5. the fuel bound, as the sum of the J3 bounds of narrowed variables.

## 5. Recommendations for step R2

1. **Joint answers need a `Semantics` for products** on the *generated* side. `Prod` is not connected today (I1 connects only Peano and two-constant shapes), so the query `(x, y)` against `(x, z)` needs either a pair connection to `KicsLean.Pair.L` or R2's reference-side query. `Covers` is already per answer with one valuation, which is the L17 shape that R2 needs.
2. **The `need_unify` analogue for `Pair.L` and `Bool.L`.** The proof pattern is the same: induction over the unifier's continuations.
3. **Make "values survive refinement" a class law (2.3)**, so that absence holds for pairs without a hypothesis.
4. **A per-type "open holes" class for K2 (2.6).**
5. **X1–X3 should change status, not disappear.** With a sort context, the expected theorem is `¬ Compatible Γ D` for `Γ = [i ↦ N, j ↦ Pair N N]`, together with the instance theorem over compatible states.
6. **Emit `R` for definitions with parameters (2.4)** before R2's queries need them.
