import KicsLean.AliasBranch
import KicsLean.Completeness
import KicsLean.Proofs
import KicsLean.Reference

/-!
# KicsLean.SearchExamples: examples that run the search in the kernel (step I22.2)

doc/TASK-I22.md, N6. One example and four counterexamples that stood in the files whose theorems they are about.
Their proofs are decisions, and the kernel runs the search to check them, so they need the bodies of `KicsLean.Search`
where the theorems need only facts about it. They are clients like any other test: nothing imports this file but
tests. Names, statements and proofs are as they were; each file says where its own went.

* From `Proofs`: `theorem5_counterexample`, `theoremE_arbitrary_map_counterexample`.
* From `Reference`: `built_admits_ill_scoped`.
* From `Completeness`: `coin_complete`.
* From `AliasBranch`: `canon_value_dead`.

The examples of `Sorts` are in `KicsLean.SortCounterexample`.
-/

namespace KicsLean

/-! ## Theorem 5, exhaustiveness: the brief's statement does not hold with open answers

Theorem 5 of the brief reads: if `searchAt n P` returns `exhaustive`, then every `v` with
`eval D (P n s₀) = value v` for some `D` is among the answers. With open answers (B12)
this is false: the program `free` is searched exhaustively and reports the open hole
`_`, but a map that decides the hole evaluates it to `0`, which is not reported. The
statement needs "is an instance of some answer" (see doc/reports/REPORT.md). -/

/-- The program `free`. -/
def freeProgram : Program N.L := fun _ s => free s

/-- The ground value of an outcome, if any. -/
def Outcome.toNat? : Outcome N.L → Option Nat
  | .value v => v.toNat?
  | _ => none

/-- Counterexample to theorem 5 as stated: the round is exhaustive, its only answer is
the open hole (no ground value), and yet some map evaluates the program to `0`. -/
theorem theorem5_counterexample :
    (searchAt freeProgram 3 10).flags = Flags.none ∧
    (searchAt freeProgram 3 10).answers.map (fun a => a.value.toNat?) = [none] ∧
    Outcome.toNat? (eval [(.prog [], .ctor 0 0)] (freeProgram 3 Supply.root)) = some 0 := by
  decide

/-! ## E′. Theorem E over decision maps is false

Theorem E as briefed quantifies over every decision map `D`. That is false: a map is just
a list, and a list can hold a cyclic binding that no `addBind` would ever produce, under
which `x =:= succ x` holds. The program `let x := free; guard (x =:= succ x); 1` is
searched exhaustively with no answer, yet the cyclic map evaluates it to `1`. Step 2c
(doc/TASK-2c.md, G6) therefore defines `answersRaw` over coherent valuations, under which
`x =:= succ x` has no solution; theorem E is stated and proved in `Completeness.lean`. -/

/-- `let x := free; guard (x =:= succ x); 1`. -/
def cyclicGuard : Program N.L := fun n s =>
  let (s₁, s₂) := Supply.split s
  let x : N.L := free s₁
  ensure.L n (unify s₂ x (.succ x)) (N.L.ofNat 1)

/-- Counterexample to theorem E over arbitrary maps: every round is exhaustive with no
answer, but a cyclic map (`x ↦ succ _`, `arg 0 x ↦ alias x`) evaluates the program to `1`. -/
theorem theoremE_arbitrary_map_counterexample :
    (searchAt cyclicGuard 3 10).flags = Flags.none ∧
    (searchAt cyclicGuard 3 10).answers.length = 0 ∧
    Outcome.toNat? (eval [(.arg 0 (.prog [0]), .alias (.prog [0])), (.prog [0], .ctor 1 1)]
      (cyclicGuard 3 Supply.root)) = some 1 := by
  decide

namespace Reference

/-! ## Why `Built` and `UnifySpec` were removed (step 2c)

Step 2b quantified theorem U over maps built by `addBind` from the empty map. That admits
maps no lifted program builds, because `addBind` accepts bindings in any order: below,
`addBinds` accepts a sequence that decides `arg 0 x` before `x`, aliases `x` to `y` and
then decides `y` as 2. The result says that `x`'s argument is zero while `x = y = 2`, so no
coherent valuation satisfies it, and `wellScoped` rejects it. Theorem U is now stated over
well-scoped maps and bindings (`Unification.lean`). -/

/-- The variables of the example. -/
def exX : ID := .prog [7]
/-- The variables of the example. -/
def exY : ID := .prog [8]

/-- An ill-scoped binding sequence that `addBinds` accepts. -/
def illScopedBinds : Binds :=
  [(.arg 0 exX, .ctor 0 0), (exX, .alias exY), (exY, .ctor 1 1), (.arg 0 exY, .ctor 1 1),
    (.arg 0 (.arg 0 exY), .ctor 0 0)]

/-- `Built` admitted an unsatisfiable map: `addBinds` from the empty map accepts the
sequence, and `wellScoped` rejects the result. -/
theorem built_admits_ill_scoped :
    ∃ D : DecisionMap, DecisionMap.addBinds [] illScopedBinds = some D ∧
      DecisionMap.wellScoped D = false :=
  ⟨_, rfl, by decide⟩

end Reference

/-! ## An instance of completeness

The hypotheses of C1 (`Completeness.lean`) hold for a concrete program, so the theorem is not vacuous there. -/

/-- C1 for `coin`: every value of `coin` under a coherent valuation is an instance of a
reported answer of an exhaustive round. -/
theorem coin_complete (σ : Valuation) (v : Nat) (hc : Coherent σ)
    (hv : N.L.sem σ (coin Supply.root) = .value v) :
    ∃ a ∈ (searchAt (fun _ s => coin s) 0 10).answers, (σ ⊨ a.map) ∧ Instance σ a.value v :=
  searchAt_complete (fun _ s => coin s) 0 10 (coin_good _) (by decide +kernel) σ v hc hv

/-! ## The value of a representative (step S6, R1) -/

/-- **R1, the premise is needed.** For a dead field the value law fails: with `y` aliased to `x` and
`x` decided to zero, the representative of `y.0` is `x.0`, and a coherent valuation satisfying the map
may give the two (phantom) fields different values. -/
theorem canon_value_dead : ∃ (D : DecisionMap) (σ : Valuation) (i : ID),
    D.WellScoped ∧ Coherent σ ∧ (σ ⊨ D) ∧ σ (D.canon i) ≠ σ i := by
  let x : ID := .prog [0]
  let y : ID := .prog [1]
  let D : DecisionMap := [(y, .alias x), (x, .ctor 0 0)]
  let σ : Valuation := fun i => if i = .arg 0 y then .app 1 [] else .app 0 []
  refine ⟨D, σ, .arg 0 y, DecisionMap.wellScoped_sound (by decide), ?_, ?_, ?_⟩
  · intro i t h
    by_cases hi : i = .arg 0 y <;> simp [σ, hi, GTerm.arity] at h
  · intro e he
    simp only [D, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  · have hc : D.canon (.arg 0 y) = .arg 0 x := by decide
    rw [hc]
    simp [σ, x, y]

/-- info: 'KicsLean.canon_value_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms canon_value_dead

end KicsLean
