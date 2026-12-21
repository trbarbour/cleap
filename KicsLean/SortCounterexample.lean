import KicsLean.WellScoped
theorem CleapLibraryModule.KicsLean.SortCounterexample.runtime : True := trivial

/-!
# KicsLean.SortCounterexample: a well-scoped map with no model at two types (step R1, X1–X3)

doc/TASK-R1.md, R1.0; doc/REVIEW-24-36.md §2; doc/DESIGN.md, D28 (traces to L14, L17).

`WellScoped` (G8) and the untyped decision map say nothing about type codes. The map
`D = [(i, alias j)]`, with `i = prog [0]` and `j = prog [1]`, is well-scoped and is what
`addBind` builds from the empty map (**X1**). Probing `i` at the number type and `j` at the
pair type both resolve to the same open hole `j` (**X2**). But a valuation satisfying `D` gives
`i` and `j` the same ground term, and no ground term decodes both as a number and as a pair of
numbers (**X3**). So the instance argument of steps 2c–3i ("every reported answer has a ground
instance", `searchAt_has_instance`), which builds a model from per-type default witnesses, has
no model to build for an answer that reads `i` as a number and `j` as a pair.

**This is the gap D28 closes** (type-compatible states, step R2). It is not a search bug:
nothing here shows that the search builds this map from a well-typed program. The proved
theorems of steps 2c–3i are about single-type maps (`N.L`, `Bool.L` and types transported to
them), where the gap cannot arise. X1–X3 are pinned so that R2 changes their status (for
example by proving that the map is not type-compatible) rather than deleting them.
-/

namespace KicsLean.SortCounterexample

/-- The number variable. -/
def i : ID := .prog [0]

/-- The pair variable. -/
def j : ID := .prog [1]

/-- The cross-type alias. -/
def D : DecisionMap := [(i, .alias j)]

/-- **X1.** `D` is well-scoped (by the checker, `wellScoped_sound`), and `addBind` builds it
from the empty map. -/
theorem x1 : D.WellScoped ∧ DecisionMap.addBind [] (i, .alias j) = some D :=
  ⟨DecisionMap.wellScoped_sound (by decide), by decide⟩

/-- **X2.** Probing `i` as a number and `j` as a pair of numbers both give the open hole `j`:
the runtime map is untyped, so the alias is accepted at either reading. -/
theorem x2 :
    N.L.probe D (.hole i) = .value (.hole j) ∧
    Pair.L.probe (α := N.L) (β := N.L) D (.hole j) = .value (.hole j) :=
  ⟨rfl, rfl⟩

/-- **X3.** No ground term decodes both as a number and as a pair of numbers. -/
theorem x3 (g : GTerm) :
    ¬ ((N.L.decode g).isSome = true ∧
      (Pair.L.decode (α := N.L) (β := N.L) g).isSome = true) := by
  rintro ⟨hn, hp⟩
  match g, hn, hp with
  | .app 0 [], _, hp => simp [Pair.L.decode] at hp
  | .app 1 [_], _, hp => simp [Pair.L.decode] at hp

/-- X3 read against `D`: no valuation satisfying `D` decodes `i` as a number and `j` as a
pair, coherent or not. Every `σ ⊨ D` sends `i` and `j` to the same term. -/
theorem no_model (σ : Valuation) (hs : σ ⊨ D) :
    ¬ ((N.L.decode (σ i)).isSome = true ∧
      (Pair.L.decode (α := N.L) (β := N.L) (σ j)).isSome = true) := by
  have h : σ i = σ j := by
    have := hs (i, .alias j) (List.mem_singleton.mpr rfl)
    simpa [Decision.holds] using this
  rw [h]
  exact x3 (σ j)

/-- info: 'KicsLean.SortCounterexample.x1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms x1

/-- info: 'KicsLean.SortCounterexample.x2' does not depend on any axioms -/
#guard_msgs in #print axioms x2

/-- info: 'KicsLean.SortCounterexample.x3' depends on axioms: [propext] -/
#guard_msgs in #print axioms x3

/-- info: 'KicsLean.SortCounterexample.no_model' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_model

end KicsLean.SortCounterexample
