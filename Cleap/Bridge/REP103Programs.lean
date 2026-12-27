import Cleap.Bridge.REP87Programs
import Cleap.Bridge.REP103Shared

/-!
# Cleap.Bridge.REP103Programs: the two kinds of environments of REP103Shared, for programs (step REP103)

Brief REP103 of the work packages after #976 (#1017); doc/DESIGN.md D24, D33, Q22. No condition here is about
the pieces.

* `Once₂`: `x₂` needs at most one choice from the start. `Even₂`: runs of `x₂` with the same value leave equally many
  ways to read `x₁`. A kernel computation decides either one.
* **`once_env`, `even_env`**: then the nine tests give `y` and `2y` in one environment, wherever the pieces toss.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open KicsLean Uses
open Tr

variable {d : Tm [] Duo} {e e' : Part}

/-- What holds of all leaves can be computed. -/
instance decAll {β : Type} (p : β → Prop) [DecidablePred p] : ∀ t : Tr β, Decidable (∀ x, t.Mem x → p x)
  | .leaf y => decidable_of_iff (p y) ⟨fun h x hx => by cases hx; exact h, fun h => h y rfl⟩
  | .node _ l r => have := decAll p l; have := decAll p r
    decidable_of_iff ((∀ x, l.Mem x → p x) ∧ ∀ x, r.Mem x → p x)
      ⟨fun h x hx => hx.elim (h.1 x) (h.2 x), fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩⟩

/-- The tree of all runs of `x₂` from the start, with the places of the choices. -/
abbrev second₂ (d : Tm [] Duo) : Tr (Bool × State) := (fields d (placeOf d)).ask true empty

/-- **`x₂` needs at most one choice from the start.** -/
def Once₂ (d : Tm [] Duo) : Prop := (second₂ d).size ≤ 2
instance : Decidable (Once₂ d) := inferInstanceAs (Decidable (_ ≤ _))

/-- **Runs of `x₂` with the same value leave equally many ways to read `x₁`.** -/
def Even₂ (d : Tm [] Duo) : Prop := ∀ t, (second₂ d).Mem t → ∀ t', (second₂ d).Mem t' → t.1 = t'.1 →
  ((fields d (placeOf d)).ask false t.2).size = ((fields d (placeOf d)).ask false t'.2).size
instance : Decidable (Even₂ d) := inferInstanceAs (Decidable (∀ _, _ → ∀ _, _ → _ → _))

/-- What step REP80 leaves is the case that `x₂` waits at the start and never after a run of `x₁`. -/
theorem leaves_or {S : Type} (W : World S) (s : S) : Leaves W s ∨ Late W s := by
  by_cases k : Knows W true s
  · exact .inl (.inl k)
  · exact (all_or (fun t => Knows W true t.2) (W.ask false s)).elim (fun h => .inr ⟨k, h⟩) fun h => .inl (.inr h)

/-- **In one environment nine tests give `y` and `2y` if it is `Wide`**, or in step REP80's case. -/
theorem wide_env (hw : Wide (fields d (placeOf d)) empty)
    (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  env_of (fun _ _ _ _ all => (leaves_or _ _).elim (fun l => nine_give l all) fun l => nine_wide l hw all) h

theorem once_env (o : Once₂ d) (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  wide_env (wide_once o) h

theorem even_env (o : Even₂ d) (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  wide_env (wide_even fun t t' ht ht' => o t ht t' ht') h

end Cleap.Trace.Obs.FieldsEnv.Nine
