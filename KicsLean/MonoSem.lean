import KicsLean.OpenAnswer
import KicsLean.Transport
theorem CleapLibraryModule.KicsLean.MonoSem.runtime : True := trivial

/-!
# KicsLean.MonoSem: values survive refinement (step E1, E1.4; decision K7)

doc/TASK-E1.md. Refinement (`ApproxOrder.le t t'`) only replaces `cut` by more of the term, so
a value that a valuation gives `t` it also gives `t'`. Step R1 needed this to conclude absence
from an exhaustive run with no answers (`Refining.not_answers_of_empty`, REPORT-R1 §2.4) and
passed it as a hypothesis. `MonoSem` makes it a law of the lifted type:

* instances for `N.L` (`N.L.sem_approx`, step R1) and `Bool.L` (`Bool.L.sem_approx`, here);
* `MonoSem.transport`: a type connected to a reference by an order-preserving `toRef` whose
  semantics is the reference's, mapped, inherits it (`Cleap.Meta.Connect` generates the
  instance for every connected type);
* `Refining.not_answers_of_empty'`: absence with no hypothesis about the type beyond the class.
-/

namespace KicsLean

/-- **Values survive refinement.** -/
class MonoSem (α : Type) (β : outParam Type) [ApproxOrder α] [Semantics α β] : Prop where
  sem_mono : ∀ (σ : Valuation) {t t' : α} {v : β}, ApproxOrder.le t t' →
    Semantics.sem σ t = .value v → Semantics.sem σ t' = .value v

theorem Bool.L.sem_approx (σ : Valuation) {t t' : Bool.L} (h : Bool.L.Approx t t') :
    ∀ {v : Bool}, Bool.L.sem σ t = .value v → Bool.L.sem σ t' = .value v := by
  induction h with
  | cut _ => intro v hv; cases hv
  | false => exact id
  | true => exact id
  | choice _ ih =>
    intro v hv
    simp only [Bool.L.sem] at hv ⊢
    split at hv
    · rename_i q _
      exact ih q hv
    · cases hv
  | fail => exact id
  | hole _ => exact id
  | guard _ ih =>
    intro v hv
    simp only [Bool.L.sem] at hv ⊢
    replace hv := Constraint.gate_value_if hv
    split at hv
    · rename_i hc
      rw [Constraint.gate_eq_of_holds hc]
      exact ih hv
    · cases hv

instance : MonoSem N.L Nat := ⟨fun σ _ _ _ h hv => N.L.sem_approx σ h hv⟩

instance : MonoSem Bool.L Bool := ⟨fun σ _ _ _ h hv => Bool.L.sem_approx σ h hv⟩

/-- A type whose order maps into a reference's and whose semantics is the reference's, mapped,
has values that survive refinement. -/
theorem MonoSem.transport {α ρ β β' : Type} [ApproxOrder α] [ApproxOrder ρ] [Semantics α β]
    [Semantics ρ β'] [MonoSem ρ β'] (toR : α → ρ)
    (hmono : ∀ {a b : α}, ApproxOrder.le a b → ApproxOrder.le (toR a) (toR b)) (f : β' → β)
    (hsem : ∀ (σ : Valuation) (t : α), Semantics.sem σ t = (Semantics.sem σ (toR t)).map f) :
    MonoSem α β := by
  refine ⟨fun σ t t' v h hv => ?_⟩
  rw [hsem] at hv ⊢
  obtain ⟨w, hw, rfl⟩ := Transport.Sem.map_eq_value hv
  rw [MonoSem.sem_mono σ (hmono h) hw]
  rfl

variable {α β : Type} [Normalize α] [Semantics α β] [Agrees α β] [Completes α β] [ApproxOrder α]
  [LawfulProbe α]

/-- **Absence** (R1's K4 negative half), with "values survive refinement" from the class: an
exhaustive run of a good program with no answers proves that it has no answer at any fuel. -/
theorem Refining.not_answers_of_empty' [MonoSem α β] (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) (k budget : Nat)
    (hex : (P.search k budget).flags.exhaustive = true)
    (hnil : (P.search k budget).answers = []) (v : β) :
    ¬ answersRaw P.run v :=
  Refining.not_answers_of_empty P hG k budget hex hnil (fun σ _ _ _ h hv => MonoSem.sem_mono σ h hv) v

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.Refining.not_answers_of_empty'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Refining.not_answers_of_empty'

/-- info: 'KicsLean.MonoSem.transport' depends on axioms: [propext] -/
#guard_msgs in #print axioms MonoSem.transport

end KicsLean
