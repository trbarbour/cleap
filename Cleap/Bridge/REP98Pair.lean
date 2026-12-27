import Cleap.Bridge.REP66Shared
import Cleap.Bridge.REP66Tester

/-!
# Cleap.Bridge.REP98Pair: two known environments cost one order more than one (step REP98)

doc/TASK-LEAN-AFTER-976.md; results in doc/reports/REPORT-REP98.md. A tester knows that the environment is one of two, and it
knows enough orders for each. If the report of one order says which environment it is, then it needs that one order more and
nothing else (`Tester.either`). So two environments never force more than that, whatever coins their fields share.
-/

namespace Cleap.REP66.Tester

variable {Q α : Type}

/-- **Ask `q`, whose report says which case it is, and then the questions for this case.** -/
def either (good left : α → Bool) (q : Q) (X Y : List Q) : Tester Q α :=
  .ask q fun a => if good a then (if left a then inOrder good X else inOrder good Y) else .done false

theorem either_run {good left : α → Bool} {q : Q} {X Y : List Q} {v : Q → α} :
    (either good left q X Y).run v = true ↔ good (v q) = true ∧ ∀ x ∈ (if left (v q) then X else Y), good (v x) = true := by
  show (if good (v q) = true then (if left (v q) = true then inOrder good X else inOrder good Y) else done false).run v = true ↔ _
  by_cases h : good (v q) = true
  · rw [ite_eq_left h]
    by_cases hl : left (v q) = true
    · rw [ite_eq_left hl, ite_eq_left hl, inOrder_run]
      exact ⟨fun hs => ⟨h, hs⟩, fun hs => hs.2⟩
    · rw [ite_eq_right hl, ite_eq_right hl, inOrder_run]
      exact ⟨fun hs => ⟨h, hs⟩, fun hs => hs.2⟩
  · rw [ite_eq_right h]
    exact ⟨nofun, fun hs => (h hs.1).elim⟩

/-- **One question more than the longer list**, for all reports. -/
theorem either_path (good left : α → Bool) (q : Q) (X Y : List Q) (v : Q → α) :
    ((either good left q X Y).path v).length ≤ max X.length Y.length + 1 ∧
      ∀ x ∈ (either good left q X Y).path v, x = q ∨ x ∈ X ∨ x ∈ Y := by
  show (q :: (if good (v q) = true then (if left (v q) = true then inOrder good X else inOrder good Y) else done false).path v).length ≤ _ ∧
    ∀ x ∈ q :: (if good (v q) = true then (if left (v q) = true then inOrder good X else inOrder good Y) else done false).path v, _
  have rest : ((if good (v q) = true then (if left (v q) = true then inOrder good X else inOrder good Y) else done false).path v).length ≤
      max X.length Y.length ∧ ∀ x ∈ (if good (v q) = true then (if left (v q) = true then inOrder good X else inOrder good Y)
        else done false).path v, x ∈ X ∨ x ∈ Y := by
    by_cases h : good (v q) = true
    · rw [ite_eq_left h]
      by_cases hl : left (v q) = true
      · rw [ite_eq_left hl]
        have p := inOrder_path good v X
        exact ⟨Nat.le_trans p.1 (Nat.le_max_left _ _), fun x hx => .inl (p.2 x hx)⟩
      · rw [ite_eq_right hl]
        have p := inOrder_path good v Y
        exact ⟨Nat.le_trans p.1 (Nat.le_max_right _ _), fun x hx => .inr (p.2 x hx)⟩
    · rw [ite_eq_right h]
      exact ⟨Nat.zero_le _, fun _ h => (List.not_mem_nil h).elim⟩
  refine ⟨Nat.succ_le_succ rest.1, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .inl rfl
  · exact .inr (rest.2 x hx)

end Cleap.REP66.Tester
