import Cleap.Tests.REP95Data

/-!
# Cleap.Tests.REP95Last: the last part of the search in the kernel (step REP95)

doc/TASK-LEAN-AFTER-976.md. From the middle of the longest search to its end.
-/

namespace Cleap.Tests.REP95

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Missing Reuse

/-! It is checked in two parts, so that a second kernel with a fixed limit on its steps can judge it too (step I47). -/

theorem walk_append {t : Reuse.Tree (Nat × List Nat)} {ds r : List Nat} : ∀ {cs st : List Nat}, walk t cs st = some r →
    walk t (cs ++ ds) st = walk t ds r
  | [], _, h => Option.some.inj h ▸ rfl
  | _ :: _, [], h => nomatch h
  | c :: cs, s :: st, h => by
    unfold walk at h
    cases e : t.get c with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h
      cases b : Nat.beq (Nat.land s x.1) 0 with
      | false => simp only [b, Bool.cond_false] at h; cases h
      | true =>
        simp only [b, Bool.cond_true] at h
        rw [List.cons_append, walk, e]
        simp only [b, Bool.cond_true]
        exact walk_append h

/-- Where the second half is divided. -/
def quarter : Nat := 6261

/-- The states there, as a term. -/
elab "late%" : term => do
  return Lean.toExpr ((walk (S₆.rows 11) ((hard.drop half).take quarter) middle).getD [])

/-- The states that are left there. -/
def late : List Nat := late%

theorem third_quarter : walk (S₆.rows 11) ((hard.drop half).take quarter) middle = some late := by decide +kernel

theorem last_quarter : walk (S₆.rows 11) ((hard.drop half).drop quarter) late = some [] := by decide +kernel

theorem second_half : walk (S₆.rows 11) (hard.drop half) middle = some [] := by
  have h := walk_append (ds := (hard.drop half).drop quarter) third_quarter
  rw [List.take_append_drop] at h
  exact h.trans last_quarter

end Cleap.Tests.REP95
