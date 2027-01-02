import Cleap.Bridge.REP194Places
import Cleap.Bridge.REP195Orders
import Cleap.Tests.REP217Check

/-!
# Cleap.Tests.REP217Names: names for the fields of class F (step REP217)

doc/trace/REP217.md; results in doc/reports/REPORT-REP217.md. The four lists can have any orders. **`names_ok`**: if two faces are as step
REP194 says, new names make `p` the list `0 1 2`, and `r`, `q` and `s` are in `placed 3 4`, `thirds` and `fourth`. The kernel goes through all
orders.
-/

namespace Cleap.Tests.REP217

open Cleap.Trace.Obs.FieldsEnv
open Absent (Word pos)
open Orders (orders)

set_option Elab.async false
set_option maxRecDepth 100000

/-- The orders of `q`. It has one field of `p`. -/
def thirds : List Word := [0, 1, 2].flatMap fun x => orders [x, 3, 4, 5]

/-- The fields of `p`, `r`, `q` and `s`. -/
def fields : List Word := [[0, 1, 2], [0, 1, 2, 3, 4], [0, 3, 4, 5], [0, 1, 2, 5, 6]]

/-- New names, so that `p` is `0 1 2`, and the other two fields of `r` are `3` and `4` in their order. -/
def name (p r : Word) (x : Nat) : Nat := pos x (p ++ r.filter (fun x => !decide (x ∈ p)) ++ [5, 6])

/-- Whether the lists with these names are among the choices, if the faces with `r` and with `s` are as step REP194 says. -/
def namesOk (ps : List Word) : Bool := (fun qs => ps.all fun p => (orders [0, 1, 2, 3, 4]).all fun r => !Two.placed p r || (fun f =>
    decide (p.map f = [0, 1, 2]) && (decide (∀ x ∈ List.range 7, f x < 7 ∧ ∀ y ∈ List.range 7, f x = f y → x = y) &&
    ((placed 3 4).any (Absent.same (r.map f)) && ((orders [0, 3, 4, 5]).all fun q => qs.any (Absent.same (q.map f))) &&
      (orders [0, 1, 2, 5, 6]).all fun s => !Two.placed p s || fourth.any (Absent.same (s.map f))))) (name p r)) thirds

theorem names_ok₁ : namesOk [[0, 1, 2], [0, 2, 1], [1, 0, 2]] = true := by decide +kernel
theorem names_ok₂ : namesOk [[1, 2, 0], [2, 0, 1], [2, 1, 0]] = true := by decide +kernel

/-- **With these names the lists are among the choices.** -/
theorem names_ok : ∀ p ∈ orders [0, 1, 2], namesOk [p] = true := fun p hp => by
  have h := (by decide : ∀ p ∈ orders [0, 1, 2], p ∈ [[0, 1, 2], [0, 2, 1], [1, 0, 2]] ∨ p ∈ [[1, 2, 0], [2, 0, 1], [2, 1, 0]]) p hp
  exact h.elim (fun h => List.all_eq_true.mpr fun _ m => List.mem_singleton.mp m ▸ List.all_eq_true.mp names_ok₁ p h)
    fun h => List.all_eq_true.mpr fun _ m => List.mem_singleton.mp m ▸ List.all_eq_true.mp names_ok₂ p h

/-- What the orders are. -/
theorem orders_are : (∀ p ∈ orders [0, 1, 2], p.Nodup ∧ p.length = 3 ∧ ∀ x ∈ p, x ∈ [0, 1, 2]) ∧
    (∀ r ∈ orders [0, 1, 2, 3, 4], (r.Nodup ∧ r.length = 5) ∧ 3 ∈ r ∧ 5 ∉ r ∧ ∀ x ∈ r, x ∈ without 5 (List.range 7)) ∧
    (∀ q ∈ orders [0, 3, 4, 5], 3 ∈ q ∧ 5 ∈ q ∧ ∀ x ∈ q, x ∈ List.range 7) ∧
    ∀ s ∈ orders [0, 1, 2, 5, 6], (s.Nodup ∧ s.length = 5) ∧ 3 ∉ s ∧ 5 ∈ s ∧ ∀ x ∈ s, x ∈ without 3 (List.range 7) := by decide +kernel

end Cleap.Tests.REP217
