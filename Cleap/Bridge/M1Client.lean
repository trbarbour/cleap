import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M1Client: one bounded private query, through the public commands (step M1)

doc/TASK-M1.md. The query, a declared rule table and commands; requests are values. Positive side:
the readable graph and both claims (`#logic_graph`, `_sound`, `_covers`). Negative side:
`#logic_neg_table` on the same graph record. The proofs of "4 is excluded at 2" and of "2, 4 are
excluded at 3" are the user's independent refutations, read off `bounded.graph_iff`: the library has
no rule that excludes one value (REPORT-M1).
-/

open Cleap.Std (N)
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M1Client

/-- **The query**: public `x`, private `y`, `x ≤ y ≤ 3`, returning `y`. -/
@[logic] def bounded : N := let x : N := free; let y : N := free; atom!(x ≤ y) &> atom!(y ≤ 3) &> y

#logic_graph bounded public x
#logic_graph_sound bounded
#logic_graph_covers bounded
#logic_neg_table bounded rules [guardAtom, letFree]

example : ∀ x v : Nat, Cleap.Bridge.Graph.selGraph bounded.sel bounded.body (.ofNat x, ()) (.ofNat v)
    ↔ x ≤ v ∧ v ≤ 3 := bounded.graph_iff

/-- A user's refutation, read off the readable graph: at `x`, `v` with `¬ (x ≤ v ∧ v ≤ 3)` is not a
result. -/
theorem not_result (x v : Nat) (h : ¬ (x ≤ v ∧ v ≤ 3)) :
    ¬ Derives (.cons (.ofNat x) .nil) bounded.body (.ofNat v) :=
  fun hd => h ((bounded.graph_iff x v).mp ⟨Total.ofNat v, hd⟩)

/-- A run of the default schedule, and the run with no nodes (budget zero). -/
def full : RunReport bounded.ctx bounded.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def zero : RunReport bounded.ctx bounded.L :=
  ⟨0, Cleap.Bridge.ISchedule.noNodes Cleap.Bridge.defaultSchedule, 0⟩

/-! ## At 2: two answers (2, 3); 4 excluded, independently; no absence -/

example : ∃ n, (Val.ofNat 2 : Val .nat) = .ofNat n ∧ 2 ≤ n ∧ n ≤ 3 := ⟨2, rfl, by decide⟩
example := bounded.coversAtRead 2 2 (by decide)
example := bounded.coversAtRead 2 3 (by decide)
def at2v4 : Request bounded.negQuery.body :=
  .make (.ofNat 2) (.ofNat 4) (direct := some ⟨not_result 2 4 (by decide)⟩)
def at2 : Request bounded.negQuery.body := .make (.ofNat 2) (.ofNat 2)
#logic_neg_show bounded.reply at2v4 full
#logic_neg_show bounded.reply at2 full

/-! ## At 4: absence, certified by the joint contradiction under the private binding -/

def at4 : Request bounded.negQuery.body := .make (.ofNat 4) (.ofNat 4)
#logic_neg_show bounded.reply at4 full
example : (bounded.reply at4 full).outcome.status = .certified (.letFree .guardJoint) .notAsked := by
  decide +kernel

/-! ## At 3: a singleton -/

example (v : Nat) : Cleap.Bridge.Graph.selGraph bounded.sel bounded.body (.ofNat 3, ()) (.ofNat v) ↔ v = 3 :=
  (bounded.graph_iff 3 v).trans ⟨fun h => Nat.le_antisymm h.2 h.1, fun h => h ▸ ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
example := bounded.coversAtRead 3 3 (by decide)
def at3v2 : Request bounded.negQuery.body :=
  .make (.ofNat 3) (.ofNat 2) (direct := some ⟨not_result 3 2 (by decide)⟩)
def at3v4 : Request bounded.negQuery.body :=
  .make (.ofNat 3) (.ofNat 4) (direct := some ⟨not_result 3 4 (by decide)⟩)
#logic_neg_show bounded.reply at3v2 full
#logic_neg_show bounded.reply at3v4 full

/-! ## No budget: the certified absence is unchanged; the cut is shown beside it -/

#logic_neg_show bounded.reply at4 zero
example : (bounded.reply at4 zero).outcome = (bounded.reply at4 full).outcome := rfl

end Cleap.Bridge.M1Client
