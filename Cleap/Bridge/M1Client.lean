import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M1Client: one bounded private query, through the public commands (steps M1, R3)

doc/TASK-M1.md, doc/TASK-R3.md (acceptance criterion 1). The query, a declared rule table and
commands; requests are values, and each says which question it asks (step R3): `Request.any x`, is
there any result at `x`; `Request.value x v`, is `v` a result at `x`. Positive side: the readable
graph and both claims (`#logic_graph`, `_sound`, `_covers`), and a witness read off
`bounded.graph_iff`. Negative side: `#logic_neg_table` on the same graph record, with the value
guard (step R3.3) excluding one value: no request carries a dummy output or a hand refutation.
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
#logic_neg_table bounded rules [guardAtom, letFree, valueGuard]

example : ∀ x v : Nat, Cleap.Bridge.Graph.selGraph bounded.sel bounded.body (.ofNat x, ()) (.ofNat v)
    ↔ x ≤ v ∧ v ≤ 3 := bounded.graph_iff

/-- **A witness at `x`** (step R3, Q6): `x` itself where `x ≤ 3`, through the readable graph. -/
def witness? (x : Nat) : Option (Witness bounded.negQuery.body (.ofNat x)) :=
  if h : x ≤ 3 then some ⟨.ofNat x, Total.ofNat x, ((bounded.graph_iff x x).mpr ⟨Nat.le_refl x, h⟩).2⟩
  else none

/-- **A2 for `bounded`**: there is a result at `x` exactly when `x ≤ 3`. -/
theorem exists_iff (x : Nat) : (∃ v, Total v ∧ Derives (.cons (.ofNat x) .nil) bounded.body v) ↔ x ≤ 3 :=
  ⟨fun ⟨v, hv, hd⟩ => by
    obtain ⟨n, rfl⟩ := hv.exists_ofNat
    exact Nat.le_trans ((bounded.graph_iff x n).mp ⟨hv, hd⟩).1 ((bounded.graph_iff x n).mp ⟨hv, hd⟩).2,
   fun h => ⟨.ofNat x, Total.ofNat x, ((bounded.graph_iff x x).mpr ⟨Nat.le_refl x, h⟩).2⟩⟩

/-- A run of the default schedule, and the run with no nodes (budget zero). -/
def full : RunReport bounded.ctx bounded.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def zero : RunReport bounded.ctx bounded.L :=
  ⟨0, Cleap.Bridge.ISchedule.noNodes Cleap.Bridge.defaultSchedule, 0⟩

/-! ## At 2: a result (2); 4 excluded by the value guard -/

example := bounded.coversAtRead 2 2 (by decide)
example := bounded.coversAtRead 2 3 (by decide)
def at2 : AnyRequest bounded.negQuery.body := Request.any (.ofNat 2) (witness? 2)
def at2v4 : Request bounded.negQuery.body := Request.value (.ofNat 2) (.ofNat 4)
#logic_neg_show bounded.replyAny at2 full
#logic_neg_show bounded.reply at2v4 full

/-! ## At 4: absence, certified by the joint contradiction under the private binding -/

def at4 : AnyRequest bounded.negQuery.body := Request.any (.ofNat 4) (witness? 4)
#logic_neg_show bounded.replyAny at4 full
example : (bounded.replyAny at4 full).outcome.status = .absent (.inl (.letFree .guardJoint)) := by
  decide +kernel

/-! ## At 3: a singleton; 2 and 4 excluded by the value guard -/

example (v : Nat) : Cleap.Bridge.Graph.selGraph bounded.sel bounded.body (.ofNat 3, ()) (.ofNat v) ↔ v = 3 :=
  (bounded.graph_iff 3 v).trans ⟨fun h => Nat.le_antisymm h.2 h.1, fun h => h ▸ ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
example := bounded.coversAtRead 3 3 (by decide)
def at3v2 : Request bounded.negQuery.body := Request.value (.ofNat 3) (.ofNat 2)
def at3v4 : Request bounded.negQuery.body := Request.value (.ofNat 3) (.ofNat 4)
#logic_neg_show bounded.reply at3v2 full
#logic_neg_show bounded.reply at3v4 full

/-! ## No budget: the certified absence is unchanged; the cut is shown beside it -/

#logic_neg_show bounded.replyAny at4 zero
example : (bounded.replyAny at4 zero).outcome = (bounded.replyAny at4 full).outcome := rfl

end Cleap.Bridge.M1Client
