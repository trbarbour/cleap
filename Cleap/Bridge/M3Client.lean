import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M3Client: a result that isn't the private variable (step M3)

doc/TASK-M3.md (N1). M2's query with one change: the result is `y + 1`. Two queries, a declared rule
table and commands; requests are values. The readable graph comes from step U3's shift law, with
the lower bound `1 ≤ v`; the witness is generated from the source's selection law (step R4.4); a
value is excluded by the image of the result (0, `outsideImage`) or by a guard failing at its one
preimage (above `hi + 1`, `valueGuard`). Where the private binder stands decides nothing (`shifted'`).
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M3Client

/-- **The query**: public `lo`, `hi`, private `y`, `lo ≤ y ≤ hi`, returning `y + 1`. -/
@[logic] def shifted : N :=
  let lo : N := free; let hi : N := free; let y : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> N.succ y
/-- The same, the private binder written between the public ones. -/
@[logic] def shifted' : N :=
  let lo : N := free; let y : N := free; let hi : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> N.succ y

#logic_graph shifted public lo hi
#logic_graph_sound shifted
#logic_graph_covers shifted
#logic_neg_table shifted rules [guardAtom, letFree, valueGuard, outsideImage]
#logic_graph shifted' public lo hi
#logic_neg_table shifted' rules [guardAtom, letFree, valueGuard, outsideImage]

example : ∀ lo hi v : Nat, Cleap.Bridge.Graph.selGraph shifted.sel shifted.body
    (.ofNat lo, .ofNat hi, ()) (.ofNat v) ↔ 1 ≤ v ∧ lo ≤ v - 1 ∧ v - 1 ≤ hi := shifted.graph_iff

/-- The run of the default schedule, and the run with no nodes (budget zero). -/
def full : RunReport shifted.ctx shifted.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def zero : RunReport shifted.ctx shifted.L :=
  ⟨0, Cleap.Bridge.ISchedule.noNodes Cleap.Bridge.defaultSchedule, 0⟩

/-! ## At (0, 3): a result (1); 0 outside the image, though the shifted bounds accept it -/

def at03 : AnyRequest shifted.negQuery.body := Request.any (shifted.input 0 3)
def at03v0 : Request shifted.negQuery.body := Request.value (shifted.input 0 3) (.ofNat 0)
#logic_neg_show shifted.replyAny at03 full
#logic_neg_show shifted.reply at03v0 full

/-! ## At (1, 3): a result (2); 2, 3, 4 covered; 5 excluded at its preimage 4 by `y ≤ hi` -/

example := shifted.coversAtRead 1 3 4 (by decide)
def at13 : AnyRequest shifted.negQuery.body := Request.any (shifted.input 1 3)
def at13v5 : Request shifted.negQuery.body := Request.value (shifted.input 1 3) (.ofNat 5)
#logic_neg_show shifted.replyAny at13 full
#logic_neg_show shifted.reply at13v5 full

/-! ## At (3, 1): absence, once; a value request answered through the conversion -/

def at31 : AnyRequest shifted.negQuery.body := Request.any (shifted.input 3 1)
def at31v2 : Request shifted.negQuery.body := Request.value (shifted.input 3 1) (.ofNat 2)
#logic_neg_show shifted.replyAny at31 full
example : ((shifted.replyAny at31 full).toValue at31v2 rfl).map (·.outcome.status) =
    some (.certified (.inl (.letFree .guardJoint)) .notAsked) := by decide +kernel

/-! ## No budget: the same outcomes, the cut shown beside each -/

#logic_neg_show shifted.replyAny at13 zero
#logic_neg_show shifted.reply at03v0 zero
example : (shifted.replyAny at31 zero).outcome = (shifted.replyAny at31 full).outcome := rfl

/-! ## The private binder between the public ones: the same graph, the same replies -/

example : shifted'.body = shifted.body := rfl

end Cleap.Bridge.M3Client
