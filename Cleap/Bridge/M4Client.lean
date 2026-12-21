import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M4Client: a result that varies with the public input (step M4)

doc/TASK-M4.md (X6). M3's query with the result `y + lo`: public `lo`, `hi`, private `y`,
`lo ≤ y ≤ hi`. Every theorem and reply comes through public commands. The readable graph comes from
the offset law (X7: U3's shift law at the public `k := lo`), with the image conjunct `lo ≤ v` kept
(X8); existence is readable (X5: `exists_iff`, `endpoint_mem`), and the executable witness, the
result at the lower endpoint of `y`'s interval, is generated from the source's selection law. A value
is excluded with its reason as data (X2, X3): no preimage (below `lo`), or the one preimage
`v - lo` failing a guard.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M4Client

/-- **The query**: public `lo`, `hi`, private `y`, `lo ≤ y ≤ hi`, returning `y + lo`. -/
@[logic] def plusLo : N :=
  let lo : N := free; let hi : N := free; let y : N := free
  atom!(lo ≤ y) &> atom!(y ≤ hi) &> Cleap.Std.add y lo

#logic_graph plusLo public lo hi
#logic_graph_sound plusLo
#logic_graph_covers plusLo
#logic_neg_table plusLo rules [guardAtom, letFree, valueGuard, outsideImage]

/-- **H1** (generated): the readable graph, with the image conjunct (X8). -/
example : ∀ lo hi v : Nat, Cleap.Bridge.Graph.selGraph plusLo.sel plusLo.body
    (.ofNat lo, .ofNat hi, ()) (.ofNat v) ↔ lo ≤ v ∧ lo ≤ v - lo ∧ v - lo ≤ hi := plusLo.graph_iff

/-- **H2** (by hand): the same predicate without subtraction. -/
theorem h2 (lo hi v : Nat) : Cleap.Bridge.Graph.selGraph plusLo.sel plusLo.body
    (.ofNat lo, .ofNat hi, ()) (.ofNat v) ↔ 2 * lo ≤ v ∧ v ≤ hi + lo :=
  (plusLo.graph_iff lo hi v).trans
    ⟨fun h => by and_intros <;> omega, fun h => by and_intros <;> omega⟩

/-- **H3** (generated, X5): a result exists exactly when `lo ≤ hi`; the witness is `2 * lo`. -/
example : ∀ lo hi : Nat, (∃ v : Nat, Cleap.Bridge.Graph.selGraph plusLo.sel plusLo.body
    (.ofNat lo, .ofNat hi, ()) (.ofNat v)) ↔ lo ≤ hi := plusLo.exists_iff
theorem h3_witness (lo hi : Nat) (h : lo ≤ hi) : Cleap.Bridge.Graph.selGraph plusLo.sel plusLo.body
    (.ofNat lo, .ofNat hi, ()) (.ofNat (2 * lo)) := by
  rw [Nat.two_mul]; exact plusLo.endpoint_mem lo hi h

/-- **H4**: coverage and soundness through the public commands, read on numbers. -/
example := plusLo.coversAtRead 2 4 6 (by decide)
example := plusLo.soundAtRead

/-- The run of the default schedule, and the run with no nodes (budget zero). -/
def full : RunReport plusLo.ctx plusLo.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def zero : RunReport plusLo.ctx plusLo.L :=
  ⟨0, Cleap.Bridge.ISchedule.noNodes Cleap.Bridge.defaultSchedule, 0⟩

/-! ## At (2, 4): a result (4); 1 below the image; 2 and 7 excluded at their one preimage -/

def at24 : AnyRequest plusLo.negQuery.body := Request.any (plusLo.input 2 4)
#logic_neg_show plusLo.replyAny at24 full
#logic_neg_show plusLo.reply (Request.value (plusLo.input 2 4) (.ofNat 1)) full
#logic_neg_show plusLo.reply (Request.value (plusLo.input 2 4) (.ofNat 2)) full
#logic_neg_show plusLo.reply (Request.value (plusLo.input 2 4) (.ofNat 7)) full

/-! ## At (4, 2): absence -/

#logic_neg_show plusLo.replyAny (Request.any (plusLo.input 4 2)) full

/-! ## No budget: the same outcomes, the cut shown beside each -/

#logic_neg_show plusLo.replyAny at24 zero
#logic_neg_show plusLo.reply (Request.value (plusLo.input 2 4) (.ofNat 7)) zero

end Cleap.Bridge.M4Client
