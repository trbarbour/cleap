import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M2Client: two public endpoints and a private witness (step M2)

doc/TASK-M2.md (N1). Two queries, a declared rule table and commands; requests are values. The
negative side reads the graph record built from the selection (`q.input lo hi` names the public
context's input in source order). Where the private binder stands decides nothing (`between'`).
-/

open Cleap.Std (N)
open Cleap.Source (Val Total Derives)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M2Client

/-- **The query**: public `lo`, `hi`, private `y`, `lo ≤ y ≤ hi`, returning `y`. -/
@[logic] def between : N :=
  let lo : N := free; let hi : N := free; let y : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> y
/-- The same, the private binder written between the public ones. -/
@[logic] def between' : N :=
  let lo : N := free; let y : N := free; let hi : N := free; atom!(lo ≤ y) &> atom!(y ≤ hi) &> y

#logic_graph between public lo hi
#logic_graph_sound between
#logic_graph_covers between
#logic_neg_table between rules [guardAtom, letFree, valueGuard]
#logic_graph between' public lo hi
#logic_neg_table between' rules [guardAtom, letFree, valueGuard]

example : ∀ lo hi v : Nat, Cleap.Bridge.Graph.selGraph between.sel between.body
    (.ofNat lo, .ofNat hi, ()) (.ofNat v) ↔ lo ≤ v ∧ v ≤ hi := between.graph_iff

/-- **A witness at `(lo, hi)`** (N3): `lo` where `lo ≤ hi`, through the readable graph. -/
def witness? (lo hi : Nat) : Option (Witness between.negQuery.body (between.input lo hi)) :=
  if h : lo ≤ hi then
    some ⟨.ofNat lo, Total.ofNat lo, ((between.graph_iff lo hi lo).mpr ⟨Nat.le_refl lo, h⟩).2⟩
  else none

/-- The run of the default schedule, and the run with no nodes (budget zero). -/
def full : RunReport between.ctx between.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def zero : RunReport between.ctx between.L :=
  ⟨0, Cleap.Bridge.ISchedule.noNodes Cleap.Bridge.defaultSchedule, 0⟩

/-! ## At (1, 3): a result (1); 1, 2, 3 covered; 0 and 4 excluded by the value guard -/

example := between.coversAtRead 1 3 2 (by decide)
def at13 : AnyRequest between.negQuery.body := Request.any (between.input 1 3) (witness? 1 3)
def at13v0 : Request between.negQuery.body := Request.value (between.input 1 3) (.ofNat 0)
def at13v4 : Request between.negQuery.body := Request.value (between.input 1 3) (.ofNat 4)
#logic_neg_show between.replyAny at13 full
#logic_neg_show between.reply at13v0 full
#logic_neg_show between.reply at13v4 full

/-! ## At (2, 2): a singleton; 1 and 3 excluded -/

example := between.coversAtRead 2 2 2 (by decide)
def at22 : AnyRequest between.negQuery.body := Request.any (between.input 2 2) (witness? 2 2)
def at22v1 : Request between.negQuery.body := Request.value (between.input 2 2) (.ofNat 1)
def at22v3 : Request between.negQuery.body := Request.value (between.input 2 2) (.ofNat 3)
#logic_neg_show between.replyAny at22 full
#logic_neg_show between.reply at22v1 full
#logic_neg_show between.reply at22v3 full

/-! ## At (3, 1): absence, certified by the joint contradiction under the private binding -/

def at31 : AnyRequest between.negQuery.body := Request.any (between.input 3 1) (witness? 3 1)
def at31v2 : Request between.negQuery.body := Request.value (between.input 3 1) (.ofNat 2)
#logic_neg_show between.replyAny at31 full
example : ((between.replyAny at31 full).toValue at31v2 rfl).map (·.outcome.status) =
    some (.certified (.inl (.letFree .guardJoint)) .notAsked) := by decide +kernel

/-! ## No budget: the absence and the witness unchanged; the cut shown beside each -/

#logic_neg_show between.replyAny at31 zero
#logic_neg_show between.replyAny at13 zero
example : (between.replyAny at31 zero).outcome = (between.replyAny at31 full).outcome := rfl

/-! ## The private binder between the public ones: the same graph, the same replies -/

example : between'.body = between.body := rfl
example : (between'.replyAny (Request.any (between'.input 3 1)) ⟨0, Cleap.Bridge.defaultSchedule, 2⟩).outcome.status
    = (between.replyAny at31 full).outcome.status := by decide +kernel

end Cleap.Bridge.M2Client
