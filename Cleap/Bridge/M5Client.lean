import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M5Client: a sum of two private numbers (step M5)

doc/TASK-M5.md. Public `lo`, private `a`, `b`, `lo ≤ a`, `lo ≤ b`, returning `a + b`. A value has a
line of preimages, `(t, v - t)`, and no single guard need fail on all of it: a value is excluded by a
cover of the line, each piece failing one guard. Every theorem and reply comes through public commands.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M5Client

/-- **The query**: public `lo`, private `a`, `b`, both at least `lo`, returning `a + b`. -/
@[logic] def sum2 : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(lo ≤ b) &> Cleap.Std.add a b

#logic_graph sum2 public lo
#logic_graph_sound sum2
#logic_graph_covers sum2
#logic_neg_table sum2 rules [guardAtom, letFree, outsideImage, fibreCover]

/-- **H1** (generated): the readable graph. -/
example : ∀ lo v : Nat, Cleap.Bridge.Graph.selGraph sum2.sel sum2.body (.ofNat lo, ())
    (.ofNat v) ↔ ∃ a b : Nat, lo ≤ a ∧ lo ≤ b ∧ v = a + b := sum2.graph_iff

/-- The arithmetic form (by hand, X5): both unknowns eliminated. -/
theorem h1 (lo v : Nat) : Cleap.Bridge.Graph.selGraph sum2.sel sum2.body (.ofNat lo, ())
    (.ofNat v) ↔ lo + lo ≤ v :=
  (sum2.graph_iff lo v).trans
    ⟨fun h => by obtain ⟨a, b, h⟩ := h; omega, fun h => ⟨lo, v - lo, by and_intros <;> omega⟩⟩

/-- The run of the default schedule, and the run with no nodes (budget zero). -/
def full : RunReport sum2.ctx sum2.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def zero : RunReport sum2.ctx sum2.L :=
  ⟨0, Cleap.Bridge.ISchedule.noNodes Cleap.Bridge.defaultSchedule, 0⟩

/-! ## At `lo = 2`: 4 is a result; 0 to 3 are excluded, each by a cover -/

#logic_neg_show sum2.replyAny (Request.any (sum2.input 2)) full
#logic_neg_show sum2.reply (Request.value (sum2.input 2) (.ofNat 0)) full
#logic_neg_show sum2.reply (Request.value (sum2.input 2) (.ofNat 3)) full
#logic_neg_show sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full

/-! ## No budget: the same outcome, the cut shown beside it -/

#logic_neg_show sum2.reply (Request.value (sum2.input 2) (.ofNat 3)) zero

end Cleap.Bridge.M5Client
