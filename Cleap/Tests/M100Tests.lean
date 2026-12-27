import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Bridge.M100Paths
import Cleap.Std.Add

/-!
# Cleap.Tests.M100Tests: clients whose replies name a rule left out, or none (step M100)

doc/reports/REPORT-M100.md. The tables here lack the rules for sums and for parities, so a reply without an answer looks for them. `scripts/m100` measures these clients too.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply
open Cleap.Bridge.M81Shown
open Cleap.Bridge.M100Paths

namespace Cleap.Tests.M100Tests

/-! ## Clients -/

/-- One guard, which no number satisfies where `k` isn't 0. The rule for sums would say so. -/
@[logic] def below : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(a + b + k ≤ b + a) &> a
#logic_graph below public k
#logic_neg_table below rules [guardAtom, letFree]

/-- One guard, which no number satisfies. The rule for parities would say so. -/
@[logic] def unequal : N :=
  let a : N := free; let b : N := free
  atom!(a + a + 1 = b + b) &> a
#logic_graph unequal
#logic_neg_table unequal rules [guardAtom, letFree]

/-- Two guards. There are results, all of them at least `k`. -/
@[logic] def chain2 : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k ≤ b) &> atom!(b ≤ a) &> a
#logic_graph chain2 public k
#logic_neg_table chain2 rules [guardAtom, letFree]

/-- Five guards on four numbers. -/
@[logic] def chain5 : N :=
  let k : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(k ≤ d) &> atom!(d ≤ c) &> atom!(c ≤ b) &> atom!(b ≤ a) &> atom!(a ≤ d + 3) &> a
#logic_graph chain5 public k
#logic_neg_table chain5 rules [guardAtom, letFree]

/-- Eight guards on four numbers, the most that the look at other rules takes. -/
@[logic] def chain8 : N :=
  let k : N := free; let a : N := free; let b : N := free; let c : N := free; let d : N := free
  atom!(k ≤ d) &> atom!(d ≤ c) &> atom!(c ≤ b) &> atom!(b ≤ a) &> atom!(a ≤ d + 3) &> atom!(d ≤ b) &> atom!(c ≤ a) &> atom!(d ≤ a) &> a
#logic_graph chain8 public k
#logic_neg_table chain8 rules [guardAtom, letFree]

def runB : RunReport below.ctx below.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runU : RunReport unequal.ctx unequal.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def run2 : RunReport chain2.ctx chain2.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def run5 : RunReport chain5.ctx chain5.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def run8 : RunReport chain8.ctx chain8.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-! ## A rule left out that is hidden -/

/-- "Is 1 a result at 2?" The rule for sums would answer. -/
noncomputable abbrev sumLeft := below.reply (Request.value (below.input 2) (.ofNat 1)) runB
/-- "Is 1 a result?" The rule for parities would answer. -/
noncomputable abbrev parityLeft := unequal.reply (Request.value unequal.input (.ofNat 1)) runU

theorem sum_named : (valueReply sumLeft).leftOut = some .freeN := by decide +kernel
theorem parity_named : (valueReply parityLeft).leftOut = some .parity := by decide +kernel

/-- **No evidence confirms any record there**, whoever proposes it. Only the equation with the whole reply is left. -/
theorem sum_hidden (r : ValueReply) (w : Evidence) : ¬ ValueConfirmed sumLeft r (.parts w) := value_hidden (by rw [sum_named]; decide) r w
theorem parity_hidden (r : ValueReply) (w : Evidence) : ¬ ValueConfirmed parityLeft r (.parts w) := value_hidden (by rw [parity_named]; decide) r w

/-! ## No rule left out -/

/-- "Is 1 a result at 3?" No rule of the table answers, and none beside it: the guards have solutions, but the results begin at 3. -/
noncomputable abbrev open2 := chain2.reply (Request.value (chain2.input 3) (.ofNat 1)) run2

theorem open2_none : (valueReply open2).leftOut = none := by decide +kernel

/-- **Without a search for evidence** the displayed record is confirmed. -/
theorem open2_run : ValueConfirmed open2 (valueReply open2) (.parts .run) := value_run_iff.mpr ⟨rfl, open2_none⟩

/-- With fractions too: 3 and 3 satisfy the guards. Then this is the same record, whatever it is. -/
theorem open2_fractions : absentOk chain2.negTable.names (Inp.env (chain2.input 3)) chain2.negQuery.body (.fractions [(1, []), (1, []), (1, [3, 3])]) = true := by decide +kernel
theorem open2_one (r : ValueReply) (h : ValueConfirmed open2 r (.parts (.fractions [(1, []), (1, []), (1, [3, 3])]))) : r = valueReply open2 := value_one h open2_run

/-- Fractions that a guard refutes are refused. -/
theorem open2_wrong : absentOk chain2.negTable.names (Inp.env (chain2.input 3)) chain2.negQuery.body (.fractions [(1, []), (1, []), (1, [3, 2])]) = false := by decide +kernel

/-! ## Another true reason -/

/-- The displayed record with another explanation, "the guards have no cycle", which is true as well. -/
noncomputable def otherReason : ValueReply := { valueReply open2 with detail := .cycle [] }

theorem other_true : ValueValid open2 otherReason := of_decide_eq_true (inst := valueDecides _ _) (by decide +kernel)

/-- **It is refused in every way**, with any evidence. -/
theorem other_refused (p : Path) : ¬ ValueConfirmed open2 otherReason p := fun h => absurd h.shown (by decide +kernel)

/-! ## Idle evidence -/

/-- The table here lacks the rule for sums, and two guards aren't too many: fractions matter. With that rule in the table they don't. -/
example : idle chain2.negTable.names (Inp.env (chain2.input 3)) chain2.negQuery.body = false := by decide +kernel
theorem open2_idle (ps : List (Nat × List Nat)) : absentOk [.inl .freeN] (Inp.env (chain2.input 3)) chain2.negQuery.body (.fractions ps) =
    absentOk [.inl .freeN] (Inp.env (chain2.input 3)) chain2.negQuery.body (.fractions []) := idle_same (by decide +kernel) ps []

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M100Paths.value_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms value_one
/-- info: 'Cleap.Bridge.M100Paths.any_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms any_one
/-- info: 'Cleap.Bridge.M100Paths.value_run_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms value_run_iff
/-- info: 'Cleap.Bridge.M100Paths.any_run_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms any_run_iff
/-- info: 'Cleap.Bridge.M100Paths.value_hidden' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms value_hidden
/-- info: 'Cleap.Bridge.M100Paths.any_hidden' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms any_hidden
/-- info: 'Cleap.Bridge.M100Paths.idle_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms idle_same
/-- info: 'Cleap.Tests.M100Tests.other_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms other_refused

end Cleap.Tests.M100Tests
