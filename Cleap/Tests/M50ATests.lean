import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Tests.M50ATests: the command with a large private number (step M50A)

doc/trace/M50A.md. The source needs a private number of a million million. No memory could hold it as successors, which the check of a found solution used to build; the
check is in binary now, and the public claim is the source's own.
-/

namespace Cleap.Tests.M50ATests

open Cleap.Std (N)
open Cleap.Bridge.NegTable
open Cleap.Bridge

/-- A number at least 10^12, one at least as large, and twice a number that is at least the input. -/
@[logic] def far : N :=
  let lo : N := free; let a : N := free; let b : N := free; let c : N := free
  atom!(1000000000000 ≤ a) &> atom!(a ≤ b) &> atom!(lo ≤ c) &> Cleap.Std.add c c

#guard_msgs (drop info) in
#logic_graph far public lo
#guard_msgs (drop info) in
#logic_neg_table far rules [guardAtom, letFree, guardsClash]

def full : RunReport far.ctx far.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/--
info: has a result: 4, with a = 1000000000000, b = 1000000000000 and c = 2 (a witness generated from the least numbers that satisfy the guards; checked: a total value derived at the input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show far.replyAny (Request.any (far.input 2)) full
/--
info: has a result: 4, with a = 1000000000000, b = 1000000000000 and c = 2 (checked: every guard holds there, and the result is the requested value)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show far.reply (Request.value (far.input 2) (.ofNat 4)) full
/--
info: unanswered: no rule of the table applies (the checker is exact for the table at this input)
cuts of the round, beside the outcome: budget cut at stage 2
-/
#guard_msgs in
#logic_neg_show far.reply (Request.value (far.input 2) (.ofNat 5)) full

/--
info: 'Cleap.Bridge.ValueAnswer.reachBin_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ValueAnswer.reachBin_eq
/--
info: 'Cleap.Bridge.AnyWitness.valueBin_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms AnyWitness.valueBin_eq

end Cleap.Tests.M50ATests
