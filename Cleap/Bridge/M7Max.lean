import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M7Max: a maximum, and shared choices, answered end to end (steps M7.3, M7.4)

doc/TASK-M7.md T5 to T7. Every graph and reply comes through public commands.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M7Max

/-- **The maximum** of `a ≤ p` and `b ≤ q`: each side with its own guard. -/
@[logic] def maxF : N :=
  let p : N := free; let q : N := free; let a : N := free; let b : N := free
  atom!(a ≤ p) &> atom!(b ≤ q) &> ((atom!(b ≤ a) &> a) <|> (atom!(a ≤ b) &> b))
#logic_graph maxF public p q
#logic_neg_table maxF rules [guardAtom, letFree, alternatives]

/-- A mutant: the guards of the two sides exchanged (a minimum). -/
@[logic] def exchanged : N :=
  let p : N := free; let q : N := free; let a : N := free; let b : N := free
  atom!(a ≤ p) &> atom!(b ≤ q) &> ((atom!(a ≤ b) &> a) <|> (atom!(b ≤ a) &> b))
#logic_graph exchanged public p q
#logic_neg_table exchanged rules [guardAtom, letFree, alternatives]

/-- A mutant: both guards on both sides, as one list for all alternatives would have it. -/
@[logic] def oneList : N :=
  let p : N := free; let q : N := free; let a : N := free; let b : N := free
  atom!(a ≤ p) &> atom!(b ≤ q) &> atom!(b ≤ a) &> atom!(a ≤ b) &> (a <|> b)
#logic_graph oneList public p q
#logic_neg_table oneList rules [guardAtom, letFree, alternatives]

/-- One choice, read twice: `lo + lo` or `a + a`, never `lo + a`. -/
@[logic] def once : N :=
  let lo : N := free; let c : N := lo <|> N.succ lo
  Cleap.Std.add c c
#logic_graph once public lo
#logic_neg_table once rules [guardAtom, letFree, alternatives]

/-- Two independent choices: the mixed result too. -/
@[logic] def twiceChosen : N :=
  let lo : N := free; let c : N := lo <|> N.succ lo; let d : N := lo <|> N.succ lo
  Cleap.Std.add c d
#logic_graph twiceChosen public lo
#logic_neg_table twiceChosen rules [guardAtom, letFree, alternatives]

/-- The default run of each query. -/
def runM : RunReport maxF.ctx maxF.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runX : RunReport exchanged.ctx exchanged.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runO : RunReport oneList.ctx oneList.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runS : RunReport once.ctx once.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runT : RunReport twiceChosen.ctx twiceChosen.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

#logic_neg_show maxF.reply (Request.value (maxF.input 9 3) (.ofNat 5)) runM
#logic_neg_show maxF.reply (Request.value (maxF.input 3 9) (.ofNat 5)) runM
#logic_neg_show maxF.reply (Request.value (maxF.input 3 3) (.ofNat 5)) runM
#logic_neg_show maxF.replyAny (Request.any (maxF.input 3 3)) runM
#logic_neg_show exchanged.reply (Request.value (exchanged.input 3 9) (.ofNat 5)) runX
#logic_neg_show oneList.reply (Request.value (oneList.input 3 9) (.ofNat 5)) runO
#logic_neg_show once.reply (Request.value (once.input 1) (.ofNat 3)) runS
#logic_neg_show once.reply (Request.value (once.input 1) (.ofNat 4)) runS
#logic_neg_show twiceChosen.reply (Request.value (twiceChosen.input 1) (.ofNat 3)) runT

end Cleap.Bridge.M7Max
