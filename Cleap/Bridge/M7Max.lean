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

/-- **A maximum of three**: each side with two guards. -/
@[logic] def max3 : N :=
  let p : N := free; let q : N := free; let r : N := free
  let a : N := free; let b : N := free; let c : N := free
  atom!(a ≤ p) &> atom!(b ≤ q) &> atom!(c ≤ r) &>
    ((atom!(b ≤ a) &> atom!(c ≤ a) &> a) <|> ((atom!(a ≤ b) &> atom!(c ≤ b) &> b) <|>
      (atom!(a ≤ c) &> atom!(b ≤ c) &> c)))
#logic_graph max3 public p q r
#logic_neg_table max3 rules [guardAtom, letFree, alternatives]

/-- The default run of each query. -/
def runM : RunReport maxF.ctx maxF.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runX : RunReport exchanged.ctx exchanged.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runO : RunReport oneList.ctx oneList.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runS : RunReport once.ctx once.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def run3 : RunReport max3.ctx max3.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runT : RunReport twiceChosen.ctx twiceChosen.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M7Max
