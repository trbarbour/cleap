import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M6Client: a request for a value answered either way (step M6)

doc/TASK-M6.md. Sums of two private numbers whose guards relate the two: a coupled upper bound, an
order, an equation with coefficients. Every requested value is answered, with a member (the two
unknowns) or with an exclusion. Every graph and reply comes through public commands.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M6Client

/-- **A coupled guard** (M6.2): both unknowns at least `lo`, their sum at most `h`. -/
@[logic] def capped : N :=
  let lo : N := free; let h : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(lo ≤ b) &> atom!(a + b ≤ h) &> Cleap.Std.add a b
#logic_graph capped public lo h
#logic_neg_table capped rules [guardAtom, letFree, outsideImage, fibreCover]

/-- **An order** (M6.3): `lo ≤ a ≤ b`; the guard has coefficient 2 along the line. -/
@[logic] def upTo : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(a ≤ b) &> Cleap.Std.add a b
#logic_graph upTo public lo
#logic_neg_table upTo rules [guardAtom, letFree, outsideImage, fibreCover]

/-- The other order, with an upper bound only. -/
@[logic] def downTo : N :=
  let hi : N := free; let a : N := free; let b : N := free
  atom!(a ≤ hi) &> atom!(b ≤ a) &> Cleap.Std.add a b
#logic_graph downTo public hi
#logic_neg_table downTo rules [guardAtom, letFree, outsideImage, fibreCover]

/-- An equation with coefficients: `2a + 3b = k`. -/
@[logic] def coins : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(2 * a + 3 * b = k) &> Cleap.Std.add a b
#logic_graph coins public k
#logic_neg_table coins rules [guardAtom, letFree, outsideImage, fibreCover]

/-- An equation no two numbers satisfy: an even number is not an odd one. -/
@[logic] def parity : N :=
  let hi : N := free; let a : N := free; let b : N := free
  atom!(a ≤ hi) &> atom!(2 * a = 2 * b + 1) &> Cleap.Std.add a b
#logic_graph parity public hi
#logic_neg_table parity rules [guardAtom, letFree, outsideImage, fibreCover]

/-- The default run of each query. -/
def runC : RunReport capped.ctx capped.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runU : RunReport upTo.ctx upTo.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runD : RunReport downTo.ctx downTo.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runK : RunReport coins.ctx coins.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runP : RunReport parity.ctx parity.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-! ## 5 = 2 + 3 within the cap; excluded by the cap alone; the only point -/

#logic_neg_show capped.reply (Request.value (capped.input 2 5) (.ofNat 5)) runC
#logic_neg_show capped.reply (Request.value (capped.input 2 4) (.ofNat 5)) runC
#logic_neg_show capped.reply (Request.value (capped.input 2 4) (.ofNat 4)) runC

/-! ## Coefficients along the line -/

#logic_neg_show upTo.reply (Request.value (upTo.input 2) (.ofNat 5)) runU
#logic_neg_show upTo.reply (Request.value (upTo.input 2) (.ofNat 3)) runU
#logic_neg_show downTo.reply (Request.value (downTo.input 10) (.ofNat 3)) runD
#logic_neg_show coins.reply (Request.value (coins.input 12) (.ofNat 5)) runK
#logic_neg_show coins.reply (Request.value (coins.input 12) (.ofNat 7)) runK
#logic_neg_show parity.reply (Request.value (parity.input 10) (.ofNat 3)) runP

end Cleap.Bridge.M6Client
