import Cleap.Bridge.AddRefRec
import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.NegTableGen
import Cleap.Std.Add

/-!
# Cleap.Bridge.M7Client: a repeated unknown, and any result under coupled guards (step M7)

doc/TASK-M7.md M7.1, M7.2. Every graph and reply comes through public commands.
-/

open Cleap.Std (N)
open Cleap.Bridge.NegTable

namespace Cleap.Bridge.M7Client

/-! ## One unknown, read twice (M7.1) -/

/-- `a + a`, for `a` from `lo` to `hi`. -/
@[logic] def twice : N :=
  let lo : N := free; let hi : N := free; let a : N := free
  atom!(lo ≤ a) &> atom!(a ≤ hi) &> Cleap.Std.add a a
#logic_graph twice public lo hi
#logic_neg_table twice rules [guardAtom, letFree, valueGuard, outsideImage]

/-- `a + a + 1`. -/
@[logic] def odd : N :=
  let lo : N := free; let a : N := free
  atom!(lo ≤ a) &> N.succ (Cleap.Std.add a a)
#logic_graph odd public lo
#logic_neg_table odd rules [guardAtom, letFree, valueGuard, outsideImage]

/-- `a + a`, beside a second unknown that only the guards read: `lo ≤ b` and `b + b ≤ a`. -/
@[logic] def twiceBeside : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ b) &> atom!(2 * b ≤ a) &> Cleap.Std.add a a
#logic_graph twiceBeside public lo
#logic_neg_table twiceBeside rules [guardAtom, letFree, outsideImage, valueClash]

/-! ## Any result, where a guard relates the unknowns (M7.2) -/

/-- Both unknowns at least `lo`, their sum at most `h`. -/
@[logic] def capped : N :=
  let lo : N := free; let h : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(lo ≤ b) &> atom!(a + b ≤ h) &> Cleap.Std.add a b
#logic_graph capped public lo h
#logic_neg_table capped rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- `p ≤ a`, `q ≤ b` and `a ≤ b`: the lower ends of the two unknowns may break the order. -/
@[logic] def ordered : N :=
  let p : N := free; let q : N := free; let a : N := free; let b : N := free
  atom!(p ≤ a) &> atom!(q ≤ b) &> atom!(a ≤ b) &> Cleap.Std.add a b
#logic_graph ordered public p q
#logic_neg_table ordered rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- `a ≤ b` and `b + 1 ≤ a`: no numbers satisfy both, and raising them never ends. -/
@[logic] def climb : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(a ≤ b) &> atom!(b + 1 ≤ a) &> Cleap.Std.add a b
#logic_graph climb public lo
#logic_neg_table climb rules [guardAtom, letFree, guardsClash]

/-- `2a = 2b + 1`: the same, by parity. -/
@[logic] def parity : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(2 * a = 2 * b + 1) &> Cleap.Std.add a b
#logic_graph parity public lo
#logic_neg_table parity rules [guardAtom, letFree, guardsClash]

/-- `k ≤ a + b`: a guard that pushes up both unknowns has many least solutions, and no least one. -/
@[logic] def together : N :=
  let k : N := free; let a : N := free; let b : N := free
  atom!(k ≤ a + b) &> Cleap.Std.add a b
#logic_graph together public k
#logic_neg_table together rules [guardAtom, letFree, outsideImage, fibreCover, guardsClash]

/-- The default run of each query. -/
def runT : RunReport twice.ctx twice.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runO : RunReport odd.ctx odd.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runB : RunReport twiceBeside.ctx twiceBeside.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runC : RunReport capped.ctx capped.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runR : RunReport ordered.ctx ordered.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runL : RunReport climb.ctx climb.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runP : RunReport parity.ctx parity.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩
def runG : RunReport together.ctx together.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M7Client
