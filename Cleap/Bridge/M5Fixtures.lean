import Cleap.Bridge.M5Client

/-!
# Cleap.Bridge.M5Fixtures: programs and data of step M5's tests that M6's and M7's tests share

Moved out of `Cleap.Bridge.M5Tests` in step I14.3, with their names, so that those tests don't wait
for M5's (E6).
-/

open Cleap.Std (N)
open Cleap.Source (Val Total Derives Tm Var Env Ctx Ty linVal)
open Cleap.Bridge.Graph (selGraph)
open Cleap.Bridge.NegTable
open Cleap.Bridge.ValRule (reason outcomeReason Reason ReasonKind OutWhy AtomAt PieceAt ValCert)
open Cleap.Bridge.SumFibre
open Cleap.Bridge.M5Client

namespace Cleap.Bridge.M5Tests

/-- The two pieces of a value below `lo + lo` and not below `lo`: `0` to `lo - 1`, where the first
guard fails, and `v - lo + 1` to `v`, where the second does. -/
def pieces : List Piece :=
  [⟨⟨0, [], 0⟩, ⟨0, [(1, 0)], -1⟩, 1⟩, ⟨⟨1, [(-1, 0)], 1⟩, ⟨1, [], 0⟩, 2⟩]

/-- The input as an environment. -/
def ρ1 (lo : Nat) : Env [.nat] := .cons (.ofNat lo) .nil

/-- The body under the two binders: `lo ≤ a`, `lo ≤ b`, then `a + b` (`b` 0, `a` 1, `lo` 2). -/
def body2 : Tm (Two [.nat]) .nat :=
  .guard (.atom .le [(1, .there (.there .here)), (-1, .there .here)] 0)
    (.guard (.atom .le [(1, .there (.there .here)), (-1, .here)] 0)
      (Tm.add (.var (.there .here)) (.var .here)))

theorem body2_eq : sum2.negQuery.body = .let_ .free (.let_ .free body2) := rfl

/-- The line `t` from 0 to `v`, `(t, v - t)`. -/
def line2 : Fibre := sumFibre (restEnd (Γ := [.nat]) [] 0)

/-- The fibre at a value: `t` from 0 to `v`, `a = t`, `b = v - t`. -/
theorem fib2 (lo v : Nat) :
    fibre? (ρ1 lo) body2 (.ofNat v) = .line line2 := by
  have h : ¬ ((v : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg v)
  simp [line2, fibre?, body2, Tm.add, afterLead, sumView?, aff, linVal, PairSound.num?_ofNat, h]

/-- The guards along the fibre: `lo - t ≤ 0` and `t + lo - v ≤ 0`. -/
def gs2 : List (Option Along) := [some ⟨.le, -1, ⟨0, [(1, 0)], 0⟩⟩, some ⟨.le, 1, ⟨-1, [(1, 0)], 0⟩⟩]

theorem alongs2 (lo : Nat) : alongs line2 (ρ1 lo) body2 = gs2 := by
  have h : linVal (ρ1 lo) [(1, .here)] = some (1 * (lo : Int) + 0) := by
    simp only [linVal, ρ1, Env.get, PairSound.num?_ofNat]
  show [along line2 (ρ1 lo) _, along line2 (ρ1 lo) _] = gs2
  simp only [along, aff, h]
  rfl

/-- The same with upper bounds: `a ≤ hi`, `b ≤ hi`. -/
@[logic] def sum2U : N :=
  let lo : N := free; let hi : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(a ≤ hi) &> atom!(lo ≤ b) &> atom!(b ≤ hi) &> Cleap.Std.add a b

#guard_msgs (drop info) in
#logic_graph sum2U public lo hi
#guard_msgs (drop info) in
#logic_neg_table sum2U rules [guardAtom, freeN, outsideImage, fibreCover]

def fullU : RunReport sum2U.ctx sum2U.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

/-- `a + a`: not a sum that reads each unknown once. Since step M7 the value is read: it fixes `a`. -/
@[logic] def dbl : N :=
  let lo : N := free; let a : N := free; let b : N := free
  atom!(lo ≤ a) &> atom!(lo ≤ b) &> Cleap.Std.add a a

#guard_msgs (drop info) in #logic_graph dbl public lo
#guard_msgs (drop info) in #logic_neg_table dbl rules [guardAtom, letFree, outsideImage, fibreCover]

def fullD : RunReport dbl.ctx dbl.L := ⟨0, Cleap.Bridge.defaultSchedule, 2⟩

end Cleap.Bridge.M5Tests
