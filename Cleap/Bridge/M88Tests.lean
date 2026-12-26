import Cleap.Bridge.M21Client
import Cleap.Bridge.M88Size

/-!
# Cleap.Bridge.M88Tests: contradictions carried back to the original rows (step M88)

doc/TASK-LEAN-AFTER-811.md M88; doc/reports/REPORT-M88.md. Each case is a system, an order of eliminations, and a derivation for the rows that are left. The kernel works out the chain and the
translation. A row is its coefficients and its constant, `([1, -1], 1)` for `a - t + 1 ≤ 0`.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M53Mixed (run)
open Cleap.Bridge.M70Before (pairs)
open Cleap.Bridge.M88Plan
open Cleap.Bridge.M88Size

namespace Cleap.Bridge.M88Tests

def guards (n : Nat) (s : Guards) : List Con := (system (numIx .nil) 0 (query n s)).2

/-- The rows that the chain leaves. -/
def left (n : Nat) (order : List Nat) (s : Guards) : List Row := (run 100 n order (pairs (guards n s))).out

/-- `D`, which is about those rows, as one for the original rows. -/
def carried (share : Bool) (n : Nat) (order : List Nat) (s : Guards) (D : Derivation) : Derivation := translate share (run 100 n order (pairs (guards n s))).chain D

/-- The verdict on `D` for the last rows. -/
def before (n : Nat) (order : List Nat) (s : Guards) (D : Derivation) : Option Refused :=
  let o := run 100 n order (pairs (guards n s))
  check o.m (M29Range.consOf o.out) D

/-- The verdict on the translated one for the original rows. -/
def after (share : Bool) (n : Nat) (order : List Nat) (s : Guards) (D : Derivation) : Option Refused := check n (guards n s) (carried share n order s D)

/-- One line: the sum of the given multiples, with nothing left on the left. -/
def one (m : Nat) (parts : List (Int × Src)) (k : Int) : Derivation := ⟨[⟨.sum parts, (List.replicate m 0, k)⟩], .line 0⟩

/-! ## A diamond -/

/-- `1 ≤ t`, `t ≤ s`, `s ≤ p`, `s ≤ q`, `p + q ≤ a`, `a ≤ 1`, with the unknowns `a, t, s, p, q`. -/
def diamond : Guards := [([0, -1, 0, 0, 0], 1), ([0, 1, -1, 0, 0], 0), ([0, 0, 1, -1, 0], 0), ([0, 0, 1, 0, -1], 0), ([-1, 0, 0, 1, 1], 0), ([1, 0, 0, 0, 0], -1)]

def diamondEnd : Derivation := one 1 [(1, .row 0), (1, .row 16)] 1

theorem diamond_end : (left 5 [1, 2, 3, 4] diamond)[0]? = some ([1], -1) ∧ (left 5 [1, 2, 3, 4] diamond)[16]? = some ([-1], 2) := by decide +kernel

/-- **The common ancestor `1 ≤ s` has one line**, the first, and `1 ≤ p` and `1 ≤ q` both name it. -/
theorem diamond_shared : carried true 5 [1, 2, 3, 4] diamond diamondEnd =
    ⟨[⟨.sum [(1, .row 0), (1, .row 1)], ([0, 0, -1, 0, 0], 1)⟩,
      ⟨.sum [(1, .line 0), (1, .row 3)], ([0, 0, 0, 0, -1], 1)⟩,
      ⟨.sum [(1, .line 0), (1, .row 2)], ([0, 0, 0, -1, 0], 1)⟩,
      ⟨.sum [(1, .line 2), (1, .row 4)], ([-1, 0, 0, 0, 1], 1)⟩,
      ⟨.sum [(1, .line 1), (1, .line 3)], ([-1, 0, 0, 0, 0], 2)⟩,
      ⟨.sum [(1, .row 5), (1, .line 4)], ([0, 0, 0, 0, 0], 1)⟩], .line 5⟩ := by decide +kernel

/-- With a copy for each use it has two. -/
theorem diamond_copied : (carried false 5 [1, 2, 3, 4] diamond diamondEnd).lines.length = 7 := by decide +kernel

theorem diamond_checked : after true 5 [1, 2, 3, 4] diamond diamondEnd = none ∧ after false 5 [1, 2, 3, 4] diamond diamondEnd = none := by decide +kernel

/-- **So the original term has no total value**, by step M23's own theorem. -/
theorem diamond_excl : Cleap.Bridge.AbsRules.Excl .nil (query 5 diamond) :=
  guards_excl (D := carried true 5 [1, 2, 3, 4] diamond diamondEnd) (by decide +kernel)

/-- **The neighbour with a solution**, `a ≤ 2`: the same last line isn't true any more, and what the translation makes of it is refused as well. -/
theorem diamond_loose : before 5 [1, 2, 3, 4] (diamond.dropLast ++ [([1, 0, 0, 0, 0], -2)]) diamondEnd ≠ none ∧
    after true 5 [1, 2, 3, 4] (diamond.dropLast ++ [([1, 0, 0, 0, 0], -2)]) diamondEnd ≠ none := by decide +kernel

/-! ## Unknowns that vanish -/

/-- `t ≤ 3`, `a ≤ 1`, `2 ≤ a`. Nothing bounds `t` from below but 0. -/
def oneSided : Guards := [([0, 1], -3), ([1, 0], -1), ([-1, 0], 2)]

/-- **No line is added.** The rows have other numbers before the link, and `t` has a zero again. -/
theorem oneSided_back : left 2 [1] oneSided = [([1], -1), ([-1], 2), ([0], -3)] ∧
    carried true 2 [1] oneSided (one 1 [(1, .row 0), (1, .row 1)] 1) = one 2 [(1, .row 1), (1, .row 2)] 1 ∧
    after true 2 [1] oneSided (one 1 [(1, .row 0), (1, .row 1)] 1) = none := by decide +kernel

/-- `t` stands in no guard. -/
def unused : Guards := [([1, 0], -1), ([-1, 0], 2)]

theorem unused_back : carried true 2 [1] unused (one 1 [(1, .row 0), (1, .row 1)] 1) = one 2 [(1, .row 0), (1, .row 1)] 1 ∧
    after true 2 [1] unused (one 1 [(1, .row 0), (1, .row 1)] 1) = none := by decide +kernel

/-- `4 ≤ a + t`, `t ≤ a`, `a ≤ 1`: `t` vanishes in a sum. -/
def between : Guards := [([-1, 1], 0), ([1, 0], -1), ([-1, -1], 4)]

theorem between_back : carried true 2 [1] between (one 1 [(2, .row 0), (1, .row 2)] 2) =
      ⟨[⟨.sum [(1, .row 2), (1, .row 0)], ([-2, 0], 4)⟩, ⟨.sum [(2, .row 1), (1, .line 0)], ([0, 0], 2)⟩], .line 1⟩ ∧
    after true 2 [1] between (one 1 [(2, .row 0), (1, .row 2)] 2) = none := by decide +kernel

/-- **An unknown of the last derivation keeps its meaning.** After `t` is gone, `a` and `b` are unknowns 0 and 1. In the original rows they are 0 and 2. Here `a + t + b + 1 ≤ 0`, with
`t` in no other guard but `1 ≤ t`. -/
def gap : Guards := [([1, 0, 1], 1), ([0, -1, 0], 1)]

theorem gap_back : carried true 3 [1] gap (one 2 [(1, .row 0), (1, .unknown 0), (1, .unknown 1)] 1) = one 3 [(1, .row 0), (1, .unknown 0), (1, .unknown 2)] 1 ∧
    after true 3 [1] gap (one 2 [(1, .row 0), (1, .unknown 0), (1, .unknown 1)] 1) = none := by decide +kernel

/-! ## Exact integer bound tightening -/

/-- `2a + 1 ≤ 2t` and `2t ≤ 2a + 1`. -/
def tight : Guards := [([2, -2], 1), ([-2, 2], -1)]

/-- **After the link the row says `1 ≤ 0`. Before it a division is needed**: `a + 1 ≤ t`. -/
theorem tight_back : left 2 [1] tight = [([-2], -1), ([0], 1)] ∧
    carried true 2 [1] tight (one 1 [(1, .row 1)] 1) =
      ⟨[⟨.div 2 (.row 0), ([1, -1], 1)⟩, ⟨.sum [(2, .line 0), (1, .row 1)], ([0, 0], 1)⟩, ⟨.sum [(1, .line 1)], ([0, 0], 1)⟩], .line 2⟩ ∧
    after true 2 [1] tight (one 1 [(1, .row 1)] 1) = none := by decide +kernel

/-- **The sum without the division** says only `0 ≤ 0`: `a = 0`, `t = 1/2` satisfy both guards. -/
theorem tight_without : check 2 (guards 2 tight) (one 2 [(1, .row 0), (1, .row 1)] 1) ≠ none ∧ check 2 (guards 2 tight) ⟨[⟨.sum [(1, .row 0), (1, .row 1)], ([0, 0], 0)⟩], .line 0⟩ =
    some (.last (.holds 0)) := by decide +kernel

/-! ## Coefficients of the wrong length -/

/-- A guard with one coefficient, in a system of two unknowns. -/
def narrow : List Con := [⟨0, [1], -1⟩, ⟨0, [-1, 0], 2⟩]

/-- **The hypothesis of `translate_check` is needed.** The chain takes the short row as if a zero stood at its end and the derivation for its rows is accepted. But step M23's check refuses
the original row, so it refuses the translation, whose every other part is right. -/
theorem narrow_refused :
    let o := run 100 2 [1] (pairs narrow)
    let D := one 1 [(1, .row 0), (1, .row 1)] 1
    check o.m (M29Range.consOf o.out) D = none ∧ check 2 narrow (translate true o.chain D) = some (.line 0 (.width 0 1)) := by decide +kernel

/-- **A line with too few or too many coefficients** in the last derivation is refused there, and what is made of it is refused. -/
theorem line_refused : before 2 [1] unused (one 2 [(1, .row 0), (1, .row 1)] 1) ≠ none ∧ after true 2 [1] unused (one 2 [(1, .row 0), (1, .row 1)] 1) ≠ none ∧
    before 2 [1] unused (one 0 [(1, .row 0), (1, .row 1)] 1) ≠ none := by decide +kernel

/-- A row that isn't there after the chain gives no line, and the check refuses the result. -/
theorem no_row : before 2 [1] unused (one 1 [(1, .row 0), (1, .row 9)] 1) ≠ none ∧ after true 2 [1] unused (one 1 [(1, .row 0), (1, .row 9)] 1) ≠ none := by decide +kernel

/-! ## The bounds -/

/-- The row `1 ≤ 0` of `tight`, `u` times. -/
def often (u : Nat) : Derivation := one 1 (List.replicate u (1, .row 1)) u

/-- **The number of links alone bounds nothing.** There is one link here. With copies each use adds two lines, which is `by_depth` with equality. With shared rows there are two in all. -/
theorem depth_alone : ((List.range 6).map fun u => (carried false 2 [1] tight (often (u + 1))).lines.length) = [3, 5, 7, 9, 11, 13] ∧
    ((List.range 6).map fun u => (carried true 2 [1] tight (often (u + 1))).lines.length) = [3, 3, 3, 3, 3, 3] ∧
    ((List.range 6).all fun u => (before 2 [1] tight (often (u + 1))).isNone && (after false 2 [1] tight (often (u + 1))).isNone) = true := by decide +kernel

/-- **Step M70's example, now with its lines.** There the derivation was only known to exist (`back_again`). -/
def atMostOne : Guards := [([0, -1, 1], 0), ([-1, 1, 1], 0), ([0, 0, -1], 1), ([1, 0, 0], -1)]

theorem back_again : carried true 3 [2, 1] atMostOne (one 1 [(1, .row 0), (1, .row 6)] 1) =
      ⟨[⟨.sum [(1, .row 2), (1, .row 0)], ([0, -1, 0], 1)⟩, ⟨.sum [(1, .row 2), (1, .row 1)], ([-1, 1, 0], 1)⟩, ⟨.sum [(1, .line 0), (1, .line 1)], ([-1, 0, 0], 2)⟩,
        ⟨.sum [(1, .row 3), (1, .line 2)], ([0, 0, 0], 1)⟩], .line 3⟩ ∧
    after true 3 [2, 1] atMostOne (one 1 [(1, .row 0), (1, .row 6)] 1) = none := by decide +kernel

/-- `9t + 7 ≤ 9a` and `5a + 8 ≤ 10t`: the link multiplies by 10 and by 9. -/
def larger : Guards := [([-9, 9], 7), ([5, -10], 8)]

/-- **The rows of the chain can be larger than the original ones**: 162 here, from 10. `chain_within` allows 2 · 90 · 10. -/
theorem larger_rows : (run 100 2 [1] (pairs (guards 2 larger))).chain.magnitudes = [90] ∧ left 2 [1] larger = [([-90], 70), ([-45], 162)] ∧
    grown 10 (run 100 2 [1] (pairs (guards 2 larger))).chain.magnitudes = 1800 := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M88Plan.translate_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M88Plan.translate_check

/-- info: 'Cleap.Bridge.M88Size.translate_lines' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cleap.Bridge.M88Size.translate_lines

/-- info: 'Cleap.Bridge.M88Size.by_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M88Size.by_depth

/-- info: 'Cleap.Bridge.M88Size.by_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M88Size.by_rows

/-- info: 'Cleap.Bridge.M88Size.shared_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M88Size.shared_le

/-- info: 'Cleap.Bridge.M88Size.translate_numbers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M88Size.translate_numbers

/-- info: 'Cleap.Bridge.M88Size.chain_within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M88Size.chain_within

/-- info: 'Cleap.Bridge.M88Tests.diamond_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M88Tests.diamond_excl

end Cleap.Bridge.M88Tests
