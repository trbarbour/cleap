import Cleap.Bridge.M30Tests
import Cleap.Bridge.M66Find

/-!
# Cleap.Bridge.M66Tests: the length of the numbers in a sum, estimated first (step M66)

doc/TASK-LEAN-AFTER-726.md M66; doc/reports/REPORT-M66.md. The kernel runs everything here. `scripts/m66` has the larger measurement.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Row Rule Line Derivation Why Refused check)
open Cleap.Bridge.M30Bound (Stop Reply)
open Cleap.Bridge.M30Tests (e669 solvable unsolvable)
open Cleap.Bridge.M66Width
open Cleap.Bridge.M66Find

namespace Cleap.Bridge.M66Tests

/-! ## The estimate -/

def rows (rs : List Row) : List Con := rs.map fun r => ⟨0, r.1, r.2⟩

def look (n : Nat) (rs : List Row) : Src → Except Why Row := M23Round.find n (rows rs) [] 0

/-- The estimate, the longest number that is made, and the longest one in the sum, for rows taken with these multipliers. -/
def sizes (n : Nat) (rs : List Row) (ms : List Int) : Option (Nat × Nat × Nat) :=
  let parts := ms.zipIdx.map fun (m, i) => (m, Src.row i)
  let most := fun (xs : List Int) => xs.foldl (fun w x => max w (size x.natAbs)) 0
  match loads n (look n rs) parts, M23Round.total n (look n rs) parts with
  | .ok l, .ok r => some (l.bits, most (formed n (look n rs) parts), most (r.2 :: r.1))
  | _, _ => none

/-- **Zero**: no part, the multiplier 0, and a row of zeros need no bit. -/
theorem zeros : sizes 1 [] [] = some (0, 0, 0) ∧ sizes 1 [([10 ^ 30], 10 ^ 40)] [0] = some (0, 0, 0) ∧ sizes 2 [([0, 0], 0)] [10 ^ 30] = some (0, 0, 0) := by
  decide +kernel

/-- **Cancellation**: the sum is `2 ≤ 0` with a power in front, or even `0`, and the products on the way are long. The estimate sees them. -/
theorem cancels :
    sizes 1 [([3], 1), ([-3], 1)] [2 ^ 40, 2 ^ 40] = some (42, 42, 42) ∧ sizes 1 [([3], 1), ([-3], -1)] [2 ^ 40, 2 ^ 40] = some (42, 42, 0) := by decide +kernel

/-- A power of two, and the factor 1, cost no extra bit. For `9 · 7` the estimate is one too large, and for three equal parts too. -/
theorem close :
    sizes 1 [([1], 1)] [2 ^ 100] = some (101, 101, 101) ∧ sizes 1 [([1], 5)] [1] = some (3, 3, 3) ∧ sizes 1 [([7], 1)] [9] = some (7, 6, 6) ∧
    sizes 1 [([1], 0), ([1], 0), ([1], 0)] [1, 1, 1] = some (3, 2, 2) := by decide +kernel

/-- The two signs count apart. With all three parts of one sign the estimate would be 3. -/
theorem signs : sizes 1 [([1], 0), ([-1], 0), ([1], 0)] [1, 1, 1] = some (2, 1, 1) := by decide +kernel

/-- A sum under a limit, in a type whose equality can be decided. -/
inductive Tried where
  | row (r : Row)
  | fault (why : Why)
  | wide (bits : Nat)
  deriving DecidableEq

def tried (limit n : Nat) (rs : List Row) (parts : List (Int × Src)) : Tried := match sumWithin limit n (look n rs) parts with
  | .made (.ok r) => .row r
  | .made (.error w) => .fault w
  | .wide b => .wide b

/-- **The exact cutoff.** With the estimate as the limit the sum is made, and with one bit less it isn't. -/
theorem cutoff :
    tried 42 1 [([3], 1), ([-3], 1)] [(2 ^ 40, .row 0), (2 ^ 40, .row 1)] = .row ([0], 2 ^ 41) ∧
    tried 41 1 [([3], 1), ([-3], 1)] [(2 ^ 40, .row 0), (2 ^ 40, .row 1)] = .wide 42 := by decide +kernel

/-- **One huge multiplier**, of ten thousand bits: refused by its length. (The kernel takes a step for each bit to find it, compiled code doesn't.) -/
theorem huge : tried 64 1 [([1], 1), ([-1], 1)] [(1, .row 1), (((2 ^ 10000 : Nat) : Int), .row 0)] = .wide 10002 := by decide +kernel

/-- A fault of the sum is reported as step M23 does, with every limit. -/
theorem faults :
    tried 0 1 [([1], 1)] [(2 ^ 1000, .row 0), (-1, .row 0)] = .fault (.negative (-1)) ∧
    tried 0 1 [([1], 1)] [(2 ^ 1000, .row 0), (1, .row 7)] = .fault (.noRow 7) := by decide +kernel

/-! ## A supplied derivation -/

/-- `a ≤ b` and `b + 1 ≤ a`, added up with the same multiplier. -/
def supplied (m : Int) : Derivation := ⟨[⟨.sum [(m, .row 0), (m, .row 1)], ([0, 0], m)⟩], .line 0⟩

def clashing : List Con := rows [([1, -1], 0), ([-1, 1], 1)]

/-- **A refusal is no verdict.** The derivation is right, and with a limit of 64 bits the check says only that a sum was too wide. A wrong one gets the same words. -/
theorem no_verdict :
    checkWithin 64 2 clashing (supplied (2 ^ 1000)) = .wide 1001 ∧ checkWithin 1001 2 clashing (supplied (2 ^ 1000)) = .made none ∧
    checkWithin 64 2 (rows [([1, -1], 0), ([-1, 1], -1)]) (supplied (2 ^ 1000)) = .wide 1001 ∧
    checkWithin 1001 2 (rows [([1, -1], 0), ([-1, 1], -1)]) (supplied (2 ^ 1000)) = .made (some (.line 0 (.differs ([0, 0], -2 ^ 1000)))) := by decide +kernel

/-- **A long numerator that is divided to a short row.** The line that is left is `a - b + 1 ≤ 0`, but the sum before it has a thousand bits. A limit on the lines
would have let it pass, and the limit here refuses it. -/
theorem numerator :
    let D : Derivation := ⟨[⟨.sum [(2 ^ 1000, .row 0)], ([2 ^ 1000, -2 ^ 1000], 2 ^ 1000)⟩, ⟨.div (2 ^ 1000) (.line 0), ([1, -1], 1)⟩,
      ⟨.sum [(1, .line 1), (1, .row 1)], ([0, 0], 1)⟩], .line 2⟩
    checkWithin 64 2 (rows [([1, -1], 1), ([-1, 1], 0)]) D = .wide 1001 ∧ checkWithin 1001 2 (rows [([1, -1], 1), ([-1, 1], 0)]) D = .made none := by decide +kernel

/-! ## The finder -/

/-- What a test reads off a reply. -/
inductive Shown where
  | excluded (D : Derivation)
  | point (y : List Nat)
  | stopped (why : Stop)
  | short (fact : Src) (divisor : Nat) (why : Stop)
  | wide (first : Wide) (missed : Option Nat) (why : Option Stop)
  deriving DecidableEq

def shown {n : Nat} {gs : List Con} : Found n gs → Shown
  | .replied (.excluded D _) => .excluded D
  | .replied (.point y ..) => .point y
  | .replied (.stopped w) => .stopped w
  | .short m w => .short m.fact m.divisor w
  | .wide w m why => .wide w (m.map (·.divisor)) why

def ask (bits n : Nat) (s : Guards) : Shown := shown (seek { bits } .nil (query n s)).1

/-- **The guards of `E:669` need two bits**, and then the answer is that of the open finder. With one bit the reply names the sum that wasn't made. -/
theorem e669_found : ask 2 3 e669 = ask 64 3 e669 ∧ (seek { bits := 2 } .nil (query 3 e669)).1.excludes = true ∧
    ask 1 3 e669 = .wide ⟨.bound 0, 2⟩ none (some .closed) := by decide +kernel

/-- As an instance of `find_same`: the reply is step M46's own, with its evidence. -/
theorem e669_same : (seek {} .nil (query 3 e669)).1 = .replied (M30Bound.seek {} .nil (query 3 e669)).1 := by
  have h := congrArg Prod.fst (find_same (lim := {}) (n := (system (SumFibre.numIx .nil) 0 (query 3 e669)).1)
    (gs := (system (SumFibre.numIx .nil) 0 (query 3 e669)).2) (by decide +kernel))
  rw [M46Allow.find_enough (by decide +kernel)] at h
  exact h

/-- **A stop says "no new fact" only if no sum was refused.** `solvable` has a solution that the finder doesn't find. `unsolvable` has none, and gets the same kind of
reply, so a refused sum says nothing about either. -/
theorem reasons :
    ask 4 3 solvable = .stopped .closed ∧ ask 3 3 solvable = .wide ⟨.cut 2, 4⟩ none (some .closed) ∧
    ask 6 2 unsolvable = .stopped .closed ∧ ask 5 2 unsolvable = .wide ⟨.bound 1, 6⟩ none (some .closed) ∧
    (∃ v, Total v ∧ Derives .nil (query 3 solvable) v) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, M30Tests.stops.2.2.1⟩

/-- `a ≤ b` times `c`, and `b + 1 ≤ a` times `d`. -/
def apart (c d : Int) : Guards := [([c, -c], 0), ([-d, d], d)]

/-- **The last sum of a derivation can be the one that is refused.** The table has the contradiction, but nothing was proved. -/
theorem last_sum :
    ask 8 2 (apart 16 17) = .wide ⟨.clash, 9⟩ none none ∧ (seek { bits := 9 } .nil (query 2 (apart 16 17))).1.excludes = true := by decide +kernel

/-- **A guard that can't hold by itself** still goes through a last sum, of that one fact. So its constant is under the limit too: `2¹⁰⁰ ≤ 0` has 101 bits. -/
theorem one_fact :
    ask 101 1 [([0], (2 ^ 100 : Nat))] = .excluded ⟨[⟨.sum [(1, .row 0)], ([0], (2 ^ 100 : Nat))⟩], .line 0⟩ ∧
    ask 100 1 [([0], (2 ^ 100 : Nat))] = .wide ⟨.clash, 101⟩ none none := by decide +kernel

/-- **The three limits are apart**, on `2a ≤ 2b + 1` and `2b + 1 ≤ 2a`: a divisor was missed, a sum was refused, both, and no step was left. -/
theorem three_limits :
    let two : Guards := [([2, -2], -1), ([-2, 2], 1)]
    let with3 := fun (divisors bits pivots : Nat) => shown (seek { divisors, bits, pivots } .nil (query 2 two)).1
    with3 0 64 9 = .short (.row 0) 2 .closed ∧ with3 9 0 9 = .wide ⟨.clash, 2⟩ none none ∧ with3 1 1 9 = .wide ⟨.clash, 2⟩ (some 2) none ∧
    with3 9 0 0 = .stopped .pivots := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M66Width.formed_size' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Width.formed_size
/--
info: 'Cleap.Bridge.M66Width.loads_error' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Width.loads_error
/--
info: 'Cleap.Bridge.M66Width.width_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Width.width_le
/--
info: 'Cleap.Bridge.M66Width.sumWithin_made' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Width.sumWithin_made
/--
info: 'Cleap.Bridge.M66Width.sumWithin_wide' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Width.sumWithin_wide
/--
info: 'Cleap.Bridge.M66Width.checkWithin_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Width.checkWithin_sound
/--
info: 'Cleap.Bridge.M66Find.sum_width' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Find.sum_width
/--
info: 'Cleap.Bridge.M66Find.add_width' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Find.add_width
/--
info: 'Cleap.Bridge.M66Find.find_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Find.find_same
/--
info: 'Cleap.Bridge.M66Find.find_more' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Find.find_more
/--
info: 'Cleap.Bridge.M66Find.find_wide' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Find.find_wide
/--
info: 'Cleap.Bridge.M66Find.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Find.seek_excl
/--
info: 'Cleap.Bridge.M66Find.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Find.seekValue_excl
/--
info: 'Cleap.Bridge.M66Find.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M66Find.seek_result
/--
info: 'Cleap.Bridge.M66Tests.e669_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms e669_same
/--
info: 'Cleap.Bridge.M66Tests.no_verdict' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms no_verdict

end Cleap.Bridge.M66Tests
