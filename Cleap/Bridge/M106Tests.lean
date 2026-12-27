import Cleap.Bridge.M46Tests
import Cleap.Bridge.M106Order

/-!
# Cleap.Bridge.M106Tests: one large divisor before the scan (step M106)

doc/TASK-LEAN-AFTER-928.md M106; doc/reports/REPORT-M106.md. The kernel runs the finder here. `scripts/m106` has the larger measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Row Derivation Rule ceil check derive divide firstLeft firstWrong plus ends div_iff)
open Cleap.Bridge.M46Tests (Shown shown)
open Cleap.Bridge.M56Scale (common)
open Cleap.Bridge.M106Order

namespace Cleap.Bridge.M106Tests

def ask (o : Order) (allowance n : Nat) (s : Guards) : Shown := shown (seek o { divisors := allowance } .nil (query n s)).1
def tried (o : Order) (allowance n : Nat) (s : Guards) : Nat := (seek o { divisors := allowance } .nil (query n s)).2.divisors
def askDivided (allowance n : Nat) (s : Guards) : Shown := shown (findPrimitive scan { divisors := allowance } n (s.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩)).1

/-! ## The order of the divisors -/

/-- The divisors that a sweep of the new facts pays for, as (row, divisor). -/
def order (o : Order) (allowance : Nat) (rs : List Row) : List (Src × Nat) × Option M46Allow.Missed :=
  let facts := rs.zipIdx.map fun (r, i) => (Src.row i, r)
  let e := sweep (fun cs c => cs ++ [((c.1.head?.map (·.2)).getD (.unknown 0), c.2)]) (o.first facts ++ o.rest facts) allow []
  (e.1, e.2.2)
where allow := allowance

/-- **Each divisor once, in three orders.** The rows have the common divisors 4 and 3. -/
theorem orders :
    (order scan 9 [([4, -8], 1), ([3, 6], 0)]).1.map (·.2) = [2, 3, 4, 5, 6, 7, 8, 2, 3] ∧
    (order row 9 [([4, -8], 1), ([3, 6], 0)]).1.map (·.2) = [4, 2, 3, 5, 6, 7, 8, 3, 2] ∧
    (order front 9 [([4, -8], 1), ([3, 6], 0)]).1.map (·.2) = [4, 3, 2, 3, 5, 6, 7, 8, 2] := by decide +kernel

/-- Rows with the common divisor 1, 0 or without coefficients have no first divisor. A row whose largest coefficient is the common divisor has it as its last one
in the scan. -/
theorem edges :
    order front 9 [([2, 3], 1), ([0, 0], 5), ([], 5)] = ([(.row 0, 2), (.row 0, 3)], none) ∧
    order front 9 [([0, -5], 1)] = ([(.row 0, 5), (.row 0, 2), (.row 0, 3), (.row 0, 4)], none) ∧
    order front 0 [([0, -5], 1)] = ([], some ⟨.row 0, 5⟩) ∧ order front 1 [([0, -5], 1)] = ([(.row 0, 5)], some ⟨.row 0, 2⟩) := by decide +kernel

/-! ## `k ≤ d (t - a - b) ≤ d - 1` -/

/-- The unknowns are `t`, `a` and `b`. -/
def family (d k : Nat) : Guards := [([-(d : Int), d, d], k), ([d, -(d : Int), -(d : Int)], 1 - d)]

/-- The first row divided by `d`, and then `d` times it and the second row. -/
def proof (d : Nat) (c : Int) : Derivation := ⟨[⟨.div d (.row 0), ([-1, 1, 1], c)⟩, ⟨.sum [(1, .row 1), (d, .line 0)], ([0, 0, 0], 1 - d + d * c)⟩], .line 1⟩

/-- **The derivation is right for every `d`** above 0 and every `k` above 0. -/
theorem family_proof {d : Nat} (hd : 0 < d) {k : Int} (hk : 0 < k) :
    check 3 [⟨1, [-(d : Int), d, d], k⟩, ⟨2, [d, -(d : Int), -(d : Int)], 1 - d⟩] (proof d (ceil k d)) = none := by
  have h0 : (d : Int) ≠ 0 := by omega
  have e1 : -(d : Int) / d = -1 := by rw [Int.neg_ediv_of_dvd (Int.dvd_refl _), Int.ediv_self h0]
  have e2 : (d : Int) / d = 1 := Int.ediv_self h0
  have m1 : -(d : Int) % d = 0 := Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr (Int.dvd_refl _))
  have m2 : (d : Int) % d = 0 := Int.emod_self
  have l1 : derive 3 (M23Round.find 3 [⟨1, [-(d : Int), d, d], k⟩, ⟨2, [d, -(d : Int), -(d : Int)], 1 - d⟩] (proof d (ceil k d)).lines 0) (.div d (.row 0)) = .ok ([-1, 1, 1], ceil k d) := by
    dsimp only [derive]
    rw [ite_eq_right (by omega)]
    show (match firstLeft d [-(d : Int), d, d] 0 with | some (i, c) => _ | none => Except.ok (divide d ([-(d : Int), d, d], k))) = _
    simp only [firstLeft, m1, m2, ite_true]
    simp only [divide, List.map, e1, e2]
  have hc : 1 ≤ ceil k d := Decidable.byContradiction fun h => by
    have := (div_iff hd 0 k).mpr (by omega)
    rw [Int.mul_zero, Int.zero_add] at this
    omega
  have l2 : derive 3 (M23Round.find 3 [⟨1, [-(d : Int), d, d], k⟩, ⟨2, [d, -(d : Int), -(d : Int)], 1 - d⟩] (proof d (ceil k d)).lines 1) (.sum [(1, .row 1), (d, .line 0)]) =
      .ok ([0, 0, 0], 1 - d + d * ceil k d) := by
    dsimp only [derive, M23Round.total]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    show Except.ok (plus 1 ([d, -(d : Int), -(d : Int)], 1 - d) (plus d ([-1, 1, 1], ceil k d) (List.replicate 3 0, 0))) = _
    simp only [plus, AbsCases.lin2, List.replicate, List.zipWith]
    congr 2
    · congr 1
      · omega
      · congr 1
        · omega
        · congr 1; omega
    · omega
  unfold check
  rw [show firstWrong 3 _ (proof d (ceil k d)).lines 0 (proof d (ceil k d)).lines = none by
    show firstWrong 3 _ _ 0 [_, _] = none
    unfold firstWrong
    rw [M56Scale.wrong_of_derive l1]
    dsimp only
    unfold firstWrong
    rw [M56Scale.wrong_of_derive l2]
    rfl]
  show (ends ([0, 0, 0], 1 - d + d * ceil k d)).map _ = none
  have : (d : Int) * 1 ≤ d * ceil k d := Int.mul_le_mul_of_nonneg_left hc (by omega)
  unfold ends
  rw [show M15Sum.firstNeg [0, 0, 0] 0 = none from rfl]
  dsimp only
  rw [ite_eq_left (by omega)]; rfl

/-- **`k = 0` has a solution and needs no divisor. `k = d` and `d + 1` have none, and need none either. `k = 1` needs `d`**, and with the order `wait` two divisors are
enough, whatever `d` is. Here for 6, a prime, and 10³⁰. -/
theorem family_found (d : Nat) (h : d ∈ [6, 97, 10 ^ 30]) :
    ask wait 0 3 (family d 0) = .point [0, 0, 0] ∧ ask wait 2 3 (family d 1) = .excluded (proof d 1) ∧
    ask wait 0 3 (family d d) ≠ .stopped .closed ∧ (seek wait { divisors := 0 } .nil (query 3 (family d d))).1.excludes = true ∧
    (seek wait { divisors := 0 } .nil (query 3 (family d (d + 1)))).1.excludes = true := by
  rcases h with _ | ⟨_, _ | ⟨_, _ | ⟨_, h⟩⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · cases h

/-- **The scan reaches `d` last.** For the prime 97 it needs 96 divisors, and with one fewer the reply names the one that is missing. For 10³⁰ no allowance that
can be paid is enough. The rows divided first need no simplex step for a bound. -/
theorem family_scan :
    ask scan 95 3 (family 97 1) = .short (.row 0) 97 .closed ∧ ask scan 96 3 (family 97 1) = .excluded (proof 97 1) ∧ ask row 1 3 (family 97 1) = .excluded (proof 97 1) ∧
    ask scan 20 3 (family (10 ^ 30) 1) = .short (.row 0) 22 .closed ∧
    askDivided 2 3 (family (10 ^ 30) 1) = .excluded ⟨[⟨.div (10 ^ 30) (.row 0), ([-1, 1, 1], 1)⟩, ⟨.div (10 ^ 30) (.row 1), ([1, -1, -1], 0)⟩,
      ⟨.sum [(1, .line 1), (1, .line 0)], ([0, 0, 0], 1)⟩], .line 2⟩ := by decide +kernel

/-! ## A lost answer, and where the limit isn't the reason -/

/-- `6a + 8b = 10`. It has no solution, and the useful divisor is 3, after `0 ≤ b` makes 9 of the 8. The common divisor of both rows is 2. -/
def displaced : Guards := [([-6, -8], 10), ([6, 8], -10)]

/-- **A useful divisor that is displaced.** With two divisors the scan tries 2 and 3 on the first row, and excludes. The other orders pay for the 2 of both rows, and their
stop names the 3. With one divisor more they have the scan's derivation. -/
theorem displaced_exclusion :
    ask front 2 2 displaced = .short (.row 0) 3 .closed ∧ ask wait 2 2 displaced = .short (.row 0) 3 .closed ∧
    ask scan 2 2 displaced = .excluded ⟨[⟨.sum [(1, .row 0), (1, .unknown 1)], ([-6, -9], 10)⟩, ⟨.div 3 (.line 0), ([-2, -3], 4)⟩,
      ⟨.sum [(2, .unknown 0), (8, .line 1), (3, .row 1)], ([0, 0], 2)⟩], .line 2⟩ ∧
    ask front 3 2 displaced = ask scan 2 2 displaced ∧ ask wait 3 2 displaced = ask scan 2 2 displaced := by decide +kernel

/-- The same with a solution, one divisor and one unknown less in the second row. -/
theorem displaced_point :
    ask scan 1 2 [([-2, 1], 1), ([0, 2], -8)] = .point [1, 1] ∧ ask front 1 2 [([-2, 1], 1), ([0, 2], -8)] = .short (.row 0) 2 .closed ∧
    ask front 2 2 [([-2, 1], 1), ([0, 2], -8)] = .point [1, 1] := by decide +kernel

/-- **A point that is lost without a limit.** With the first row divided, the finder tries every divisor and still doesn't pass a solution. With the original rows each order
finds one. -/
theorem lost_by_dividing :
    askDivided 1000 2 [([-2, -2], 9), ([3, -1], 0)] = .stopped .closed ∧ ask scan 1 2 [([-2, -2], 9), ([3, -1], 0)] = .point [0, 5] ∧
    ask wait 1 2 [([-2, -2], 9), ([3, -1], 0)] = .point [0, 5] := by decide +kernel

/-- **Each divisor of a fact once.** Step M46 tries the ten divisors of the guards in both rounds. -/
theorem repeated :
    M46Tests.tried 1000 2 M30Tests.unsolvable = 23 ∧ tried scan 1000 2 M30Tests.unsolvable = 14 ∧ ask scan 1000 2 M30Tests.unsolvable = M46Tests.ask 1000 2 M30Tests.unsolvable ∧
    ask scan 14 2 M30Tests.unsolvable = .stopped .closed ∧ ask scan 13 2 M30Tests.unsolvable ≠ .stopped .closed := by decide +kernel

/-! ## Replay on the original rows -/

/-- A derivation about the original term. With its division rounded one too far it is refused, and so it is for the neighbour with a solution. -/
theorem replayed :
    M23Round.checkGuards .nil (query 3 (family 97 1)) (proof 97 1) = none ∧ M23Round.checkGuards .nil (query 3 (family 97 1)) (proof 97 2) ≠ none ∧
    M23Round.checkGuards .nil (query 3 (family 97 0)) (proof 97 1) ≠ none := by decide +kernel

theorem family_excl : Excl .nil (query 3 (family (10 ^ 30) 1)) := seek_excl (o := wait) (lim := { divisors := 2 }) (by decide +kernel)

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M106Order.sweep_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M106Order.sweep_spec
/--
info: 'Cleap.Bridge.M106Order.front_all' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M106Order.front_all
/--
info: 'Cleap.Bridge.M106Order.front' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M106Order.front
/--
info: 'Cleap.Bridge.M106Order.row' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M106Order.row
/--
info: 'Cleap.Bridge.M106Order.Tried.same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M106Order.Tried.same
/--
info: 'Cleap.Bridge.M106Order.find_scan' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M106Order.find_scan
/--
info: 'Cleap.Bridge.M106Order.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M106Order.seek_excl
/--
info: 'Cleap.Bridge.M106Order.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M106Order.seekValue_excl
/--
info: 'Cleap.Bridge.M106Order.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M106Order.seek_result
/--
info: 'Cleap.Bridge.M106Tests.family_proof' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms family_proof
/--
info: 'Cleap.Bridge.M106Tests.displaced_exclusion' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms displaced_exclusion
/--
info: 'Cleap.Bridge.M106Tests.family_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms family_excl

end Cleap.Bridge.M106Tests
