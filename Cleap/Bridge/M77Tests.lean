import Cleap.Bridge.M77Cut

/-!
# Cleap.Bridge.M77Tests: the numbers of a division and of a cut (step M77)

doc/TASK-LEAN-AFTER-754.md M77; doc/reports/REPORT-M77.md. The kernel runs everything here.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M46Allow (cut largest)
open Cleap.Bridge.M57Bits (len longest)
open Cleap.Bridge.M77Width
open Cleap.Bridge.M77Cut

namespace Cleap.Bridge.M77Tests

/-! ## The constant -/

/-- A constant and a divisor, with the result and both lengths. -/
def shown (p : Int × Nat) : Int × Nat × Nat := (ceil p.1 p.2, len p.1, len (ceil p.1 p.2))

/-- **Odd constants**: 7 becomes 4 and keeps its three digits, -7 becomes -3. 5 becomes 3. -/
theorem odd : [(7, 2), (-7, 2), (5, 2), (-5, 2), (9, 3), (-9, 3)].map shown =
    [(4, 3, 3), (-3, 3, 2), (3, 3, 2), (-2, 3, 2), (3, 4, 2), (-3, 4, 2)] := by decide +kernel

/-- **A divisor larger than the constant**: 1 or 0 is left, by the sign. **Zero stays zero**, without digits. With 1 nothing changes. -/
theorem larger : [(1, 5), (-1, 5), (4, 2 ^ 100), (-4, 2 ^ 100), (0, 3), (7, 1), (-7, 1)].map shown =
    [(1, 1, 1), (0, 1, 0), (1, 3, 1), (0, 3, 0), (0, 0, 0), (7, 3, 3), (-7, 3, 3)] := by decide +kernel

/-- **`ceil_shorter` needs its condition**: a constant of 1s only keeps its length, for 2 as divisor, and 1 does for each. -/
theorem ones : [(1, 2), (3, 2), (15, 2), (2 ^ 64 - 1, 2), (1, 9)].map (fun p => (shown p).2) = [(1, 1), (2, 2), (4, 4), (64, 64), (1, 1)] := by decide +kernel

/-- Any other constant gets shorter. This one has 65 digits. -/
theorem even_one : len (ceil (2 ^ 64) 2) < 65 := ceil_shorter (Nat.le_refl 2) (by decide) (by decide +kernel)

/-! ## A row -/

def rows (rs : List Row) : List Con := rs.map fun r => ⟨0, r.1, r.2⟩

def look (n : Nat) (rs : List Row) : Src → Except Why Row := find n (rows rs) [] 0

/-- What a rule gives, in a type whose equality can be decided: the row and its width, or the reason. -/
def gives (n : Nat) (rs : List Row) (how : Rule) : Sum (Row × Nat) Why := match derive n (look n rs) how with
  | .ok r => .inl (r, width r)
  | .error w => .inr w

/-- **An exact division**: `6a - 4b + 7 ≤ 0`. The longest number has three digits before, among all that are made, and after. -/
theorem exact : gives 2 [([6, -4], 7)] (.div 2 (.row 0)) = .inl (([3, -2], 4), 3) ∧ width ([6, -4], 7) = 3 ∧ longest (made 2 ([6, -4], 7)) = 3 := by
  decide +kernel

/-- **A row of zeros** takes every divisor. Its numbers don't grow, but the divisor is as long as one likes, so `divisor_len` needs a coefficient. -/
theorem zero_row : gives 2 [([0, 0], 3)] (.div (2 ^ 100) (.row 0)) = .inl (([0, 0], 1), 1) ∧ longest (made (2 ^ 100) ([0, 0], 3)) = 2 ∧
    len ((2 ^ 100 : Nat) : Int) = 101 := by decide +kernel

/-- The row without any unknown, too. -/
theorem no_unknown : gives 0 [([], -5)] (.div 7 (.row 0)) = .inl (([], 0), 0) := by decide +kernel

/-! ## Coefficients with a remainder -/

/-- **They are refused.** The test has made a remainder of ten digits from a row whose longest number has one, so `made_len` needs its condition. -/
theorem refused : gives 1 [([-1], 1)] (.div 1000 (.row 0)) = .inr (.remainder 0 (-1)) ∧ width ([-1], 1) = 1 ∧ longest (made 1000 ([-1], 1)) = 10 := by
  decide +kernel

/-- **Dividing anyway gives short numbers and another row.** `3a - 4 ≤ 0` doesn't hold at 2, and `a - 2 ≤ 0` does. The condition is about the meaning, not the length. -/
theorem other_row : divide 2 ([3], -4) = ([1], -2) ∧ width (divide 2 ([3], -4)) ≤ width ([3], -4) ∧ Holds 1 [2] ([1], -2) ∧ ¬ Holds 1 [2] ([3], -4) :=
  ⟨by decide +kernel, divide_width 2 _, by unfold Holds; decide, by unfold Holds; decide⟩

/-! ## A cut, which takes the remainders off first -/

/-- The sum of a cut and then its division, worked out by step M23's rules. -/
def both (r : Row) (d : Nat) : Sum (Row × Nat) Why × Option (Sum (Row × Nat) Why) :=
  let s := gives r.1.length [r] (.sum (cut (.row 0) r d).1)
  (s, match s with
    | .inl (t, _) => some (gives r.1.length [t] (.div d (.row 0)))
    | .inr _ => none)

/-- **The sum is longer than the fact**: -3 becomes -4, three digits instead of two. The row that comes out has two again. -/
theorem longer : width ([-3, 3], 1) = 2 ∧ both ([-3, 3], 1) 2 = (.inl (([-4, 2], 1), 3), some (.inl (([-2, 1], 1), 2))) := by decide +kernel

/-- **So a limit of 64 digits on the facts isn't one on the sums**, but 65 is. -/
theorem limit : width ([1 - 2 ^ 64], 0) = 64 ∧ width (summed 2 ([1 - 2 ^ 64], 0)) = 65 := by decide +kernel

/-- Positive coefficients only get smaller, and a negative one often keeps its length: from -5 with 3 to -6. -/
theorem same : both ([7, -5], 7) 3 = (.inl (([6, -6], 7), 3), some (.inl (([2, -2], 3), 2))) ∧ width ([7, -5], 7) = 3 := by decide +kernel

/-- **The bound of one digit needs the finder's range of divisors.** With 1000, which it wouldn't try, -1 becomes -1000. The row that comes out is short all the same. -/
theorem far : both ([-1], 0) 1000 = (.inl (([-1000], 0), 10), some (.inl (([-1], 0), 1))) ∧ largest ([-1], 0) = 1 := by decide +kernel

/-! ## A client: a whole derivation -/

/-- `2b ≤ s`, `0 ≤ a`, `7 ≤ 2a + 2b + s` and `2a + s ≤ 7`. -/
def evenRows : List Con := rows [([0, 2, -1], 0), ([-1, 0, 0], 0), ([-2, -2, -1], 7), ([2, 0, 1], -7)]

/-- A sum and its division: from `2a + 2b ≤ 7` follows `a + b ≤ 3`. -/
def short : Derivation := ⟨[⟨.sum [(1, .row 3), (1, .row 0)], ([2, 2, 0], -7)⟩, ⟨.div 2 (.line 0), ([1, 1, 0], -3)⟩], .line 1⟩

theorem short_lines : firstWrong 3 evenRows short.lines 0 short.lines = none := by decide +kernel

/-- **Every line has at most three digits.** Only the rows and the one sum are measured. -/
theorem short_width (i : Nat) (l : Line) (h : short.lines[i]? = some l) : width l.says ≤ 3 := by
  refine lines_width (gs := evenRows) (by decide) (by decide +kernel) (fun l hl ps e => ?_) short_lines (i + 1) i l (Nat.lt_succ_self i) h
  rcases List.mem_cons.mp hl with rfl | hl
  · decide +kernel
  · rcases List.mem_cons.mp hl with rfl | hl
    · cases e
    · cases hl

/-- **A long sum isn't caught by looking at the divided line.** That one has one digit, and the sum before it 101. So the sums do need their look. -/
theorem long_sum :
    let gs := rows [([2 ^ 100], 0)]
    let ls : List Line := [⟨.sum [(1, .row 0)], ([2 ^ 100], 0)⟩, ⟨.div (2 ^ 100) (.line 0), ([1], 0)⟩]
    firstWrong 1 gs ls 0 ls = none ∧ ls.map (width ·.says) = [101, 1] := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M77Width.divide_width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M77Width.divide_width

/-- info: 'Cleap.Bridge.M77Width.ceil_shorter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M77Width.ceil_shorter

/-- info: 'Cleap.Bridge.M77Width.made_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M77Width.made_len

/-- info: 'Cleap.Bridge.M77Width.divisor_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M77Width.divisor_len

/-- info: 'Cleap.Bridge.M77Width.lines_width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M77Width.lines_width

/-- info: 'Cleap.Bridge.M77Cut.cut_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M77Cut.cut_sum

/-- info: 'Cleap.Bridge.M77Cut.cut_width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M77Cut.cut_width

/-- info: 'Cleap.Bridge.M77Cut.cut_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M77Cut.cut_fits

/-- info: 'Cleap.Bridge.M77Cut.sum_width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M77Cut.sum_width

/-- info: 'Cleap.Bridge.M77Tests.short_width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M77Tests.short_width

end Cleap.Bridge.M77Tests
