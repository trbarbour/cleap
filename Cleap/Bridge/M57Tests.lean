import Cleap.Bridge.M30Tests
import Cleap.Bridge.M57Bits

/-!
# Cleap.Bridge.M57Tests: the limit on the numbers of a simplex step (step M57)

doc/TASK-LEAN-AFTER-692.md M57; doc/reports/REPORT-M57.md. The kernel runs the bound, the checked step and the finder here. `scripts/m57` has the larger
measurement.
-/

open Cleap.Source (Tm Val Total Derives)
open Cleap.Bridge.AbsRules (Excl)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src)
open Cleap.Bridge.M30Bound (Tab Eqn Reply Work Limits)
open Cleap.Bridge.M57Bits

namespace Cleap.Bridge.M57Tests

/-! ## One step -/

def big : Int := 2 ^ 40

/-- Two equal equations with large numbers. -/
def equal : Tab := ⟨1, [.unknown 0, .unknown 1], [⟨.row 0, [big, big], big⟩, ⟨.row 1, [big, big], big⟩]⟩
def equalRow : Eqn := ⟨.row 0, [big, big], big⟩

/-- **A cancellation.** The products have 81 digits, all differences are 0, and the new table has no number longer than 41. A look at the result
would show nothing. The bound is 83, so it is also as loose as `need_tight` allows. -/
theorem cancels :
    (Op.pivot equal equalRow 0).need = 83 ∧ longest (Op.pivot equal equalRow 0).touched = 81 ∧ Tab.size (equal.pivot equalRow 0) = 41 ∧
    ((equal.pivot equalRow 0).eqns.map fun r => (r.entries, r.const)) = [([1, big], big), ([-big, 0], 0)] := by decide +kernel

def halt? {α : Type} : Run Unit α → Option Halt
  | .error (h, _) => some h
  | .ok _ => none

/-- **Both sides of the cutoff**, for one step. -/
theorem step_cutoff :
    halt? ((Gauge.plain 83).pivot equal equalRow 0 ()) = none ∧ halt? ((Gauge.plain 82).pivot equal equalRow 0 ()) = some (.long 83) := by decide +kernel

/-- An equation that has 0 in the column of the pivot has only one product for each place, and the bound counts no second one. With three digits in the
equation and two in the pivot it is 5, and `7 · 3 = 21` has 5. -/
theorem zero_in_column :
    let t : Tab := ⟨1, [.unknown 0, .unknown 1], [⟨.row 0, [3, 1], 1⟩, ⟨.row 1, [0, 7], 1⟩]⟩
    (Op.pivot t ⟨.row 0, [3, 1], 1⟩ 0).need = 5 ∧ longest (Op.pivot t ⟨.row 0, [3, 1], 1⟩ 0).touched = 5 := by decide +kernel

/-- **A pivot on 0 is refused with a reason of its own**, whatever the limit. Step M30's step would make a table with the denominator 0. -/
theorem zero_pivot :
    let t : Tab := ⟨1, [.unknown 0, .unknown 1], [⟨.row 0, [0, 1], 1⟩, ⟨.row 1, [1, 1], 1⟩]⟩
    halt? ((Gauge.plain 100).pivot t ⟨.row 0, [0, 1], 1⟩ 0 ()) = some .zero ∧ (t.pivot ⟨.row 0, [0, 1], 1⟩ 0).den = 0 := by decide +kernel

/-- **The comparison of ratios multiplies as well**, before any pivot. Here its products need 62 digits, and the pivot after it only 43. -/
theorem ratios :
    let t : Tab := ⟨1, [.unknown 0], [⟨.row 0, [1], big⟩, ⟨.row 1, [2 ^ 20], big⟩, ⟨.row 2, [1], 1⟩]⟩
    (Op.ratio t 0).need = 62 ∧ longest (Op.ratio t 0).touched = 61 ∧ (Op.pivot t ⟨.row 2, [1], 1⟩ 0).need = 43 ∧
    halt? ((Gauge.plain 61).bound 0 9 t ()) = some (.long 62) ∧ halt? ((Gauge.plain 62).bound 0 9 t ()) = none := by decide +kernel

/-! ## The finder -/

/-- `7a + 1 ≤ 5b`, `7b + 1 ≤ 5c`, `7c + 1 ≤ 5d` and `7d + 1 ≤ 5a`: no number has more than three digits. -/
def ring : Guards := [([7, -5, 0, 0], 1), ([0, 7, -5, 0], 1), ([0, 0, 7, -5], 1), ([-5, 0, 0, 7], 1)]

def rows (g : Guards) : List Con := g.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩

/-- The largest bound of a run, and the longest number that it makes. -/
def peak {n : Nat} (digits : Nat) (g : Guards) : Option (Nat × Nat) :=
  let r := find (σ := Nat × Nat) ⟨digits, fun op (need, made) => (max op.need need, max (longest op.touched) made)⟩ (0, 0) {} n (rows g)
  match r with
  | .ok (_, s) => some s
  | .error _ => none

/-- **A small input whose numbers grow.** Three steps make numbers of 16 digits, and the bound for them is 18. For three steps `pivots_size` alone would
allow 31. -/
theorem ring_grows : peak (n := 4) 100 ring = some (18, 16) ∧ 2 ^ 3 * (3 + 1) - 1 = 31 := by decide +kernel

/-- **Both sides of the cutoff**, for a whole run: with 18 digits the exclusion, with 17 a halt that names the bound. -/
theorem ring_cutoff :
    Run.excludes (seek 18 {} .nil (query 4 ring)) = true ∧ halt? (seek 17 {} .nil (query 4 ring)) = some (.long 18) := by decide +kernel

/-- The exclusion is about the term. -/
theorem ring_none : Excl .nil (query 4 ring) := seek_excl ring_cutoff.1

/-- **The same evidence as step M30's**, on its example. -/
theorem e669_same :
    ((Run.reply? (seek 9 {} .nil (query 3 M30Tests.e669))).bind M30Tests.derivation?) =
      M30Tests.derivation? (M30Bound.seek {} .nil (query 3 M30Tests.e669)).1 ∧
    halt? (seek 8 {} .nil (query 3 M30Tests.e669)) = some (.long 9) := by decide +kernel

/-- **A halt says nothing**: the same limit stops a request that has a result and one that has none. -/
theorem halts :
    (halt? (seek 5 {} .nil (query 3 M30Tests.solvable))).isSome = true ∧ (halt? (seek 5 {} .nil (query 2 M30Tests.unsolvable))).isSome = true ∧
    (∃ v, Total v ∧ Derives .nil (query 3 M30Tests.solvable) v) ∧ Excl .nil (query 2 M30Tests.unsolvable) :=
  ⟨by decide +kernel, by decide +kernel, M30Tests.stops.2.2⟩

/-- Coefficients of 201 digits. **The first step is refused**, so no such product is made. Without the limit this isn't run here: step M30 would then try each
divisor up to the largest coefficient. -/
theorem huge_refused : halt? (find (Gauge.plain 64) () {} 2 (rows [([2 ^ 200, 1 - 2 ^ 200], 1), ([-2, 3], -7), ([3, -2], -5)])) = some (.long 204) := by decide +kernel

/-! ## Axioms -/

/--
info: 'Cleap.Bridge.M57Bits.need_fits' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M57Bits.need_fits
/--
info: 'Cleap.Bridge.M57Bits.need_tight' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M57Bits.need_tight
/--
info: 'Cleap.Bridge.M57Bits.pivot_count' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M57Bits.pivot_count
/--
info: 'Cleap.Bridge.M57Bits.pivot_size' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M57Bits.pivot_size
/--
info: 'Cleap.Bridge.M57Bits.pivots_size' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M57Bits.pivots_size
/--
info: 'Cleap.Bridge.M57Bits.find_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M57Bits.find_same
/--
info: 'Cleap.Bridge.M57Bits.find_more' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M57Bits.find_more
/--
info: 'Cleap.Bridge.M57Bits.find_pivots' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M57Bits.find_pivots
/--
info: 'Cleap.Bridge.M57Bits.find_noted' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M57Bits.find_noted
/--
info: 'Cleap.Bridge.M57Bits.seek_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M57Bits.seek_excl
/--
info: 'Cleap.Bridge.M57Bits.seekValue_excl' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M57Bits.seekValue_excl
/--
info: 'Cleap.Bridge.M57Bits.seek_result' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M57Bits.seek_result
/--
info: 'Cleap.Bridge.M57Tests.ring_none' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ring_none
/--
info: 'Cleap.Bridge.M57Tests.halts' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms halts

end Cleap.Bridge.M57Tests
