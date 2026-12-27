import Cleap.Bridge.M96Gate

/-!
# Cleap.Bridge.M96Tests: products that nearly cancel, signs, zeros and rows of different lengths (step M96)

doc/TASK-LEAN-AFTER-867.md M96; doc/reports/REPORT-M96.md. The kernel runs both checks here.
-/

open Cleap.Bridge.M30Bound (Eqn Tab start)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M57Bits (Op len Wide)
open Cleap.Bridge.M87Exact (Good start_good)
open Cleap.Bridge.M96Gate

namespace Cleap.Bridge.M96Tests

/-- The digits of the longest number that an operation makes. -/
def longest (op : Op) : Nat := M57Bits.longest op.touched

/-- For a pivot: step M57's bound, the digits that are really needed, the smallest limit that `gate` allows among the numbers up to the bound, the bound for the
new table, and that table's digits. -/
def sizes (t : Tab) (p : Eqn) (q : Nat) : Nat × Nat × Option Nat × Nat × Nat :=
  let op := Op.pivot t p q
  (op.need, longest op, (List.range (op.need + 1)).find? (gate · op), after t p q, M57Bits.Tab.size (t.pivot p q))

/-! ## The cases of the brief -/

/-- Two equations with one unknown: `slack + a x = c` and `slack + b x = d`. The pivot is on the first. -/
def pair (a c b d : Int) : Tab := ⟨1, [.unknown 0], [⟨.row 0, [a], c⟩, ⟨.row 1, [b], d⟩]⟩
def at_ (a c b d : Int) : Nat × Nat × Option Nat × Nat × Nat := sizes (pair a c b d) ⟨.row 0, [a], c⟩ 0

/-- **Products that nearly cancel.** `16 · 16 - 15 · 17 = 1`: the products have 9 digits and 8, and their difference has one. The bound is 11, and the gate allows 9. -/
theorem cancel : at_ 16 17 15 16 = (11, 9, some 9, 11, 5) := by decide +kernel

/-- **Opposite signs.** `15 · 15 + 15 · 15 = 450`: here the difference is longer than both products, 9 digits and 8. The gate asks for 9. -/
theorem opposite : at_ 15 (-15) 15 15 = (9, 9, some 9, 9, 9) := by decide +kernel

/-- The same numbers with one sign are within 8 digits, one less than the bound. -/
theorem same_sign : at_ 15 14 15 15 = (9, 8, some 8, 9, 4) := by decide +kernel

/-- **Zero** in the pivot's column: one product is 0. No bit is added for a difference, and only the length of the other product is rounded up. -/
theorem zero_entry : at_ 4 9 0 4 = (6, 5, some 5, 6, 5) := by decide +kernel

/-- A pivot on 0 is no step, whatever the limit is. -/
theorem zero_pivot : pivot? 100 (pair 0 1 2 3) ⟨.row 0, [0], 1⟩ 0 = none := by decide +kernel

/-- **A small quotient with a large numerator.** The denominator is 1000 here, and the difference is `1001 · 1000 - 1 · 1000 = 10 ^ 6`. The difference has 20
digits, and the quotient 10. The bound for the new table is 12. -/
def large : Tab := ⟨1000, [.unknown 0, .unknown 1], [⟨.row 0, [1000, 0], 1000⟩, ⟨.row 1, [1, 1000], 1001⟩]⟩
theorem small_quotient : sizes large ⟨.row 0, [1000, 0], 1000⟩ 0 = (21, 20, some 20, 12, 10) := by decide +kernel

/-- **Rows of different lengths.** `Tab.pivot` leaves out what has no partner. Step M57's bound counts it, and is 32 digits too long. So `Wide` can't be left out in
`gate_close`. The precise check looks at the pairs only. -/
theorem ragged :
    let p : Eqn := ⟨.row 0, [1], 1⟩
    let t : Tab := ⟨1, [.unknown 0], [p, ⟨.row 1, [1, 2 ^ 32], 1⟩]⟩
    (Op.pivot t p 0).need = 35 ∧ longest (.pivot t p 0) = 1 ∧ precise 1 (.pivot t p 0) = true := by decide +kernel

/-- **A division with a remainder** isn't shorter by the denominator: `-1 / 4` is rounded to -1. The bound for quotients gives 0 digits for it. So `quotient_fits`
needs the divisor to divide. -/
theorem remainder : len ((-1 : Int) / 4) = 1 ∧ len (-1) + 1 - len 4 = 0 := by decide +kernel

/-! ## The comparison of ratios -/

/-- Step M57's bound for the products `const · entry` of two equations is one digit too long here. -/
theorem ratios :
    let t : Tab := ⟨1, [.unknown 0], [⟨.row 0, [4], 4⟩, ⟨.row 1, [2], 4⟩]⟩
    (Op.ratio t 0).need = 6 ∧ longest (.ratio t 0) = 5 ∧ gate 5 (.ratio t 0) = true ∧ gate 4 (.ratio t 0) = false := by decide +kernel

/-! ## Twice the length can't be avoided -/

/-- A round's first table with numbers of 8 digits, a pivot, and a table with 8 digits again. In between is a product with 16 digits. So a limit for products
has to be twice that for tables, or it refuses a step between two small tables. -/
theorem twice_needed :
    let t := pair 255 254 255 255
    let u := t.pivot ⟨.row 0, [255], 254⟩ 0
    M57Bits.Tab.size t = 8 ∧ M57Bits.Tab.size u = 8 ∧ longest (.pivot t ⟨.row 0, [255], 254⟩ 0) = 16 := by decide +kernel

/-! ## A client -/

/-- **For a client**: a pivot that the gate allows, from any facts. The table is step M30's, everything on the way is within the limit, and the new table is within
its own bound. -/
theorem client {n lim : Nat} {facts : List (Src × Row)} (h : ∀ f ∈ facts, f.2.1.length = n) {p : Eqn} (hp : p ∈ (start n facts).eqns) {q : Nat} {u : Tab}
    (e : pivot? lim (start n facts) p q = some u) :
    u = (start n facts).pivot p q ∧ (∀ z ∈ (Op.pivot (start n facts) p q).touched, len z ≤ lim) ∧ M57Bits.Tab.size u ≤ after (start n facts) p q := by
  obtain ⟨_, h1, rfl⟩ := pivot_agrees.mp e
  exact ⟨rfl, h1, after_size (start_good h) hp q⟩

/-- **A refusal is one for a reason**: some number is over the limit, or the entry is 0. -/
theorem refused {lim : Nat} {t : Tab} {p : Eqn} {q : Nat} (h : pivot? lim t p q = none) :
    p.entries.getD q 0 = 0 ∨ ¬ ∀ z ∈ (Op.pivot t p q).touched, len z ≤ lim := by
  by_cases ha : p.entries.getD q 0 = 0
  · exact .inl ha
  · exact .inr fun hz => by rw [pivot_agrees.mpr ⟨ha, hz, rfl⟩] at h; cases h

/-- info: 'Cleap.Bridge.M96Gate.precise_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms precise_iff

/-- info: 'Cleap.Bridge.M96Gate.pivot_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pivot_agrees

/-- info: 'Cleap.Bridge.M96Gate.after_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms after_size

/-- info: 'Cleap.Bridge.M96Gate.all_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms all_twice

end Cleap.Bridge.M96Tests
