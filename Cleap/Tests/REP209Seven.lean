import Cleap.Tests.REP209Weak

/-!
# Cleap.Tests.REP209Seven: seven classes with just one arrangement of three tight faces (step REP209)

doc/TASK-LEAN-AFTER-1635.md (#1702), "REP209"; results in doc/reports/REPORT-REP209.md.

* **`seven_kind`**: each table of these classes has the tight faces `2:0`, `3:0` and `4:0` in some names of its fields that go along its pairs. So for
  them every allowed arrangement is known, and a bound for this one is a bound for the class. By step REP198's program it is 1,958 tails, and this
  excludes nothing.
* `not_both`: another class isn't accepted, since it allows more.
-/

namespace Cleap.Tests.REP209

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Orders
open Rest.Lists (pattern Extras)
open Open.Several.Bare (every of_every)
open REP195 (rules)
open REP197 (every_of)

set_option Elab.async false
set_option maxRecDepth 100000

/-- The one arrangement. -/
def one : Absent.Kind := [(2, 0), (3, 0), (4, 0)]

/-- **Is there no other arrangement**, if the name 0 is for a field that is in the lists of one of `places`? -/
noncomputable def only (p places : List Nat) : Bool :=
  every (branch (p.map bits) 0 (p.map bits) ⟨[], [], []⟩
    (narrow rules (fun l => [one].any fun k => sameFaces l (numbered k)) (p.map bits) [1, 2, 3, 4, 5, 6])) (places.map bits)

/-- Seven classes, as the lists that have each field: bit `j` is list `j`. -/
def seven : List (List Nat) := [
  [13, 14, 15, 15, 15, 2, 0],
  [13, 14, 15, 15, 15, 2, 8],
  [13, 14, 15, 15, 15, 2, 12],
  [13, 14, 15, 15, 15, 10, 0],
  [13, 14, 15, 15, 15, 10, 4],
  [13, 14, 15, 15, 15, 10, 8],
  [13, 14, 15, 15, 15, 10, 12]]

/-! Each in two parts, so that no proof takes long. -/

theorem most0 : only [13, 14, 15, 15, 15, 2, 0] [15, 14] = true := by decide +kernel
theorem rest0 : only [13, 14, 15, 15, 15, 2, 0] [13, 2, 0] = true := by decide +kernel
theorem most1 : only [13, 14, 15, 15, 15, 2, 8] [15, 14] = true := by decide +kernel
theorem rest1 : only [13, 14, 15, 15, 15, 2, 8] [13, 8, 2] = true := by decide +kernel
theorem most2 : only [13, 14, 15, 15, 15, 2, 12] [15, 14] = true := by decide +kernel
theorem rest2 : only [13, 14, 15, 15, 15, 2, 12] [13, 12, 2] = true := by decide +kernel
theorem most3 : only [13, 14, 15, 15, 15, 10, 0] [15, 14] = true := by decide +kernel
theorem rest3 : only [13, 14, 15, 15, 15, 10, 0] [13, 10, 0] = true := by decide +kernel
theorem most4 : only [13, 14, 15, 15, 15, 10, 4] [15, 14] = true := by decide +kernel
theorem rest4 : only [13, 14, 15, 15, 15, 10, 4] [13, 10, 4] = true := by decide +kernel
theorem most5 : only [13, 14, 15, 15, 15, 10, 8] [15, 14] = true := by decide +kernel
theorem rest5 : only [13, 14, 15, 15, 15, 10, 8] [13, 10, 8] = true := by decide +kernel
theorem most6 : only [13, 14, 15, 15, 15, 10, 12] [15, 14] = true := by decide +kernel
theorem rest6 : only [13, 14, 15, 15, 15, 10, 12] [13, 12, 10] = true := by decide +kernel

/-- The two parts are all places. -/
theorem allows_of {p l₁ l₂ : List Nat} (h₀ : ((List.range 4).all fun j => Nat.ble 4 (REP197.size (p.map bits) j)) = true)
    (e : ((p.map bits).eraseDups.all fun m => (l₁.map bits).elem m || (l₂.map bits).elem m) = true) (h₁ : only p l₁ = true) (h₂ : only p l₂ = true) :
    allows rules (fun l => [one].any fun k => sameFaces l (numbered k)) (p.map bits) = true :=
  Bool.and_eq_true_iff.mpr ⟨h₀, every_of fun m hm => (Bool.or_eq_true_iff.mp (List.all_eq_true.mp e m hm)).elim
    (fun h => of_every h₁ m (List.elem_iff.mp h)) fun h => of_every h₂ m (List.elem_iff.mp h)⟩

theorem seven_done : ∀ p ∈ seven, allows rules (fun l => [one].any fun k => sameFaces l (numbered k)) (p.map bits) = true := by
  simp only [seven, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨allows_of (by decide) (by decide) most0 rest0,
    allows_of (by decide) (by decide) most1 rest1,
    allows_of (by decide) (by decide) most2 rest2,
    allows_of (by decide) (by decide) most3 rest3,
    allows_of (by decide) (by decide) most4 rest4,
    allows_of (by decide) (by decide) most5 rest5,
    allows_of (by decide) (by decide) most6 rest6⟩

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- **Each table of these seven classes has the faces `2:0`, `3:0` and `4:0`.** For them step REP198's program finds 1,958 tails, so a table with 1,961
tails isn't excluded. -/
theorem seven_kind (known : ∀ r ∈ rules, r.Holds) (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ [])
    (hy : ys.Perm xs) {p : List Nat} (hp : p ∈ seven) (e : pattern ys rs = p.map bits) :
    ∃ g : Nat → α, (∀ x ≤ 6, ∀ y ≤ 6, g x = g y → x = y) ∧ (∀ a b, a < b → b < 7 → [g a, g b] ∈ ws) ∧
      ∀ b ∈ one, ∀ w ∈ REP120.face b.1 b.2, w.map g ∈ ws := by
  obtain ⟨g, i, l, k, hk, t⟩ := has_kind known E hx h₇ h₄ ne hy (K := [one]) (by decide +kernel) (by rw [e]; exact seven_done p hp)
  exact ⟨g, i, l, List.mem_singleton.mp hk ▸ t⟩

end

/-- **Another class allows more**: with this arrangement only, the check refuses. -/
theorem not_both : allows rules (fun l => [one].any fun k => sameFaces l (numbered k)) ([0, 0, 0, 0, 15, 15, 15].map bits) = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP209.mem_tights' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.mem_tights
/-- info: 'Cleap.Tests.REP209.some_way' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.some_way
/-- info: 'Cleap.Tests.REP209.own_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.own_names
/-- info: 'Cleap.Tests.REP209.narrowed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.narrowed
/-- info: 'Cleap.Tests.REP209.sameFaces_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.sameFaces_eq
/-- info: 'Cleap.Tests.REP209.has_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.has_kind
/-- info: 'Cleap.Tests.REP209.to_every' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.to_every
/-- info: 'Cleap.Tests.REP209.way_seen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.way_seen
/-- info: 'Cleap.Tests.REP209.each_weak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.each_weak
/-- info: 'Cleap.Tests.REP209.all_named' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.all_named
/-- info: 'Cleap.Tests.REP209.not_excluded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.not_excluded
/-- info: 'Cleap.Tests.REP209.least_of_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.least_of_kind
/-- info: 'Cleap.Tests.REP209.no_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.no_cycle
/-- info: 'Cleap.Tests.REP209.strong_too' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.strong_too
/-- info: 'Cleap.Tests.REP209.strong_weak' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.strong_weak
/-- info: 'Cleap.Tests.REP209.wrong_way' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.wrong_way
/-- info: 'Cleap.Tests.REP209.allows_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.allows_of
/-- info: 'Cleap.Tests.REP209.seven_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.seven_done
/-- info: 'Cleap.Tests.REP209.seven_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.seven_kind
/-- info: 'Cleap.Tests.REP209.not_both' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP209.not_both

end Cleap.Tests.REP209
