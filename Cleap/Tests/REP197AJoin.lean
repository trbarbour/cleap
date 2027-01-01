import Cleap.Tests.REP191Triples
import Cleap.Tests.REP192Four
import Cleap.Tests.REP193Four
import Cleap.Tests.REP194Five
import Cleap.Tests.REP196Star
import Cleap.Tests.REP197Both

/-!
# Cleap.Tests.REP197AJoin: what is left of four absent lists, without a premise (step REP197A)

doc/TASK-LEAN-AFTER-1570.md (#1635), "One coordinator-owned join"; results in doc/reports/REPORT-REP197A.md. Steps REP191 to REP197
joined, for seven fields.

* **`known`**: the eleven rules of step REP195 hold, by the certificates of steps REP191 to REP194.
* **`remains`**: so a table with 1,961 tails has a pattern of `patterns`: its orders fit the rules, known faces don't exclude it, and
  no face lacks a star (step REP196).
* **`exact`**: seven fields need 6,401 orders exactly if there is no such table. Nothing here says that there is none.
* `no_second`: a class that needs known faces and a rule together has no table.
* Controls: `some_left`, `star_needed`, `free`.
-/

namespace Cleap.Tests.REP197A

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Rest.Lists (pattern Extras)
open Orders (Rule fits)
open REP169 (Left)
open REP186A (Absent)
open REP195 (rules)
open REP197 (excludes)
open REP196 (starry)

set_option maxRecDepth 100000

/-! ## The rules hold -/

/-- **Each rule of step REP195 has its certificate.** -/
theorem known : ∀ r ∈ rules, r.Holds :=
  List.forall_mem_cons.mpr ⟨REP191.three_none, List.forall_mem_cons.mpr ⟨REP191.three_one, List.forall_mem_cons.mpr ⟨REP191.three_two,
  List.forall_mem_cons.mpr ⟨REP192.one_common, List.forall_mem_cons.mpr ⟨REP191.four_two, List.forall_mem_cons.mpr ⟨REP191.four_three,
  List.forall_mem_cons.mpr ⟨REP194.two_common, List.forall_mem_cons.mpr ⟨REP194.three_common,
  List.forall_mem_cons.mpr ⟨REP193.two_shared, List.forall_mem_cons.mpr ⟨REP193.three_shared,
  List.forall_mem_singleton.mpr REP193.four_shared⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-! ## What is left -/

/-- **Whether a pattern is left**: it has orders that fit the rules, known faces don't exclude it, and no face lacks a star. -/
noncomputable def open_ (ms : List (List Bool)) : Bool := fits rules ms && !starry ms && !excludes rules ms

/-- **The patterns that are left.** -/
noncomputable def patterns : List (List (List Bool)) := REP186A.patterns.filter open_

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- **The pattern of the four absent lists of a table is open**, however the fields are ordered. -/
theorem is_open (A : Absent ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (hy : ys.Perm xs) :
    open_ (pattern ys rs) = true := by
  have ne : ∀ r ∈ rs, r ≠ [] := fun r hr e => A.none r hr (e ▸ A.extras.empty)
  have f := Orders.fits_iff.mpr (Orders.necessary known A.extras hx h₇ A.four ne hy)
  have s := REP196.not_starry A.extras hx h₇ all (fun h => A.none _ h A.extras.empty) hy
  have e : excludes rules (pattern ys rs) = false := Bool.eq_false_iff.mpr (REP197.refuted_sound known A.extras hx h₇ A.four ne hy)
  unfold open_
  rw [f, s, e]; rfl

/-- **What is left of a table with 1,961 tails for seven fields**: four absent lists with one of these patterns. No premise. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) :
    ∃ rs, Absent ws xs rs ∧ ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ patterns := by
  obtain ⟨rs, A⟩ := REP186A.remains hx h₇ all L
  obtain ⟨ys, p, h⟩ := A.pattern
  exact ⟨rs, A, ys, p, List.mem_filter.mpr ⟨h, is_open A hx h₇ all p⟩⟩

/-- **No table has four absent lists with step REP197's second pattern**, which neither filter excludes alone. No premise. -/
theorem no_second {rs' : List (List α)} (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4)
    (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs) (p : rs.Perm rs') : pattern ys rs' ≠ REP197.second :=
  REP197.no_table_both REP193.two_shared E hx h₇ h₄ ne hy p

end

/-- **Exactly what is missing.** Seven fields need 6,401 orders if and only if no table has four absent lists with a pattern of
`patterns`. -/
theorem exact {c : Ty} (h : (Leaf.all c).length = 7) : (∀ F : List (Order c), Decides F → 6401 ≤ F.length) ↔
    ∀ ws rs, Left ws (digits 7) → Absent ws (digits 7) rs → ∀ ys : List (Fin 7), ys.Perm (digits 7) → pattern ys rs ∉ patterns :=
  (REP169.exact h).trans ⟨fun no ws _ L => (no ws L).elim, fun no ws L =>
    have ⟨rs, A, ys, p, m⟩ := remains (List.nodup_finRange 7) List.length_finRange List.mem_finRange L
    no ws rs L A ys p m⟩

/-- **How many patterns fit the rules and have no star**: evaluated, and not a theorem. How many of them `excludes` refuses is counted by
`scripts/rep197a/left.py`, since only the kernel can run that check. No theorem uses these numbers. -/
def countLeft : Nat := (REP186A.patterns.filter fun ms => !starry ms && fits rules ms).length

#guard countLeft = 6485

/-! ## Controls -/

/-- **Something is left**: this pattern passes all filters. -/
theorem some_left : open_ (REP197.of [3, 3, 3, 12, 13, 14, 15]) = true := by decide +kernel

/-- **The stars exclude something new**: the lists `156`, `256`, `356` and `456` fit the rules, and known faces don't exclude them. -/
theorem star_needed : let ms := REP197.of [0, 1, 2, 4, 8, 15, 15]
    (fits rules ms, excludes rules ms, starry ms) = (true, false, true) := by decide +kernel

/-- The lengths and the number of common fields of the pairs of lists without a rule that some field lacks alone. -/
def without_rule (ms : List (List Bool)) : List (List Nat) := ms.filterMap fun m =>
  match Rest.Lists.miss m [0, 1, 2, 3] with
  | [i, j] =>
    let p := Orders.support ms i
    let q := Orders.support ms j
    let (p, q) := bif Nat.ble p.length q.length then (p, q) else (q, p)
    bif (Orders.rule rules p q).isNone then some [p.length, q.length, Two.common p q] else none
  | _ => none

/-- **Which pairs are free**: these eight kinds occur among step REP186A's patterns and have no rule. Evaluated. -/
def free : List (List Nat) := [[3, 6, 3], [4, 5, 3], [4, 5, 4], [4, 6, 4], [5, 5, 4], [5, 5, 5], [5, 6, 5], [6, 6, 6]]

#guard REP186A.patterns.all (fun ms => (without_rule ms).all free.contains) &&
  free.all fun k => REP186A.patterns.any fun ms => (without_rule ms).contains k

end Cleap.Tests.REP197A

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP197A.known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197A.known
/-- info: 'Cleap.Tests.REP197A.is_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197A.is_open
/-- info: 'Cleap.Tests.REP197A.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197A.remains
/-- info: 'Cleap.Tests.REP197A.no_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197A.no_second
/-- info: 'Cleap.Tests.REP197A.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197A.exact
/-- info: 'Cleap.Tests.REP197A.some_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197A.some_left
/-- info: 'Cleap.Tests.REP197A.star_needed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197A.star_needed
