import Cleap.Tests.REP195Count
import Cleap.Tests.REP197Check

/-!
# Cleap.Tests.REP197Both: patterns that known faces exclude, alone and with the order rules (step REP197)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP197"; results in doc/reports/REPORT-REP197.md.

* **`by_faces`**: a class of patterns of step REP186A that has no table. No premise.
* **`by_both`**: a class that neither known faces nor the order rules exclude, but both together do. `no_table_both` is conditional:
  its premise is the rule for two lists of four fields with two in common.
* Controls: `neither`, `first_fits`, `stays`, `short_list`.
* **`remains`**: under the rules of step REP195, a table with 1,961 tails has a pattern that `fits` accepts and that `excludes`
  doesn't refuse.
-/

namespace Cleap.Tests.REP197

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Orders
open Rest.Lists (pattern Extras)
open REP195 (rules)

set_option Elab.async false
set_option maxRecDepth 100000

/-- A pattern from numbers: bit `j` says whether list `j` has the field. -/
def of (ns : List Nat) : List (List Bool) := ns.map fun n => [n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3]

/-- Two patterns, each with five fields that one list lacks at most. -/
def first : List (List Bool) := of [1, 2, 7, 13, 13, 14, 14]
def second : List (List Bool) := of [3, 3, 12, 13, 13, 14, 14]

/-- The one rule that is needed here. -/
def fours : Rule := ⟨4, 4, 2, [[4, 0, 5, 2], [1, 4, 3, 5]]⟩

theorem by_faces : excludes [] first = true := by decide +kernel

/-- **Neither filter excludes the second pattern alone**: its orders fit the rules, and some tables for its five faces agree. -/
theorem neither : fits rules second = true ∧ excludes [] second = false := by decide +kernel

/-- **Both together do**: the lists that the faces give are in no order that the rule allows. -/
theorem by_both : excludes [fours] second = true := by decide +kernel

/-- The order rules don't exclude the first pattern. So known faces add something to them. -/
theorem first_fits : fits rules first = true := by decide +kernel

/-! ## Any order of the fields and of the lists -/

section
variable {α : Type} [DecidableEq α] {ws rs rs' : List (List α)} {xs ys : List α}

theorem perm_lists (E : Extras ws xs rs) (p : rs.Perm rs') : Extras ws xs rs' where
  surplus := ⟨E.surplus.nodup, E.surplus.over, fun m hm => (E.surplus.all m hm).trans ((p.map _).append_right _)⟩
  empty := E.empty
  distinct := E.distinct
  clean := fun a ha => E.clean a (p.mem_iff.mpr ha)
  absent := fun a ha => E.absent a (p.mem_iff.mpr ha)

/-- **A pattern that the check refuses is no pattern of a table**, however its fields and lists are ordered. -/
theorem no_class {T : List Rule} {ms : List (List Bool)} (h : excludes T ms = true) (known : ∀ r ∈ T, r.Holds) (E : Extras ws xs rs)
    (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs) (p : rs.Perm rs') :
    pattern ys rs' ≠ ms := fun e =>
  refuted_sound known (perm_lists E p) hx h₇ (p.length_eq ▸ h₄) (fun r hr => ne r (p.mem_iff.mpr hr)) hy (e ▸ h)

/-- **No table lacks four lists with the first pattern.** This needs no premise. -/
theorem no_table (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ [])
    (hy : ys.Perm xs) (p : rs.Perm rs') : pattern ys rs' ≠ first := no_class by_faces nofun E hx h₇ h₄ ne hy p

/-- **Conditional**: nor with the second one, if the rule for two lists of four fields with two in common holds. -/
theorem no_table_both (known : fours.Holds) (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4)
    (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs) (p : rs.Perm rs') : pattern ys rs' ≠ second :=
  no_class by_both (List.forall_mem_singleton.mpr known) E hx h₇ h₄ ne hy p

/-- **Conditional: what is left of a table with 1,961 tails**, under the rules of step REP195. -/
theorem remains (known : ∀ r ∈ rules, r.Holds) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : REP169.Left ws xs) :
    ∃ rs, REP186A.Absent ws xs rs ∧ ∃ ys : List α, ys.Perm xs ∧
      pattern ys rs ∈ REP186A.patterns.filter fun ms => fits rules ms && !excludes rules ms := by
  obtain ⟨rs, A⟩ := REP186A.remains hx h₇ all L
  obtain ⟨ys, p, h⟩ := A.pattern
  have ne : ∀ r ∈ rs, r ≠ [] := fun r hr e => A.none r hr (e ▸ A.extras.empty)
  refine ⟨rs, A, ys, p, List.mem_filter.mpr ⟨h, Bool.and_eq_true_iff.mpr
    ⟨fits_iff.mpr (necessary known A.extras hx h₇ A.four ne p), ?_⟩⟩⟩
  cases e : excludes rules (pattern ys rs) with
  | false => rfl
  | true => exact (refuted_sound known A.extras hx h₇ A.four ne p e).elim

end

/-! ## Controls -/

/-- **Not every pattern is refused**: this one has orders and faces that agree, with the same lists. -/
theorem stays : excludes rules (of [3, 3, 3, 12, 13, 14, 15]) = false ∧ fits rules (of [3, 3, 3, 12, 13, 14, 15]) = true := by
  decide +kernel

/-- **The check says nothing of a list with three fields**, since step REP186's names need four. The program excludes this pattern. -/
theorem short_list : excludes rules (of [0, 1, 3, 6, 13, 14, 15]) = false ∧ size (of [0, 1, 3, 6, 13, 14, 15]) 3 = 3 := by decide +kernel

/-- Both patterns are among those of step REP186A, in some order of the fields. Evaluated. -/
def among (ms : List (List Bool)) : Bool := REP186A.patterns.any fun p => p.isPerm ms

#guard among first && among second

end Cleap.Tests.REP197

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP197.heeded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.heeded
/-- info: 'Cleap.Tests.REP197.agreed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.agreed
/-- info: 'Cleap.Tests.REP197.full_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.full_mem
/-- info: 'Cleap.Tests.REP197.every_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.every_of
/-- info: 'Cleap.Tests.REP197.mem_lookup' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.mem_lookup
/-- info: 'Cleap.Tests.REP197.skip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.skip
/-- info: 'Cleap.Tests.REP197.never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.never
/-- info: 'Cleap.Tests.REP197.size_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.size_own
/-- info: 'Cleap.Tests.REP197.refuted_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.refuted_sound
/-- info: 'Cleap.Tests.REP197.by_faces' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.by_faces
/-- info: 'Cleap.Tests.REP197.neither' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.neither
/-- info: 'Cleap.Tests.REP197.by_both' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.by_both
/-- info: 'Cleap.Tests.REP197.first_fits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.first_fits
/-- info: 'Cleap.Tests.REP197.perm_lists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.perm_lists
/-- info: 'Cleap.Tests.REP197.no_class' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.no_class
/-- info: 'Cleap.Tests.REP197.no_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.no_table
/-- info: 'Cleap.Tests.REP197.no_table_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.no_table_both
/-- info: 'Cleap.Tests.REP197.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.remains
/-- info: 'Cleap.Tests.REP197.stays' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.stays
/-- info: 'Cleap.Tests.REP197.short_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP197.short_list
