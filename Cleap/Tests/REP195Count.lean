import Cleap.Bridge.REP195Orders
import Cleap.Tests.REP186AJoin

/-!
# Cleap.Tests.REP195Count: what is left of four absent lists if each has one order (step REP195)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP195"; results in doc/reports/REPORT-REP195.md. **Conditional**: the eleven rules of
doc/NOTE-LEAN-1570-FACES.md are premises. The join takes them from checked certificates.

* **`remains`**: if the rules hold, a table with 1,961 tails for seven fields has one of the patterns that `fits` accepts.
* `count`: how many these are, for each number of fields with a face among step REP152's tables. Evaluated, not a theorem.
* **`conflict`**: two faces that are possible one by one, but not together. `reason`: why.
* Controls: `needs_rule`, `one_field_less`, `fitting`, `free`, `no_rules`.
-/

namespace Cleap.Tests.REP195

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Orders Two
open Rest.Lists (pattern)

set_option maxRecDepth 100000

/-- The note's table. -/
def rules : List Rule := [
  ⟨3, 3, 0, [[3, 4, 5]]⟩, ⟨3, 3, 1, []⟩, ⟨3, 3, 2, []⟩,
  ⟨3, 4, 1, []⟩, ⟨3, 4, 2, []⟩, ⟨3, 4, 3, []⟩,
  ⟨3, 5, 2, [[0, 1, 3, 4, 5], [1, 0, 3, 4, 5], [3, 4, 5, 1, 2], [3, 4, 5, 2, 1]]⟩,
  ⟨3, 5, 3, [[0, 1, 2, 3, 4], [1, 2, 0, 3, 4], [2, 0, 1, 3, 4], [2, 1, 0, 3, 4],
    [3, 4, 0, 1, 2], [3, 4, 1, 2, 0], [3, 4, 2, 0, 1], [3, 4, 2, 1, 0]]⟩,
  ⟨4, 4, 2, [[4, 0, 5, 2], [1, 4, 3, 5]]⟩, ⟨4, 4, 3, []⟩, ⟨4, 4, 4, [[1, 0, 3, 2]]⟩]

/-- **If the rules hold, the pattern of the four absent lists fits.** -/
theorem remains (known : ∀ r ∈ rules, r.Holds) {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α} (hx : xs.Nodup)
    (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : REP169.Left ws xs) :
    ∃ rs, REP186A.Absent ws xs rs ∧ ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ REP186A.patterns.filter (fits rules) := by
  obtain ⟨rs, A⟩ := REP186A.remains hx h₇ all L
  obtain ⟨ys, p, h⟩ := A.pattern
  exact ⟨rs, A, ys, p, List.mem_filter.mpr ⟨h, fits_iff.mpr (necessary known A.extras hx h₇ A.four
    (fun r hr e => A.none r hr (e ▸ A.extras.empty)) p)⟩⟩

/-! ## How many patterns -/

/-- How many fields have a face among step REP152's tables: at most one list lacks them. -/
def faces (ms : List (List Bool)) : Nat := (ms.filter fun m => Nat.ble 3 (m.filter id).length).length

/-- How many patterns have 0, 1, 2, 3, 4 and 5 such fields. -/
def count (ps : List (List (List Bool))) : List Nat := (List.range 6).map fun k => (ps.filter fun ms => Nat.beq (faces ms) k).length

/-- The numbers for the three stages: all patterns, those without an impossible pair, and those with orders that fit. The last line
takes only the rules that exclude a pair, and the one for four fields with two in common. **Evaluated, and not a theorem.** -/
def stages : List (Nat × List Nat) :=
  (fun ps => [ps, ps.filter (possible rules), ps.filter (fits rules),
    ps.filter (fits (rules.filter fun r => r.seconds.isEmpty || r.c == 2 && r.b == 4))].map fun qs => (qs.length, count qs))
  REP186A.patterns

#guard stages = [
  (16514, [227, 1350, 3609, 4911, 3787, 2630]),
  (6605, [0, 4, 132, 1321, 2734, 2414]),
  (6490, [0, 3, 114, 1257, 2702, 2414]),
  (6490, [0, 3, 114, 1257, 2702, 2414])]

/-! ## A conflict -/

/-- **The pattern of these four lists.** Its fields 0 to 6 are in the lists that name them. -/
def of (lists : List (List Nat)) : List (List Bool) := pattern (List.range 7) lists

/-- Only lists 0 and 3 lack field 2, only lists 0 and 1 lack field 3, and only lists 2 and 3 lack field 1. -/
def torn : List (List Bool) := of [[0, 1, 4, 6], [1, 2, 5, 6], [2, 3, 4, 5, 6], [3, 4, 5, 6]]

/-- Whether two lists have orders that obey their rule, whatever the other lists do. -/
def alone (ms : List (List Bool)) (e : Edge) : Bool := (orders (support ms e.i)).any fun p =>
  (orders (support ms e.j)).any fun q => e.seconds.any (Absent.same (label p q))

/-- **Two faces that are possible one by one, but not together.** Both have list 0. It shares 4 and 6 with list 3, but 1 and 6 with
list 1. -/
theorem conflict : (edges rules torn).map (fun e => (e.i, e.j)) = [(0, 3), (0, 1)] ∧ (edges rules torn).all (alone torn) = true ∧
    fits rules torn = false := by decide +kernel

/-- **Why**: two lists of four fields that share just two, have these at places 1 and 3 of one list, and at 2 and 4 of the other. So
what a list shares with two others is the same two fields, or has no field in common. -/
theorem reason : [[4, 0, 5, 2], [1, 4, 3, 5]].map (fun q : List Nat => ((List.range 4).filter fun x => q.contains x,
    (List.range 4).filter fun i => Nat.blt (q.getD i 0) 4)) = [([0, 2], [1, 3]), ([1, 3], [0, 2])] := by decide +kernel

/-- **So no table has this pattern**, if the rules hold. -/
theorem no_table (known : ∀ r ∈ rules, r.Holds) {ws rs : List (List Nat)} (E : Rest.Lists.Extras ws (List.range 7) rs)
    (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) : pattern (List.range 7) rs ≠ torn := fun e =>
  Bool.false_ne_true (conflict.2.2.symm.trans (fits_iff.mpr
    (e ▸ necessary known E (Absent.range_nodup 7) rfl h₄ ne (.refl _))))

/-! ## Controls -/

/-- **The rule for four fields with two in common is needed**: without it this pattern fits. -/
theorem needs_rule : fits (rules.filter fun r => !(r.b == 4 && r.c == 2)) torn = true := by decide +kernel

/-- **Three faces that fit together**: these orders obey the rule for each of them. -/
theorem fitting : let ms := of [[0, 1, 5, 6], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]]
    (edges rules ms).all (obeys [(0, [0, 5, 1, 6]), (1, [5, 2, 6, 3]), (2, [5, 2, 6, 4]), (3, [5, 3, 6, 4])]) = true ∧
      (edges rules ms).length = 3 ∧ fits rules ms = true := by decide +kernel

/-- **A pair without a rule is free**: lists 2 and 3, with five and four fields. -/
theorem free : edge rules torn (torn.getD 1 []) = none ∧ Rest.Lists.miss (torn.getD 1 []) [0, 1, 2, 3] = [2, 3] := by decide +kernel

/-- **Without rules every pattern fits.** -/
theorem no_rules (ms : List (List Bool)) : fits [] ms = true := by
  have none (m : List Bool) : edge [] ms m = none := by
    unfold edge
    split
    · cases Nat.ble _ _ <;> rfl
    · rfl
  refine fits_iff.mpr ⟨support ms, fun i => mem_orders (support_nodup ..) (support_nodup ..) fun _ => .rfl, fun e h => ?_⟩
  obtain ⟨m, _, h⟩ := List.mem_filterMap.mp h
  cases (none m).symm.trans h

end Cleap.Tests.REP195

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.Fits.possible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.Fits.possible
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.mem_orders' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.mem_orders
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.support_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.support_nodup
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.rule_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.rule_spec
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.pos_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.pos_get
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.mask_bit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.mask_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.at_place' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.at_place
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.mem_support' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.mem_support
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.common_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.common_perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.own_orders' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.own_orders
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.necessary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.necessary
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.obeys_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.obeys_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.solve_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.solve_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.of_solve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.of_solve
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.mem_miss' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.mem_miss
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.edge_there' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.edge_there
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Orders.fits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Orders.fits_iff
/-- info: 'Cleap.Tests.REP195.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP195.remains
/-- info: 'Cleap.Tests.REP195.conflict' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP195.conflict
/-- info: 'Cleap.Tests.REP195.reason' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP195.reason
/-- info: 'Cleap.Tests.REP195.no_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP195.no_table
/-- info: 'Cleap.Tests.REP195.needs_rule' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP195.needs_rule
/-- info: 'Cleap.Tests.REP195.fitting' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP195.fitting
/-- info: 'Cleap.Tests.REP195.free' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP195.free
/-- info: 'Cleap.Tests.REP195.no_rules' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP195.no_rules
