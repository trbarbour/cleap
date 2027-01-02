import Cleap.Tests.REP202Twelve
import Cleap.Tests.REP203Faces
import Cleap.Tests.REP205Effect
import Cleap.Tests.REP206Five
import Cleap.Tests.REP207Five
import Cleap.Tests.REP208Group

/-!
# Cleap.Tests.REP220Join: the order rules and the exclusions in one test (step REP220)

doc/TASK-LEAN-AFTER-1702.md (#1763), "REP220"; results in doc/reports/REPORT-REP220.md.

* `rules₁₄`: the eleven rules of step REP195 and those of steps REP205, REP206 and REP207. **`known`**: each holds.
* `joined`: one test of a pattern of four absent lists. It asks for one order for each list that fits all fourteen rules, and for known faces
  that agree with these orders, with the three fields of a short list in a line or in a ring (step REP202). It also uses the shapes of step
  REP203 and the group of step REP208.
* **`not_joined`**: no table for seven fields has a pattern that the test refuses. So the test is necessary. **`remains`**, **`exact`**: what is
  left for 6,401 orders.
* **`ledger`**: for 23 classes, which part of the test refuses all their patterns, in the kernel. Other numbers are in the report, and are by
  program.
* Controls: `apart_both`, `together`: a class that old and new rules leave separately and refuse together. `one_order`: with two orders for one list
  it would pass. `both_ways`, `lists_closed`: the new rules don't depend on the direction of reading, nor the third on which of the two lists comes first.
  `line_and_ring`, `free_ring`: for a short list both are tried, and both occur. `passes`: a class that no part refuses.
-/

namespace Cleap.Tests.REP220

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.Rest.Lists
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Absent (Word)
open Two (label)
open Orders (Rule fits fits_iff necessary edges obeys)
open REP169 (Left)
open REP186A (Absent)
open REP196 (spread bits)
open REP202 (excludes excludes_sound)
open REP203 (shaped not_shaped)
open REP208 (grouped)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The rules -/

/-- The rules of steps REP205, REP206 and REP207: how many fields two lists have and share, and the second list in the names of the first. -/
def three : List Rule := [⟨4, 5, 3, REP205.survivors⟩, ⟨4, 5, 4, REP206.survivors⟩, ⟨5, 5, 5, REP207.survivors⟩]

def rules₁₄ : List Rule := three ++ REP195.rules

theorem three_known : ∀ r ∈ three, r.Holds :=
  List.forall_mem_cons.mpr ⟨REP205.three_common, List.forall_mem_cons.mpr ⟨REP206.four_common,
    List.forall_mem_singleton.mpr REP207.five_shared⟩⟩

/-- **Each of them holds.** -/
theorem known : ∀ r ∈ rules₁₄, r.Holds := fun r h => (List.mem_append.mp h).elim (three_known r) (REP197A.known r)

/-- No two of them are for the same numbers of fields, so each pair of lists has one rule at most. -/
theorem apart : (rules₁₄.map fun r => (r.a, r.b, r.c)).Nodup := by decide +kernel

/-! ## The test -/

/-- **Does some part refuse the pattern?** -/
noncomputable def joined (ms : List (List Bool)) : Bool := !fits rules₁₄ ms || shaped ms || grouped ms || excludes rules₁₄ ms

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- **The test is necessary**: no table for seven fields lacks four lists with a pattern that it refuses, in any order of the fields. No premise. -/
theorem not_joined (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ [])
    (hy : ys.Perm xs) : joined (pattern ys rs) = false := by
  have f := fits_iff.mpr (necessary known E hx h₇ h₄ ne hy)
  have s := not_shaped E hx h₇ (fun h => ne _ h rfl) hy
  have g := Bool.eq_false_iff.mpr (REP208.no_table E hx h₇ h₄ ne hy)
  have e := Bool.eq_false_iff.mpr (excludes_sound known E hx h₇ h₄ ne hy)
  unfold joined
  rw [f, s, g, e]; rfl

/-- **The patterns that are left.** -/
noncomputable def patterns : List (List (List Bool)) := REP208.patterns.filter fun ms => !joined ms

/-- **What is left of a table with 1,961 tails for seven fields**: four absent lists with one of these patterns. No premise. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) :
    ∃ rs, Absent ws xs rs ∧ ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ patterns := by
  obtain ⟨rs, A, ys, p, h⟩ := REP208.remains hx h₇ all L
  refine ⟨rs, A, ys, p, List.mem_filter.mpr ⟨h, ?_⟩⟩
  rw [not_joined A.extras hx h₇ A.four (fun r hr e => A.none r hr (e ▸ A.extras.empty)) p]; rfl

end

/-- **Exactly what is missing.** Seven fields need at least 6,401 orders if and only if no table has four absent lists with a pattern of
`patterns`. -/
theorem exact {c : Ty} (h : (Leaf.all c).length = 7) : (∀ F : List (Order c), Decides F → 6401 ≤ F.length) ↔
    ∀ ws rs, Left ws (digits 7) → Absent ws (digits 7) rs → ∀ ys : List (Fin 7), ys.Perm (digits 7) → pattern ys rs ∉ patterns :=
  (REP169.exact h).trans ⟨fun no ws _ L => (no ws L).elim, fun no ws L =>
    have ⟨rs, A, ys, p, m⟩ := remains (List.nodup_finRange 7) List.length_finRange List.mem_finRange L
    no ws rs L A ys p m⟩

/-! ## The ledger -/

/-- The patterns of a class: each order of the four lists once. -/
def patternsOf (ls : List (List Nat)) : List (List (List Bool)) := (spread ls).map (List.map bits)

/-- How many patterns a class has, and how many of them some part refuses. -/
def part (refuses : List (List Bool) → Bool) (ls : List (List Nat)) : Nat × Nat :=
  (fun ps => (ps.length, (ps.filter refuses).length)) (patternsOf ls)

/-- The class that only the orders refuse: step REP205's example. -/
def byOrders : List (List (List Nat)) := [[[0, 1, 3, 5, 6], [0, 2, 4, 5, 6], [1, 2, 5, 6], [3, 4, 5, 6]]]

/-- The classes that step REP203's shapes refuse. -/
def byShapes : List (List (List Nat)) := [
  [[1, 2, 5, 6], [3, 4, 5, 6], [4, 5, 6], [4, 5, 6]], [[1, 3, 4, 5, 6], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]],
  [[1, 2, 3, 4], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]], [[1, 2, 3, 4, 5, 6], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]],
  [[0, 1, 2, 5, 6], [3, 5, 6], [4, 5, 6], [4, 5, 6]], [[0, 1, 2, 5, 6], [3, 4, 5, 6], [3, 5, 6], [4, 5, 6]],
  [[0, 1, 5, 6], [2, 3, 5, 6], [4, 5, 6], [4, 5, 6]], [[0, 1, 4, 6], [2, 3, 5, 6], [4, 5, 6], [4, 5, 6]],
  [[0, 1, 4, 5, 6], [2, 3, 5, 6], [4, 5, 6], [4, 5, 6]], [[0, 1, 2, 5, 6], [2, 5, 6], [3, 4, 5, 6], [3, 4, 5, 6]],
  [[0, 1, 5, 6], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]], [[0, 1, 4, 6], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]],
  [[0, 1, 4, 5, 6], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]], [[0, 1, 3, 4, 6], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]],
  [[0, 1, 3, 4, 5, 6], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]], [[0, 1, 2, 3, 4, 6], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]],
  [[0, 1, 2, 3, 4, 5, 6], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]]]

/-- The classes of step REP208's group. -/
def byGroup : List (List (List Nat)) := [
  [[0, 1, 2, 3, 4, 6], [0, 1, 2, 5, 6], [2, 3, 4, 5, 6], [3, 4, 5, 6]], [[0, 1, 2, 3, 4, 6], [0, 1, 5, 6], [2, 3, 4, 5, 6], [2, 3, 4, 5, 6]],
  [[0, 1, 2, 3, 6], [0, 2, 3, 4, 5, 6], [1, 2, 4, 5, 6], [3, 4, 5, 6]], [[0, 1, 2, 3, 6], [0, 2, 3, 4, 5, 6], [1, 4, 5, 6], [2, 3, 4, 5, 6]],
  [[0, 1, 2, 6], [0, 2, 3, 4, 5, 6], [1, 3, 4, 5, 6], [2, 3, 4, 5, 6]]]

/-- A check of a list in three pieces. -/
theorem all_pieces {β : Type} {P : β → Bool} (l : List β) (a : (l.take 2).all P = true) (b : ((l.drop 2).take 2).all P = true)
    (c : ((l.drop 2).drop 2).all P = true) : l.all P = true := by
  rw [← List.take_append_drop 2 l, List.all_append, a, ← List.take_append_drop 2 (l.drop 2), List.all_append, b, c]; rfl

/-- **The class with 6 patterns that the orders refuse.** The proof is in three pieces, since each pattern takes some seconds. -/
theorem ledger₁ : (byOrders.flatMap patternsOf).all (fun ms => !fits rules₁₄ ms) = true :=
  all_pieces _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The 17 classes of the shapes**, with 152 patterns. -/
theorem ledger₂ : byShapes.map (part shaped) = [12, 12, 4, 4, 12, 12, 6, 6, 12, 12, 4, 12, 12, 12, 12, 4, 4].map fun n => (n, n) := by
  decide +kernel

/-- **The five classes of the group**, with 108 patterns. -/
theorem ledger₃ : byGroup.map (part grouped) = [24, 12, 24, 24, 24].map fun n => (n, n) := by decide +kernel

/-- **No pattern falls to two of these parts**: the group refuses none of the first 18 classes, and the shapes none of the other six. -/
theorem no_overlap : ((byOrders ++ byShapes).map (part grouped)).all (Nat.beq ·.2 0) = true ∧
    ((byOrders ++ byGroup).map (part shaped)).all (Nat.beq ·.2 0) = true := by decide +kernel

/-- **So the joined test refuses 266 patterns in 23 classes**, before it looks at known faces. -/
theorem ledger : ((byOrders ++ byShapes ++ byGroup).flatMap patternsOf).length = 266 ∧
    (byOrders ++ byShapes ++ byGroup).length = 23 := by decide +kernel

/-- **The test refuses each of them.** -/
theorem refused : ∀ ls ∈ byOrders ++ byShapes ++ byGroup, ∀ ms ∈ patternsOf ls, joined ms = true := fun ls hl ms hm => by
  have all {P : List (List Bool) → Bool} {cs : List (List (List Nat))} {ns : List Nat} (h : cs.map (part P) = ns.map fun n => (n, n))
      (hl : ls ∈ cs) : P ms = true := by
    obtain ⟨n, _, e⟩ := List.mem_map.mp (h ▸ List.mem_map_of_mem hl : part P ls ∈ ns.map fun n => (n, n))
    exact (List.length_filter_eq_length_iff.mp ((congrArg (·.2) e).symm.trans (congrArg (·.1) e))) ms hm
  unfold joined
  rcases List.mem_append.mp hl with hl | hl
  · rcases List.mem_append.mp hl with hl | hl
    · have h : (!fits rules₁₄ ms) = true := List.all_eq_true.mp ledger₁ ms (List.mem_flatMap.mpr ⟨ls, hl, hm⟩)
      rw [h]; rfl
    · rw [all ledger₂ hl, Bool.or_true]; rfl
  · rw [all ledger₃ hl, Bool.or_true]; rfl

/-! ## Controls -/

/-- **Old and new rules leave a class separately.** -/
theorem apart_both : fits REP195.rules REP205.torn = true ∧ fits three REP205.torn = true := by decide +kernel

/-- **They refuse it together.** -/
theorem together : fits rules₁₄ REP205.torn = false := by decide +kernel

theorem edge_ext : ∀ {l l' : List Orders.Edge}, l.map (fun e => (e.i, e.j, e.seconds)) = l'.map (fun e => (e.i, e.j, e.seconds)) → l = l'
  | [], [], _ => rfl
  | ⟨_, _, _⟩ :: _, ⟨_, _, _⟩ :: _, h => by
    obtain ⟨a, b⟩ := List.cons.inj h
    cases a; rw [edge_ext b]

/-- The faces of this class need just one old rule and one new one. -/
theorem same_edges : edges rules₁₄ REP205.torn = edges [REP205.old, REP205.new] REP205.torn := edge_ext (by decide +kernel)

/-- **With an order of its own for each face the class would pass.** So each list must have one order in all faces. -/
theorem one_order : (edges rules₁₄ REP205.torn).length = 5 ∧ (edges rules₁₄ REP205.torn).all (REP195.alone REP205.torn) = true := by
  rw [same_edges]
  exact ⟨(List.length_map _).symm.trans (congrArg List.length REP205.conflict.1), REP205.conflict.2.1⟩

/-- **The new rules are the same backwards**: with both lists reversed, the second one is still allowed. -/
theorem both_ways : (three.all fun r => r.seconds.all fun q => r.seconds.contains (label (List.range r.a).reverse q.reverse)) = true := by
  decide +kernel

/-- **Two lists with the same five fields can change places**: with the second one as the first, the order is still allowed. -/
theorem lists_closed : (REP207.survivors.all fun q => REP207.survivors.contains (label q (List.range 5))) = true := by decide +kernel

/-- It isn't always the same order. -/
theorem not_same : (REP207.survivors.filter fun q => !Absent.same (label q (List.range 5)) q).length = 8 := by decide +kernel

/-- **A short list has a line and five rings**, and step REP202's class has to fail in all six. -/
theorem line_and_ring : REP202.ways (REP202.shorts REP202.twelve) = (none, 3) :: (List.range 5).map fun k => (some k, 3) := by decide +kernel

/-- **A ring does occur**: a table for three fields lacks one list, and its three pairs run in a ring. -/
theorem free_ring : Rest.Surplus [[], [0, 1], [1, 2], [2, 0], [0, 2, 1], [1, 0, 2]] [0, 1, 2] [[0, 1, 2]] := REP202.ring_occurs

/-- **The test doesn't refuse everything**: here each part says nothing, known faces included. -/
theorem passes : (fun ms => (fits rules₁₄ ms, shaped ms, grouped ms, excludes rules₁₄ ms)) (REP197.of [3, 3, 5, 6, 13, 15, 15]) =
    (true, false, false, false) := by decide +kernel

/-- **An example**: no table has absent lists with the fields `01356`, `02456`, `1256` and `3456`, in any orders and with any names. -/
theorem example_class {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α} (E : Extras ws xs rs) (hx : xs.Nodup)
    (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs) :
    pattern ys rs ∉ patternsOf [[0, 1, 3, 5, 6], [0, 2, 4, 5, 6], [1, 2, 5, 6], [3, 4, 5, 6]] := fun h =>
  Bool.false_ne_true ((not_joined E hx h₇ h₄ ne hy).symm.trans (refused _ (.head _) _ h))

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP220.three_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.three_known
/-- info: 'Cleap.Tests.REP220.known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.known
/-- info: 'Cleap.Tests.REP220.apart' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.apart
/-- info: 'Cleap.Tests.REP220.not_joined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.not_joined
/-- info: 'Cleap.Tests.REP220.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.remains
/-- info: 'Cleap.Tests.REP220.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.exact
/-- info: 'Cleap.Tests.REP220.all_pieces' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.all_pieces
/-- info: 'Cleap.Tests.REP220.ledger₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.ledger₁
/-- info: 'Cleap.Tests.REP220.ledger₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.ledger₂
/-- info: 'Cleap.Tests.REP220.ledger₃' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.ledger₃
/-- info: 'Cleap.Tests.REP220.no_overlap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.no_overlap
/-- info: 'Cleap.Tests.REP220.ledger' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.ledger
/-- info: 'Cleap.Tests.REP220.refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.refused
/-- info: 'Cleap.Tests.REP220.apart_both' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.apart_both
/-- info: 'Cleap.Tests.REP220.together' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.together
/-- info: 'Cleap.Tests.REP220.edge_ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.edge_ext
/-- info: 'Cleap.Tests.REP220.same_edges' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.same_edges
/-- info: 'Cleap.Tests.REP220.one_order' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.one_order
/-- info: 'Cleap.Tests.REP220.both_ways' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.both_ways
/-- info: 'Cleap.Tests.REP220.lists_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.lists_closed
/-- info: 'Cleap.Tests.REP220.not_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.not_same
/-- info: 'Cleap.Tests.REP220.line_and_ring' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.line_and_ring
/-- info: 'Cleap.Tests.REP220.free_ring' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.free_ring
/-- info: 'Cleap.Tests.REP220.passes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.passes
/-- info: 'Cleap.Tests.REP220.example_class' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP220.example_class

end Cleap.Tests.REP220
