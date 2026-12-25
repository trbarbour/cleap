import Cleap.Bridge.REP19Label
import Cleap.Tests.REP4Map

/-!
# Cleap.Tests.REP19Label: one finished branch, its log in two orders (step REP19)

The controls of doc/TASK-LEAN-PARALLEL-501.md, "REP19", on the leaf check and the search as they are. The radius is 1, so a
column is tried from 0 to 1. `p n` is the unknown with the path `[n]`, and every unknown is a number.
-/

namespace Cleap.Tests.REP19Label

open KicsLean KicsLean.Linear KicsLean.DecisionMap
open Cleap.REP10 (SameBranch)
open Cleap.REP19
open Cleap.Tests.REP4Map (p)

def nums : TypingCtx := fun _ => some (.data .nat)
def at' (f : Nat) (D : DecisionMap) (A : AtomLog) : Option BLabel := label nums 1 f ⟨D, A⟩

/-- `p n ≤ k`, `p n ≥ k`, `2 · p n = 2`, and `p a + 1 ≤ p b`. -/
def le (n : Nat) (k : Int) : LinAtom := ⟨[(p n, 1)], -k, .le⟩
def ge (n : Nat) (k : Int) : LinAtom := ⟨[(p n, -1)], k, .le⟩
def one (n : Nat) : LinAtom := ⟨[(p n, 2)], -2, .eq⟩
def lt (a b : Nat) : LinAtom := ⟨[(p a, 1), (p b, -1)], 1, .le⟩

/-! ## The order of the log changes the label -/

/-- `2x = 2`, which the solver doesn't read as a bound, and `y ≤ 1`. -/
def log : AtomLog := [(p 8, one 0), (p 9, le 1 1)]
theorem same : SameAtoms ⟨[], log⟩ ⟨[], log.reverse⟩ := .of_perm [] (List.reverse_perm log).symm
theorem related : SameBranch ⟨[], log⟩ ⟨[], log.reverse⟩ :=
  ⟨⟨wellScoped_sound (by decide), wellScoped_sound (by decide), fun _ _ => .rfl⟩, by decide, by decide, fun g => by
    simp only [log, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.lookup]
    by_cases h : g = p 8
    · subst h; rfl
    · by_cases k : g = p 9
      · subst k; rfl
      · rw [beq_false_of_ne h, beq_false_of_ne k]⟩

/-- **Columns**: they follow the log, so the two stores try the unknowns in different orders. -/
example : AtomLog.cols log = [p 0, p 1] ∧ AtomLog.cols log.reverse = [p 1, p 0] := by decide
/-- The table keeps the **last** occurrence of a repeated reference, not the first. -/
example : AtomLog.refs [(p 7, lt 0 1), (p 8, lt 1 0)] = [p 0, p 1, p 1, p 0] ∧
    AtomLog.cols [(p 7, lt 0 1), (p 8, lt 1 0)] = [p 1, p 0] := by decide

/-- **The counterexample.** Nothing at credit 0. One order finds the point with 5 calls, and not with 4. The other needs 7, and 6
aren't enough. So at the credits 5 and 6 one label is witnessed and the other unresolved. -/
theorem order_matters :
    at' 0 [] log = some .unresolved ∧ at' 0 [] log.reverse = some .unresolved ∧
    at' 4 [] log = some .unresolved ∧ at' 4 [] log.reverse = some .unresolved ∧
    at' 5 [] log = some .unresolved ∧ at' 5 [] log.reverse = some (.witnessed [0, 1]) ∧
    at' 6 [] log = some .unresolved ∧ at' 6 [] log.reverse = some (.witnessed [0, 1]) ∧
    at' 7 [] log = some (.witnessed [1, 0]) ∧ at' 7 [] log.reverse = some (.witnessed [0, 1]) := by decide +kernel
/-- The sufficient credit that the theorems use is 50 for both, so it isn't sharp. -/
example : enough nums 1 ⟨[], log⟩ = 50 ∧ enough nums 1 ⟨[], log.reverse⟩ = 50 := by decide +kernel

/-- **The whole exploration costs 9 calls in one order and 11 in the other**, and the cheaper one finds its point later. (The value
2 of `x` is given up at once, and it matters whether `y` was split before.) -/
def spent (A : AtomLog) : Option Nat := (store nums ⟨[], A⟩).map fun Γ => 50 - (solveW (refSolverC intervalCloser 1) 50 50 Γ).2
example : spent log = some 9 ∧ spent log.reverse = some 11 := by decide +kernel

/-- Validity, from the search's own checks. -/
theorem valid {b : Branch} (w : b.map.wellScoped = true) (c : compatibleB nums b.map = true)
    (r : b.log.all (fun e => e.2.refsOK nums b.map) = true) (k : (b.log.map Prod.fst).Nodup) : b.Valid nums :=
  ⟨wellScoped_sound w, (compatibleB_iff _ _).mp c, fun e m x h => LinAtom.refsOK_spec (List.all_eq_true.mp r e m) x h, k⟩
/-- So the theorems about valid branches apply: from credit 50 on, both are witnessed at every credit. -/
theorem settled (f : Nat) (h : 50 ≤ f) : Witnessed nums 1 f ⟨[], log⟩ ∧ Witnessed nums 1 f ⟨[], log.reverse⟩ := by
  have e : enough nums 1 ⟨[], log⟩ = 50 ∧ enough nums 1 ⟨[], log.reverse⟩ = 50 := by decide +kernel
  have w : Witnessed nums 1 7 ⟨[], log⟩ := ⟨_, order_matters.2.2.2.2.2.2.2.2.1⟩
  have v : (⟨[], log⟩ : Branch).Valid nums := valid (by decide) (by decide) (by decide) (by decide)
  have v' : (⟨[], log.reverse⟩ : Branch).Valid nums := valid (by decide) (by decide) (by decide) (by decide)
  have x := same.found (e.2 ▸ h) w
  exact ⟨found_same related.symm v' v (e.1 ▸ h) x, x⟩

/-- The same guards in the other order, in a program. -/
def guards (A : AtomLog) : N.L := A.foldr (fun e t => .guard e.1 (.atom e.2) t) .zero
def run (f : Nat) (t : N.L) : List BLabel × Bool :=
  let r := searchB nums (refSolverC intervalCloser 1) f t 20
  (r.candidates.map (·.label), r.exhaustive)
/-- **The search reaches both**, and a client sees it: at the same credit one round is exhaustive and the other isn't. -/
theorem search_sees : run 5 (guards log) = ([.witnessed [0, 1]], true) ∧ run 5 (guards log.reverse) = ([.unresolved], false) := by
  decide +kernel

/-! ## Another point -/

/-- `x + y = 1`, `x ≤ 1`, `y ≤ 1`. -/
def sum : LinAtom := ⟨[(p 0, 1), (p 1, 1)], -1, .eq⟩
def pair : AtomLog := [(p 7, sum), (p 8, le 0 1), (p 9, le 1 1)]
def pair' : AtomLog := [(p 7, sum), (p 9, le 1 1), (p 8, le 0 1)]
/-- **At one credit both are witnessed, by different points**: `x = 0, y = 1` and `y = 0, x = 1`. The vectors look equal, because the
columns differ too. -/
theorem other_point : at' 4 [] pair = some (.witnessed [0, 1]) ∧ at' 4 [] pair' = some (.witnessed [0, 1]) ∧
    AtomLog.cols pair = [p 0, p 1] ∧ AtomLog.cols pair' = [p 1, p 0] := by decide +kernel
/-- **Each point is good for both logs**, when it is read by names, as `replay_checked` says for every valid branch. -/
theorem replayed :
    moved ⟨[], pair⟩ ⟨[], pair'⟩ [0, 1] = [1, 0] ∧ moved ⟨[], pair'⟩ ⟨[], pair⟩ [0, 1] = [1, 0] ∧
    checkModel (AtomLog.toAtoms pair) [0, 1] = true ∧ checkModel (AtomLog.toAtoms pair') [1, 0] = true ∧
    checkModel (AtomLog.toAtoms pair') [0, 1] = true ∧ checkModel (AtomLog.toAtoms pair) [1, 0] = true := by decide
/-- **Read by position it can fail**: the first counterexample's point `[0, 1]` belongs to the reversed log. -/
theorem not_by_position : checkModel (AtomLog.toAtoms log) [0, 1] = false ∧
    moved ⟨[], log.reverse⟩ ⟨[], log⟩ [0, 1] = [1, 0] ∧ checkModel (AtomLog.toAtoms log) [1, 0] = true := by decide

/-! ## The order of rows alone -/

/-- The atoms `x + y = 1` and `x ≤ y + 1` have the same columns in either order. -/
def rows' : AtomLog := [(p 7, sum), (p 8, ⟨[(p 0, 1), (p 1, -1)], -1, .le⟩)]
example (f : Nat) : at' f [] rows' = at' f [] rows'.reverse :=
  label_rows nums 1 f (List.reverse_perm rows').symm (by decide) (by decide)

/-! ## Contradictions -/

/-- `x ≤ 0`, `x ≥ 1`, `y ≤ 1`: dropped in both orders by the first call. -/
def clash : AtomLog := [(p 7, le 0 0), (p 8, ge 0 1), (p 9, le 1 1)]
theorem contradiction : at' 0 [] clash = some .unresolved ∧ at' 0 [] clash.reverse = some .unresolved ∧
    at' 1 [] clash = none ∧ at' 1 [] clash.reverse = none := by decide +kernel

/-- **A cycle** `x < y < x` has no model, but no pair of its atoms shows it. It stays unresolved in both orders, at every credit. -/
def cycle : AtomLog := [(p 7, lt 0 1), (p 8, lt 1 0)]
theorem not_witnessed {D : DecisionMap} {A : AtomLog} {Γ : List Atom} (n : A ≠ []) (e : store nums ⟨D, A⟩ = some Γ)
    (h : ∀ ρ, ¬ Models ρ Γ) (f : Nat) : ¬ Witnessed nums 1 f ⟨D, A⟩ := fun w => by
  rcases witnessed_inBox w with w | ⟨Δ, e', ρ, m, _⟩
  · exact n w
  · cases e.symm.trans e'; exact h ρ m
theorem unresolved_of {b : Branch} {f : Nat} (d : label nums 1 f b ≠ none) (w : ¬ Witnessed nums 1 f b) :
    label nums 1 f b = some .unresolved := by
  match h : label nums 1 f b with
  | none => exact absurd h d
  | some .unresolved => rfl
  | some (.witnessed m) => exact absurd ⟨m, h⟩ w
/-- Not dropped at credit 1 is not dropped at any. -/
theorem kept {b : Branch} (h : label nums 1 1 b ≠ none) (f : Nat) : label nums 1 f b ≠ none := fun d => by
  obtain ⟨n, Γ, e, _, x⟩ := label_dropped.mp d
  exact h (label_dropped.mpr ⟨n, Γ, e, Nat.one_pos, x⟩)
theorem cycle_unresolved (f : Nat) : at' f [] cycle = some .unresolved ∧ at' f [] cycle.reverse = some .unresolved := by
  have no : ∀ g, ¬ Witnessed nums 1 g ⟨[], cycle⟩ := not_witnessed (by decide) (Γ := _) rfl fun ρ m => by
    have a := m (AtomLog.toAtoms cycle)[0] (by decide)
    have b := m (AtomLog.toAtoms cycle)[1] (by decide)
    simp only [show (AtomLog.toAtoms cycle)[0] = .le ⟨[-1, 1], 1⟩ by decide, show (AtomLog.toAtoms cycle)[1] = .le ⟨[1, -1], 1⟩ by decide,
      Atom.holds, Lin.eval, dot] at a b
    omega
  have s : SameAtoms ⟨[], cycle.reverse⟩ ⟨[], cycle⟩ := .of_perm [] (List.reverse_perm cycle)
  exact ⟨unresolved_of (kept (by decide +kernel) f) (no f), unresolved_of (kept (by decide +kernel) f)
    fun w => no _ (s.found (Nat.le_refl _) w)⟩

/-- **A cycle of aliases** isn't a well-scoped map, so no theorem about models applies, though `SameAtoms` still does. -/
def loop : DecisionMap := [(p 0, .alias (p 1)), (p 1, .alias (p 0))]
example (f : Nat) : label nums 1 f ⟨loop, log⟩ = none ↔ label nums 1 f ⟨loop, log.reverse⟩ = none :=
  (SameAtoms.of_perm loop (List.reverse_perm log).symm).dropped nums 1 f

/-! ## Unused unknowns -/

/-- An unknown that only the map mentions costs nothing. One that an atom mentions with the coefficient 0 is a column, and costs a
call for each value tried. -/
theorem unused : at' 3 [(p 5, .ctor 0 0)] [(p 8, le 0 1)] = at' 3 [] [(p 8, le 0 1)] ∧
    at' 2 [] [(p 8, le 0 1)] = some (.witnessed [0]) ∧
    at' 2 [] [(p 8, ⟨[(p 0, 1), (p 1, 0)], -1, .le⟩)] = some .unresolved ∧
    at' 3 [] [(p 8, ⟨[(p 0, 1), (p 1, 0)], -1, .le⟩)] = some (.witnessed [0, 0]) := by decide +kernel

/-! ## Repeated keys -/

/-- **Outside REP10's premises**: one key with two atoms. Lookups agree with the log that has only the first, but the leaf check
reads every atom, so one is dropped and the other witnessed. -/
def twice : AtomLog := [(p 7, le 0 0), (p 7, ge 0 1)]
theorem repeated_key : (∀ g, List.lookup g twice = List.lookup g [(p 7, le 0 0)]) ∧
    at' 9 [] twice = none ∧ at' 9 [] twice.reverse = none ∧ at' 9 [] [(p 7, le 0 0)] = some (.witnessed [0]) := by
  refine ⟨fun g => ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp only [twice, List.lookup]
  split <;> rfl

/-! ## Maps that differ, the log being the same -/

def zero : Decision := .ctor 0 0
/-- `x - y + z ≤ -1`. -/
def three : AtomLog := [(p 8, ⟨[(p 0, 1), (p 1, -1), (p 2, 1)], 1, .le⟩)]
def linked : DecisionMap := [(p 0, .alias (p 1)), (p 1, zero)]
def apart : DecisionMap := [(p 0, zero), (p 1, zero)]
theorem linked_apart : SameBranch ⟨linked, three⟩ ⟨apart, three⟩ :=
  ⟨⟨wellScoped_sound (by decide), wellScoped_sound (by decide), fun σ _ => by
    simp only [Sat, linked, apart, zero, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Decision.holds_alias_iff]
    exact ⟨fun ⟨a, b⟩ => ⟨by simp only [Decision.holds] at b ⊢; rw [a]; exact b, b⟩, fun ⟨a, b⟩ => ⟨by
      simp only [Decision.holds] at a b
      obtain ⟨as, ea, la⟩ := GTerm.ctorIs_iff.mp a
      obtain ⟨bs, eb, lb⟩ := GTerm.ctorIs_iff.mp b
      rw [ea, eb, List.eq_nil_of_length_eq_zero la, List.eq_nil_of_length_eq_zero lb], b⟩⟩⟩, by decide, by decide, fun _ => rfl⟩
/-- **REP10's relation doesn't keep dropping.** Where `x` is an alias of `y`, the two cancel, and what is left is `z ≤ -1`, which
the solver refutes. Where both are zero they are two columns, and it never does. -/
theorem dropped_or_not (f : Nat) : at' (f + 1) linked three = none ∧ at' f apart three = some .unresolved := by
  refine ⟨?_, unresolved_of (kept (by decide +kernel) f) (not_witnessed (by decide) (Γ := _) rfl (fun ρ m => ?_) f)⟩
  · obtain ⟨n, Γ, e, _, x⟩ := label_dropped.mp (show label nums 1 1 ⟨linked, three⟩ = none by decide +kernel)
    exact label_dropped.mpr ⟨n, Γ, e, Nat.succ_pos _, x⟩
  · have at0 := m (.le ⟨[1, -1, 1], 1⟩) (by decide)
    have at1 := m (.eq ⟨[1], 0⟩) (by decide)
    have at2 := m (.eq ⟨[0, 1], 0⟩) (by decide)
    have at3 := m (.le ⟨[0, 0, -1], 0⟩) (by decide)
    simp only [Atom.holds, Lin.eval, dot] at at0 at1 at2 at3
    omega
/-- Both are valid, so whatever one label is, the other is never opposed. -/
example (f f' : Nat) : ¬ (at' f linked three = none ∧ Witnessed nums 1 f' ⟨apart, three⟩) := fun h =>
  never_opposed linked_apart (valid (by decide) (by decide) (by decide) (by decide))
    (valid (by decide) (by decide) (by decide) (by decide)) h.1 h.2
/-- The search reaches both: one round has no candidate, the other an unresolved one. -/
def bound (D : Binds) (A : AtomLog) : N.L := D.foldr (fun e t => .guard (.arg 7 e.1) (.bind [e]) t) (guards A)
theorem search_drops : run 9 (bound linked three) = ([], true) ∧ run 9 (bound apart three) = ([.unresolved], false) := by decide +kernel

/-- **The direction of an alias.** `x` is the successor of `c`, and `c` and `y` are aliases, one way or the other. Only one
direction gives `y` a column, and that costs credit. -/
def c : ID := .arg 0 (p 0)
def toward : DecisionMap := [(p 0, .ctor 1 1), (c, .alias (p 1))]
def away : DecisionMap := [(p 0, .ctor 1 1), (p 1, .alias c)]
theorem direction : at' 7 away [(p 8, le 0 1)] = some .unresolved ∧ at' 8 away [(p 8, le 0 1)] = some (.witnessed [1, 0]) ∧
    at' 16 toward [(p 8, le 0 1)] = some .unresolved ∧ at' 17 toward [(p 8, le 0 1)] = some (.witnessed [1, 0, 0]) := by
  decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.REP19.dropped_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.dropped_iff
/-- info: 'Cleap.REP19.found_settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.found_settled
/-- info: 'Cleap.REP19.rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.rows
/-- info: 'Cleap.REP19.single_of_dot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.single_of_dot
/-- info: 'Cleap.REP19.Renames.crossing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.Renames.crossing
/-- info: 'Cleap.REP19.label_dropped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.label_dropped
/-- info: 'Cleap.REP19.label_settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.label_settled
/-- info: 'Cleap.REP19.label_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.label_rows
/-- info: 'Cleap.REP19.SameAtoms.dropped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.SameAtoms.dropped
/-- info: 'Cleap.REP19.SameAtoms.found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.SameAtoms.found
/-- info: 'Cleap.REP19.inBox_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.inBox_iff
/-- info: 'Cleap.REP19.found_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.found_same
/-- info: 'Cleap.REP19.never_opposed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.never_opposed
/-- info: 'Cleap.REP19.replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.replay
/-- info: 'Cleap.REP19.replay_checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP19.replay_checked
/-- info: 'Cleap.Tests.REP19Label.order_matters' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Tests.REP19Label.order_matters
/-- info: 'Cleap.Tests.REP19Label.settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP19Label.settled
/-- info: 'Cleap.Tests.REP19Label.search_sees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP19Label.search_sees
/-- info: 'Cleap.Tests.REP19Label.other_point' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Tests.REP19Label.other_point
/-- info: 'Cleap.Tests.REP19Label.replayed' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Tests.REP19Label.replayed
/-- info: 'Cleap.Tests.REP19Label.contradiction' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Tests.REP19Label.contradiction
/-- info: 'Cleap.Tests.REP19Label.cycle_unresolved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP19Label.cycle_unresolved
/-- info: 'Cleap.Tests.REP19Label.unused' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Tests.REP19Label.unused
/-- info: 'Cleap.Tests.REP19Label.repeated_key' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Tests.REP19Label.repeated_key
/-- info: 'Cleap.Tests.REP19Label.dropped_or_not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP19Label.dropped_or_not
/-- info: 'Cleap.Tests.REP19Label.search_drops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP19Label.search_drops
/-- info: 'Cleap.Tests.REP19Label.direction' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Tests.REP19Label.direction

end Cleap.Tests.REP19Label
