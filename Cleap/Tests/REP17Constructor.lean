import Cleap.Bridge.REP17Constructor
import Cleap.Tests.GeneratedTrace
import Cleap.Tests.REP3Boundary

/-!
# Cleap.Tests.REP17Constructor: generated programs that look at a pair and use neither field (step REP17)

doc/TASK-LEAN-PARALLEL-501.md, REP17; `Cleap/Bridge/REP17Constructor.lean`. The terms, labels and tables of places are
written here by hand. Every statement with a level `n` is for every level.
-/

namespace Cleap.Tests.REP17Constructor

open Cleap.Trace Cleap.Trace.Demand Cleap.Trace.Obs Cleap.Trace.Seen Cleap.Trace.Constructor Cleap.Tests.TraceCount
open KicsLean (DecisionMap Flags ID NonDet Normalize Program Result Supply searchAt)

/-! ## The queries -/

@[logic] def coin : Bool := false <|> true

/-- The diagonal: one shared choice in both fields. -/
@[logic] def diagQ : Bool := let x := coin; match (x, x) with | (_, _) => false
/-- A choice between two pairs. -/
@[logic] def pairsQ : Bool := match (false, false) <|> (true, true) with | (_, _) => false
/-- A choice in a field that isn't used. -/
@[logic] def fieldQ : Bool := match (false <|> true, false) with | (_, _) => false
/-- A choice between two pairs, each with a choice in a field. -/
@[logic] def nestQ : Bool := match (false <|> true, true) <|> (false, false <|> true) with | (_, _) => false

/-- **A pattern that is a variable** demands nothing: the generator writes no function for it. -/
@[logic] def wildQ : Bool := match (false, false) <|> (true, true) with | _ => false
/-- **The wrong function**: it returns `false` too, and reads the first field on the way. -/
@[logic] def readQ : Bool := match (false <|> true, false) with | (x, _) => bif x then false else false
/-- An unknown pair. -/
@[logic] def freeQ : Bool := let p : Bool × Bool := free; match p with | (_, _) => false

def diagT : Tm [] Bits :=
  .letN (.choice 1 (.lit false) (.lit true)) (.letS (.call .here) (.pair (.var .here) (.var .here)))
def pairsT : Tm [] Bits := .choice 1 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit true))
def fieldT : Tm [] Bits := .pair (.choice 1 (.lit false) (.lit true)) (.lit false)
def nestT : Tm [] Bits := .choice 1 (.pair (.choice 2 (.lit false) (.lit true)) (.lit true))
  (.pair (.lit false) (.choice 3 (.lit false) (.lit true)))

/-! ## The generator keeps the test

The scrutinee stands in the lifted query as it was written, under a function of the query's own. -/

abbrev Pairs : Type := Prod.L _root_.Bool.L _root_.Bool.L
abbrev bitAt (i : ID) : _root_.Bool.L := Cleap.choice2 i (fun _ => .false) fun _ => .true
abbrev pairsL : Pairs := Cleap.choice2 (.prog [0]) (fun _ => .mk .false .false) fun _ => .mk .true .true
abbrev fieldL : Pairs := .mk (bitAt (.prog [0])) .false

example (n : Nat) : pairsQ.L n Supply.root = pairsQ.M1.L n (fun _ => .false) pairsL := rfl
example (n : Nat) : fieldQ.L n Supply.root = fieldQ.M1.L n (fun _ => .false) fieldL := rfl
example (n : Nat) (s : Supply) : wildQ.L n s = .false := rfl

/-- Which constants the text of a lifted query uses that belong to the query itself. -/
def own (q : Lean.Name) : Lean.Elab.Term.TermElabM (List Lean.Name) := do
  return ((← Lean.getConstInfo (q ++ `L)).value!.getUsedConstants.filter fun c => q.isPrefixOf c).toList

run_meta do
  let q (n : Lean.Name) := `Cleap.Tests.REP17Constructor ++ n
  for n in [`diagQ, `pairsQ, `fieldQ, `nestQ, `readQ, `freeQ] do
    unless (← (own (q n)).run') == [q n ++ `M1.L] do throwError "{n}: no test"
  unless (← (own (q `wildQ)).run') == [] do throwError "wildQ: a test"

/-- **Lean itself doesn't tell the two patterns apart**: as functions on ordinary pairs they are equal by computation. So
a generator that worked up to such equality could drop the demand. This one reads the program as it is written. -/
theorem same_in_lean : (fun p : Bool × Bool => match p with | (_, _) => false) = fun _ => false := rfl

/-! ## The five equations, at zero and at a successor -/

theorem diag_tests : ∀ n, Tests (diagQ.M1.L n fun _ => .false) :=
  reads_levels ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem pairs_tests : ∀ n, Tests (pairsQ.M1.L n fun _ => .false) :=
  reads_levels ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem field_tests : ∀ n, Tests (fieldQ.M1.L n fun _ => .false) :=
  reads_levels ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem nest_tests : ∀ n, Tests (nestQ.M1.L n fun _ => .false) :=
  reads_levels ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-- The arm as the generator hands it over. -/
abbrev pairsM (n : Nat) : Pairs → _root_.Bool.L := pairsQ.M1.L n fun _ => .false

/-- **Failure, cut, guard and choice**, for the actual function and any known pair below them. -/
theorem fail_case (n : Nat) (D : DecisionMap) : Normalize.probe D (pairsM n .fail) = .fail :=
  (pairs_tests n).obs_eq D (p := .fail) trivial
theorem cut_case (n : Nat) (D : DecisionMap) : Normalize.probe D (pairsM n .cut) = .cut :=
  (pairs_tests n).obs_eq D (p := .cut) trivial
theorem guard_case (n : Nat) (D : DecisionMap) (g : ID) (c : KicsLean.Constraint) (p : Pairs) :
    Normalize.probe D (pairsM n (.guard g c p)) = askGuard D c (Normalize.probe D (pairsM n p)) := by
  unfold pairsM
  rw [(pairs_tests n).guard, follow_bit.guard]
theorem choice_case (n : Nat) (D : DecisionMap) (i : ID) (ars : List Nat) (alts : Nat → Pairs) :
    Normalize.probe D (pairsM n (.choice i ars alts)) =
      askChoice D i ars fun k => Normalize.probe D (pairsM n (alts k)) := by
  unfold pairsM
  rw [(pairs_tests n).choice, follow_bit.choice]
/-- **No field is demanded**, whatever stands there: fields that fail, are cut, or are unknown. -/
theorem fields_free (n : Nat) (D : DecisionMap) (x y : _root_.Bool.L) :
    Normalize.probe D (pairsM n (.mk x y)) = .value .false := (pairs_tests n).obs_eq D (p := .mk x y) trivial

/-! ## Each query follows the constructor test of its source -/

theorem diag_follows (n : Nat) : SeenFollows (diagQ.L n Supply.root) diagT n := seenFollows_of_eq (diag_tests n) rfl
theorem pairs_follows (n : Nat) : SeenFollows (pairsQ.L n Supply.root) pairsT n := seenFollows_of_eq (pairs_tests n) rfl
theorem field_follows (n : Nat) : SeenFollows (fieldQ.L n Supply.root) fieldT n := seenFollows_of_eq (field_tests n) rfl
theorem nest_follows (n : Nat) : SeenFollows (nestQ.L n Supply.root) nestT n := seenFollows_of_eq (nest_tests n) rfl

/-- **The fields don't matter**, for this observer: `fieldQ` follows the test of a pair with quite other fields. -/
theorem other_fields (n : Nat) (e₁ e₂ : Tm [] Bit) : SeenFollows (fieldQ.L n Supply.root) (.pair e₁ e₂) n :=
  seenFollows_of_shown (field_tests n) (p := fieldL) trivial fun _ => .mk trivial

/-! ## What they report -/

/-- No place at all. -/
def noTable : ID → Option Nat := fun _ => none
/-- The one choice of `pairsQ`. -/
def pairsTable : ID → Option Nat
  | .prog [0] => some 1
  | _ => none
/-- The outer choice of `nestQ`. Its other two choices, `0` and `1`, are left out. -/
def nestTable : ID → Option Nat
  | .prog [2] => some 1
  | _ => none

/-- **A choice in a field needs no place**: a table without any covers `diagQ` and `fieldQ`. -/
theorem diag_covers (n : Nat) : Covers noTable diagT n := fun _ _ h => (List.not_mem_nil h).elim
theorem field_covers (n : Nat) : Covers noTable fieldT n := fun _ _ h => (List.not_mem_nil h).elim
theorem pairs_covers (n : Nat) : Covers pairsTable pairsT n
  | [] => ⟨rfl, rfl⟩
  | false :: _ => fun _ h => by cases List.mem_singleton.mp h; exact ⟨rfl, rfl⟩
  | true :: _ => fun _ h => by cases List.mem_singleton.mp h; exact ⟨rfl, rfl⟩
theorem nest_covers (n : Nat) : Covers nestTable nestT n
  | [] => ⟨rfl, rfl⟩
  | false :: _ => fun _ h => by cases List.mem_singleton.mp h; exact ⟨rfl, rfl⟩
  | true :: _ => fun _ h => by cases List.mem_singleton.mp h; exact ⟨rfl, rfl⟩

/-- **The diagonal**: the value at once, no event, and every alternative left. -/
theorem diag_report (n : Nat) (ks : List Bool) :
    reported noTable (diagQ.L n Supply.root) ks = some (.ok false [] ks) := (diag_follows n).report_eq (diag_covers n) ks
theorem field_report (n : Nat) (ks : List Bool) :
    reported noTable (fieldQ.L n Supply.root) ks = some (.ok false [] ks) := (field_follows n).report_eq (field_covers n) ks

/-- **The choice between two pairs**: it waits at place 1, or uses one alternative and leaves the others. -/
theorem pairs_waits (n : Nat) : reported pairsTable (pairsQ.L n Supply.root) [] = some (.need 1) :=
  (pairs_follows n).report_eq (pairs_covers n) []
theorem pairs_report (n : Nat) (k : Bool) (ks : List Bool) :
    reported pairsTable (pairsQ.L n Supply.root) (k :: ks) = some (.ok false [⟨1, k⟩] ks) :=
  ((pairs_follows n).report_eq (pairs_covers n) (k :: ks)).trans (by cases k <;> rfl)

/-- The outer choice only: the inner ones aren't asked for, and their alternatives stay. -/
theorem nest_waits (n : Nat) : reported nestTable (nestQ.L n Supply.root) [] = some (.need 1) :=
  (nest_follows n).report_eq (nest_covers n) []
theorem nest_report (n : Nat) (k : Bool) (ks : List Bool) :
    reported nestTable (nestQ.L n Supply.root) (k :: ks) = some (.ok false [⟨1, k⟩] ks) :=
  ((nest_follows n).report_eq (nest_covers n) (k :: ks)).trans (by cases k <;> rfl)

/-- **Two programs with different numbers and fields**, each with its own table: `seen_iff` takes their equal reports to
the sources, for REP9's test. -/
theorem pairs_nest : SAgree (.seen (up pairsT)) (.seen (up nestT)) :=
  (seen_iff (pairs_follows 0) (pairs_covers 0) (nest_follows 5) (nest_covers 5)).mp fun
    | [] => (pairs_waits 0).trans (nest_waits 5).symm
    | k :: ks => (pairs_report 0 k ks).trans (nest_report 5 k ks).symm

/-- **And two that REP9's test tells apart**, seen in the generated programs. The four tests of step REP5 don't
(`REP9Independent.needs_seen`). -/
theorem diag_pairs : ¬ SAgree (.seen (up diagT)) (.seen (up pairsT)) := fun h => by
  have := (seen_iff (diag_follows 0) (diag_covers 0) (pairs_follows 0) (pairs_covers 0)).mpr h []
  rw [diag_report, pairs_waits] at this
  cases this

/-! ### Wrong tables -/

/-- **A missing place**, for a choice that the constructor meets, is seen. -/
theorem missing (n : Nat) : ¬ Covers noTable pairsT n ∧ reported noTable (pairsQ.L n Supply.root) [] = none :=
  ⟨fun h => absurd (h []).1 nofun, by cases n <;> rfl⟩
/-- **A wrong place too**: with a table for another program the report isn't the source's. -/
theorem wrong_table (n : Nat) : ¬ ∀ ks, reported pairsTable (nestQ.L n Supply.root) ks =
    some (soutcome (srun (.seen (up nestT)) ks)) := fun h =>
  nomatch (((nest_follows n).report_iff.mp h) []).1

/-! ## Rounds, with enough nodes and with few -/

/-- The answers with their decisions as identity and alternative, the nodes, and the flags. -/
def shown (r : Result _root_.Bool.L) : List (Option Bool × List (ID × Bool)) × Nat × Flags :=
  (r.answers.map fun x => (Outputs.bit.read x.value, x.map.map fun d => (d.1, altOf d.2)), r.nodes, r.flags)

theorem same_shown {r : Result _root_.Bool.L} {s} (h : decide (shown r = s) = true) : shown r = s := of_decide_eq_true h

abbrev cut : Flags := { Flags.none with budgetCut := true }

theorem diag_level (n b : Nat) : searchAt diagQ.L n b = searchAt diagQ.L 0 b :=
  round_level diag_tests (p := .mk (bitAt (.prog [0, 0])) (bitAt (.prog [0, 0]))) trivial (fun _ => rfl) n 0 b
theorem pairs_level (n b : Nat) : searchAt pairsQ.L n b = searchAt pairsQ.L 0 b :=
  round_level pairs_tests (p := pairsL) (known_choice2 _ trivial trivial) (fun _ => rfl) n 0 b
theorem field_level (n b : Nat) : searchAt fieldQ.L n b = searchAt fieldQ.L 0 b :=
  round_level field_tests (p := fieldL) trivial (fun _ => rfl) n 0 b

/-- **One node is enough** where the constructor is there: one answer without a decision, and no flag. -/
theorem diag_round (n : Nat) : shown (searchAt diagQ.L n 1) = ([(some false, [])], 1, Flags.none) := by
  rw [diag_level n]; exact same_shown (by decide +kernel)
theorem field_round (n : Nat) : shown (searchAt fieldQ.L n 1) = ([(some false, [])], 1, Flags.none) := by
  rw [field_level n]; exact same_shown (by decide +kernel)
/-- **Three for the choice between pairs**, with two answers. -/
theorem pairs_round (n : Nat) : shown (searchAt pairsQ.L n 3) =
    ([(some false, [(.prog [0], false)]), (some false, [(.prog [0], true)])], 3, Flags.none) := by
  rw [pairs_level n]; exact same_shown (by decide +kernel)
/-- With one node it has no answer and the flag; with two, one answer and the flag. -/
theorem pairs_cut (n : Nat) : shown (searchAt pairsQ.L n 1) = ([], 1, cut) ∧
    shown (searchAt pairsQ.L n 2) = ([(some false, [(.prog [0], false)])], 2, cut) := by
  rw [pairs_level n, pairs_level n]
  exact ⟨same_shown (by decide +kernel), same_shown (by decide +kernel)⟩

/-! ## Programs with the same value and other demands -/

/-- **The constant**: `wildQ` returns `false` like `pairsQ`, and asks for nothing. -/
theorem wild_report (n : Nat) (ks : List Bool) :
    reported pairsTable (wildQ.L n Supply.root) ks = some (.ok false [] ks) := by cases ks <;> rfl
/-- So it isn't the constructor test of its source, at any level. -/
theorem wild_refuted (n : Nat) : ¬ SeenFollows (wildQ.L n Supply.root) pairsT n := fun h =>
  nomatch h 0 [] List.mem_cons_self
theorem wild_round (n : Nat) : shown (searchAt wildQ.L n 1) = ([(some false, [])], 1, Flags.none) :=
  (congrArg shown (search_level (P := wildQ.L) (n := n) (n' := 0) (fun _ => rfl) 1)).trans
    (same_shown (by decide +kernel))

/-- **Where the constructor is there already nothing tells the constant from the test**: `fieldQ` and a constant are in
step. So one example like this proves nothing about a function. -/
theorem constant_hidden (n : Nat) (D : DecisionMap) :
    Normalize.probe D (fieldQ.L n Supply.root) = Normalize.probe D (wildQ.L n Supply.root) :=
  (field_tests n).obs_eq D (p := fieldL) trivial

/-- A constant function has the equation for a written pair, and not the one for a choice. -/
theorem constant_not_tests : (∀ x y : _root_.Bool.L, (fun _ : Pairs => _root_.Bool.L.false) (.mk x y) = .false) ∧
    ¬ Tests fun _ : Pairs => _root_.Bool.L.false := ⟨fun _ _ => rfl, fun h => nomatch h.fail⟩

/-- **The wrong function**: `readQ` asks for the choice in the first field, which `fieldQ` never does. -/
theorem read_refuted (n : Nat) : ¬ SeenFollows (readQ.L n Supply.root) fieldT n := fun h => by
  have h := h 0 [] List.mem_cons_self
  cases n <;> exact nomatch h

/-- What it reports, computed at the levels 0 and 1: it waits, or uses an alternative that `fieldQ` leaves. -/
theorem read_report : ∀ n, n < 2 → reported pairsTable (readQ.L n Supply.root) [] = some (.need 1) ∧
    reported pairsTable (readQ.L n Supply.root) [true] = some (.ok false [⟨1, true⟩] []) ∧
    shown (searchAt readQ.L n 1) = ([], 1, cut) ∧ (shown (searchAt readQ.L n 3)).1.length = 2
  | 0, _ => ⟨rfl, by decide +kernel, same_shown (by decide +kernel), by decide +kernel⟩
  | 1, _ => ⟨rfl, by decide +kernel, same_shown (by decide +kernel), by decide +kernel⟩

/-! ## Whole pairs don't give the constructor -/

/-- **A pair that follows a term, under the generated test, need not follow the term's constructor test.** The diagonal
pair follows the choice between the two pairs as a whole, at every level. -/
theorem follows_not_enough (n : Nat) :
    Follows GeneratedTrace.out (gShared.L n Supply.root) REP3Boundary.diagonal n ∧
    ¬ SeenFollows (diagQ.M1.L n (fun _ => .false) (gShared.L n Supply.root)) REP3Boundary.diagonal n := by
  refine ⟨fun d D hD => ?_, fun h => ?_⟩
  · rw [← (REP3Boundary.diagonal_agrees n D).1]
    exact GeneratedTrace.shared_follows n d D hD
  · have h := h 0 [] List.mem_cons_self
    cases n <;> exact nomatch h

/-! ## An unknown pair

`Known` is a premise of everything above. The generated function has a case for an unknown pair that depends on the
level, and no closed term of the source language gives one. -/

theorem free_unknown : ¬ Known (.hole (.prog [0]) : Pairs) := id
/-- At level zero it asks for the pair, and is cut once it is decided. -/
theorem free_zero (D : DecisionMap) :
    Normalize.probe D (freeQ.L 0 Supply.root) = askChoice D (.prog [0]) [2] fun _ => .cut :=
  (follow_bit.choice D (.prog [0]) [2] _).trans (askChoice_sole rfl)
/-- From level one on it opens the pair: one decision with two fields, and the fields stay unknown. -/
theorem free_succ (n : Nat) (D : DecisionMap) :
    Normalize.probe D (freeQ.L (n + 1) Supply.root) = askChoice D (.prog [0]) [2] fun _ => .value .false :=
  (follow_bit.choice D (.prog [0]) [2] _).trans (askChoice_sole (by cases n <;> rfl))

/-- The round at zero has no answer, after two nodes, and the flag for a cut; from level one on there is one answer. -/
theorem free_rounds (n : Nat) :
    shown (searchAt freeQ.L 0 5) = ([], 2, { Flags.none with narrowingCut := true }) ∧
    shown (searchAt freeQ.L (n + 1) 5) = ([(some false, [(.prog [0], false)])], 2, Flags.none) := by
  rw [search_level (P := freeQ.L) (n := n + 1) (n' := 1) (fun D => (free_succ n D).trans (free_succ 0 D).symm) 5]
  exact ⟨same_shown (by decide +kernel), same_shown (by decide +kernel)⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP17Constructor.pairs_nest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pairs_nest
/-- info: 'Cleap.Tests.REP17Constructor.pairs_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pairs_round
/-- info: 'Cleap.Tests.REP17Constructor.nest_follows' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms nest_follows
/-- info: 'Cleap.Tests.REP17Constructor.follows_not_enough' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms follows_not_enough

end Cleap.Tests.REP17Constructor
