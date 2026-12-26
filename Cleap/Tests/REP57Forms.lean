import Cleap.Bridge.REP57Rename

/-!
# Cleap.Tests.REP57Forms: normal forms of constraints on bits, compared and renamed (step REP57)

doc/TASK-LEAN-AFTER-754.md, "REP57"; `Cleap/Bridge/REP57Normal.lean`, `Cleap/Bridge/REP57Rename.lean`. There are four unknowns: a
bit `b`, `t : none | two _ _`, a bit `c` and `u : none | two _ _`. The places in order are `b`, `t.1`, `t.2`, `c`, `u.1`, `u.2`.
-/

namespace Cleap.Tests.REP57Forms

open Cleap.REP37 (Two Kind Inputs Var)
open Cleap.REP48 Cleap.REP57
set_option maxRecDepth 4000

abbrev Four : List Kind := [.bit, .two, .bit, .two]

def b : Pos Four := .bit .here
def t : Var Four .two := .there .here
def c : Pos Four := .bit (.there (.there .here))
def u : Var Four .two := .there (.there (.there .here))

def row (e₁ : Term Four) (e₂ : Entry Four .two) (e₃ : Term Four) (e₄ : Entry Four .two) : Pat Four :=
  .cons (.bit e₁) (.cons e₂ (.cons (.bit e₃) (.cons e₄ .nil)))

theorem order : places Four = [b, .fst t, .snd t, c, .fst u, .snd u] := rfl

/-- The solutions, read off the list of all inputs: the comparison that uses no pattern. -/
def table {Δ : List Kind} (cs : List (Con Δ)) : List Bool := (Inputs.all Δ).map fun ρ => cs.all (sat ρ)

theorem table_iff {Δ : List Kind} (cs cs' : List (Con Δ)) : table cs = table cs' ↔ ∀ ρ, cs.all (sat ρ) = cs'.all (sat ρ) :=
  List.map_inj_left.trans ⟨fun h ρ => h ρ (Inputs.mem_all ρ), fun h ρ _ => h ρ⟩

/-- **A client that sees only the two normal forms** decides what the tables say. -/
theorem client {Δ : List Kind} (cs cs' : List (Con Δ)) : sameSolutions cs cs' = decide (table cs = table cs') :=
  Bool.eq_iff_iff.mpr ((sameSolutions_iff cs cs').trans ((table_iff cs cs').symm.trans decide_eq_true_iff.symm))

/-! ## The same solutions -/

/-- **Reordered equalities.** REP48's patterns differ, and the normal forms don't. -/
def chain : List (Con Four) := [.eq b c, .eq c (.fst t), .eq (.fst t) (.snd t)]
def chain' : List (Con Four) := [.eq (.snd t) (.fst t), .eq (.fst t) c, .eq c (.snd t), .eq c b]
theorem before : normalise chain ≠ normalise chain' := by decide
theorem chain_normal : normal chain = some (row (.name b) (.two (.name b) (.name b)) (.name b) .open) := rfl
theorem chain_same : normal chain' = normal chain := by decide
theorem chain_table : table chain' = table chain := by decide

/-- **A class that begins at a later place**, and what a client reads off it. -/
def late : List (Con Four) := [.eq (.snd u) c, .eq c (.snd t)]
theorem late_normal : normal late
    = some (row (.name b) (.two (.name (.fst t)) (.name (.snd t))) (.name (.snd t)) (.two (.name (.fst u)) (.name (.snd t))))
        := rfl
theorem late_read : (normal late).map (fun P => (names P, (names P).map (members P), opens P))
    = some ([b, .fst t, .snd t, .fst u], [[b], [.fst t], [.snd t, c, .snd u], [.fst u]], []) := rfl
theorem late_count : ((Inputs.all Four).countP fun ρ => late.all (sat ρ)) = 2 ^ 4 * 5 ^ 0 := by decide

/-- **Open inputs**, in order. -/
theorem opens_read : (normal [.eq c b]).map (fun P => (names P, opens P)) = some ([b], [t, u]) := rfl

/-- **Inactive fields.** The bits of an unknown that is `none` are no places of the pattern, so they name nothing. -/
theorem inactive : (normal [.isNone t, .eq c (.snd u)]).map (fun P => (names P, P.at (.fst t), P.at (.snd t)))
    = some ([b, c, .fst u], none, none) := rfl

/-- **Duplicate literals**, and a literal that reaches a place through an equality. -/
theorem literals : normal [.lit b true, .lit b true, .eq c b] = normal [.lit c true, .lit b true]
    ∧ normal [.lit b true, .eq c b] = some (row (.lit true) .open (.lit true) .open) := ⟨rfl, rfl⟩

/-- An equality of a place with itself says that the unknown is `two`. For a bit it says nothing. -/
theorem reflexive : normal [.eq (.fst t) (.fst t)] = normal [.isTwo t] ∧ normal [.eq b b] = normal ([] : List (Con Four)) :=
    ⟨rfl, rfl⟩

/-! ## Other solutions -/

theorem apart : sameSolutions chain late = false ∧ sameSolutions chain (chain.take 2) = false
    ∧ sameSolutions [.isTwo t] ([] : List (Con Four)) = false ∧ sameSolutions [.lit b true] [.lit b false] = false := by decide

/-- **The same number of solutions isn't enough.** -/
theorem same_count : ((Inputs.all Four).countP fun ρ => [Con.lit b true].all (sat ρ)) = ((Inputs.all Four).countP fun ρ =>
    [Con.eq b c].all (sat ρ))
    ∧ sameSolutions [.lit b true] [.eq b c] = false := by decide

/-- **Contradictions** have no normal form, whatever contradicts what. -/
theorem contradictions : normal [.lit b true, .eq b c, .lit c false] = none ∧ normal [.isNone t, .eq (.fst t) (.fst t)] = none
    ∧ normal [.isNone u, .isTwo u] = none := ⟨rfl, rfl, rfl⟩

/-! ## A finite check that doesn't use the theorem -/

/-- Every constraint on one unknown of the larger type. -/
def tests : List (Con [.two]) :=
  let ps := places [.two]
  [.isNone .here, .isTwo .here] ++ (ps.flatMap fun p => ps.map (.eq p)) ++ ps.flatMap fun p => [.lit p false, .lit p true]

/-- The lists of at most two of them. -/
def lists : List (List (Con [.two])) := [] :: tests.map (fun c => [c]) ++ tests.flatMap fun c => tests.map fun c' => [c, c']

/-- **111 lists have 13 different solution tables and 13 different normal forms**, one of them the contradiction. REP48's patterns
are 14. -/
theorem all_small : lists.length = 111 ∧ (lists.map table).eraseDups.length = 13 ∧ (lists.map normal).eraseDups.length = 13
    ∧ (lists.map normalise).eraseDups.length = 14 := by decide +kernel

/-! ## The premises -/

/-- **Broken control: a pattern that isn't solved.** The second bit has the name of the first, which is a literal. No name stands
before its own place, and the solutions are those of another such pattern. -/
def loose : Pat [.bit, .bit] := .cons (.bit (.lit true)) (.cons (.bit (.name (.bit .here))) .nil)
def tight : Pat [.bit, .bit] := .cons (.bit (.lit true)) (.cons (.bit (.lit true)) .nil)

theorem loose_least : Least loose := fun p q h => by
  match q with
  | .bit .here => cases h
  | .bit (.there .here) => cases h; exact Nat.zero_le _

theorem loose_same (ρ : Inputs [.bit, .bit]) : Fits loose ρ ↔ Fits tight ρ := by
  have two : ∀ {P : Pat [.bit, .bit]}, Fits P ρ ↔ (P.get .here).Holds ρ .here ∧ (P.get (.there .here)).Holds ρ (.there .here) :=
    ⟨fun h => ⟨h _, h _⟩, fun ⟨h, h'⟩ _ x => match x with | .here => h | .there .here => h'⟩
  refine two.trans (Iff.trans ?_ two.symm)
  show ρ.get .here = true ∧ ρ.get (.there .here) = ρ.get .here ↔ ρ.get .here = true ∧ ρ.get (.there .here) = true
  exact and_congr_right fun h => by rw [h]
theorem loose_differs : loose ≠ tight := by decide
theorem loose_unsolved : ¬ Solved loose := fun h => by cases h (.bit .here) (.bit (.there .here)) rfl

/-! ## Renamings -/

/-- **`b` and `c` change places, and so do `t` and `u`. The two bits of `t` are exchanged too.** -/
def mix : Ren Four Four where
  to := fun
    | .here => .there (.there .here)
    | .there .here => .there (.there (.there .here))
    | .there (.there .here) => .here
    | .there (.there (.there .here)) => .there .here
  back := fun
    | .here => .there (.there .here)
    | .there .here => .there (.there (.there .here))
    | .there (.there .here) => .here
    | .there (.there (.there .here)) => .there .here
  back_to := fun x => by
    match x with
    | .here | .there .here | .there (.there .here) | .there (.there (.there .here)) => rfl
  to_back := fun x => by
    match x with
    | .here | .there .here | .there (.there .here) | .there (.there (.there .here)) => rfl
  flip := fun x => varIdx x == 1

theorem mix_pos : (places Four).map mix.pos = [c, .snd u, .fst u, b, .fst t, .snd t] := rfl

/-- **Literal commutation fails.** The class of `late` is `t.2`, `c`, `u.2`. The renaming makes it `u.1`, `b`, `t.2`, and its
first
place is now `b`, not `u.1`. -/
theorem mix_fails : normal (late.map mix.con) ≠ (normal late).map mix.pat := by decide
theorem mix_names : (normal (late.map mix.con)).map names = some [b, .fst t, c, .snd u]
    ∧ (normal late).map (fun P => names (mix.pat P)) = some [.fst t, c, .fst u, .snd u] := ⟨rfl, rfl⟩
/-- After the names are chosen again it holds: by the theorem, and by evaluation. -/
theorem mix_holds : normal (late.map mix.con) = (normal late).map fun P => tidy (mix.pat P) := normal_ren mix late
theorem mix_holds' : normal (late.map mix.con) = (normal late).map fun P => tidy (mix.pat P) := rfl
/-- For some lists the renamed pattern is right as it is. -/
theorem mix_lucky : normal ([Con.lit c true, .isNone t].map mix.con) = (normal [.lit c true, .isNone t]).map mix.pat := by decide
theorem mix_broken : normal ([Con.lit b true, .eq b c, .lit c false].map mix.con) = none := rfl

/-- **Another list of unknowns.** The bit comes last after the renaming. -/
def later : Ren [.bit, .two] [.two, .bit] where
  to := fun
    | .here => .there .here
    | .there .here => .here
  back := fun
    | .here => .there .here
    | .there .here => .here
  back_to := fun x => by match x with | .here | .there .here => rfl
  to_back := fun x => by match x with | .here | .there .here => rfl
  flip := fun _ => false

def joined : List (Con [.bit, .two]) := [.eq (.bit .here) (.fst (.there .here))]
theorem later_name : (normal joined).map names = some [.bit .here, .snd (.there .here)]
    ∧ (normal (joined.map later.con)).map names = some [.fst .here, .snd .here] := ⟨rfl, rfl⟩

/-- **The smallest failure**: one unknown with two equal bits that change places. The solutions stay, and the name moves. -/
theorem twins_fail : normal (twins.map exchange.con) = normal twins ∧ (normal twins).map exchange.pat ≠ normal twins := by decide

/-- `normal` satisfies the premises of `no_equivariant`, so the theorem speaks about something. -/
theorem normal_is_one : normal (twins.map exchange.con) ≠ (normal twins).map exchange.pat :=
  no_equivariant normal (fun cs cs' => (normal_iff cs cs').mpr) fun cs ⟨ρ, hρ⟩ => by
    cases h : normal cs with
    | none => rw [(normal_none_iff cs).mp h ρ] at hρ; cases hρ
    | some P => obtain ⟨hP, _, hf⟩ := normal_some h; exact ⟨P, rfl, hP, hf⟩

/-! ## Axioms -/

/-- info: 'Cleap.REP57.row_ext' does not depend on any axioms -/
#guard_msgs in #print axioms row_ext
/-- info: 'Cleap.REP57.idx_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms idx_inj
/-- info: 'Cleap.REP57.places_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms places_sorted
/-- info: 'Cleap.REP57.first_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms first_spec
/-- info: 'Cleap.REP57.tidy_solved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tidy_solved
/-- info: 'Cleap.REP57.tidy_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tidy_least
/-- info: 'Cleap.REP57.tidy_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tidy_fits
/-- info: 'Cleap.REP57.solved_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms solved_unique
/-- info: 'Cleap.REP57.tidy_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tidy_same
/-- info: 'Cleap.REP57.normal_none_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms normal_none_iff
/-- info: 'Cleap.REP57.normal_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms normal_some_iff
/-- info: 'Cleap.REP57.normal_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms normal_iff
/-- info: 'Cleap.REP57.sameSolutions_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sameSolutions_iff
/-- info: 'Cleap.REP57.normal_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms normal_mem
/-- info: 'Cleap.REP57.members_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms members_head
/-- info: 'Cleap.REP57.names_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms names_sorted
/-- info: 'Cleap.REP57.opens_sorted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms opens_sorted
/-- info: 'Cleap.REP57.count_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_names
/-- info: 'Cleap.REP57.Ren.sat_pull' depends on axioms: [propext] -/
#guard_msgs in #print axioms Ren.sat_pull
/-- info: 'Cleap.REP57.Ren.at_pat' depends on axioms: [propext] -/
#guard_msgs in #print axioms Ren.at_pat
/-- info: 'Cleap.REP57.Ren.fits_pat' depends on axioms: [propext] -/
#guard_msgs in #print axioms Ren.fits_pat
/-- info: 'Cleap.REP57.normal_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms normal_ren
/-- info: 'Cleap.REP57.none_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms none_ren
/-- info: 'Cleap.REP57.commutes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms commutes_iff
/-- info: 'Cleap.REP57.commutes_all_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms commutes_all_iff
/-- info: 'Cleap.REP57.no_equivariant' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_equivariant
/-- info: 'Cleap.Tests.REP57Forms.order' does not depend on any axioms -/
#guard_msgs in #print axioms order
/-- info: 'Cleap.Tests.REP57Forms.table_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms table_iff
/-- info: 'Cleap.Tests.REP57Forms.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms client
/-- info: 'Cleap.Tests.REP57Forms.before' does not depend on any axioms -/
#guard_msgs in #print axioms before
/-- info: 'Cleap.Tests.REP57Forms.chain_normal' does not depend on any axioms -/
#guard_msgs in #print axioms chain_normal
/-- info: 'Cleap.Tests.REP57Forms.chain_same' does not depend on any axioms -/
#guard_msgs in #print axioms chain_same
/-- info: 'Cleap.Tests.REP57Forms.chain_table' does not depend on any axioms -/
#guard_msgs in #print axioms chain_table
/-- info: 'Cleap.Tests.REP57Forms.late_normal' does not depend on any axioms -/
#guard_msgs in #print axioms late_normal
/-- info: 'Cleap.Tests.REP57Forms.late_read' does not depend on any axioms -/
#guard_msgs in #print axioms late_read
/-- info: 'Cleap.Tests.REP57Forms.late_count' does not depend on any axioms -/
#guard_msgs in #print axioms late_count
/-- info: 'Cleap.Tests.REP57Forms.opens_read' does not depend on any axioms -/
#guard_msgs in #print axioms opens_read
/-- info: 'Cleap.Tests.REP57Forms.inactive' does not depend on any axioms -/
#guard_msgs in #print axioms inactive
/-- info: 'Cleap.Tests.REP57Forms.literals' does not depend on any axioms -/
#guard_msgs in #print axioms literals
/-- info: 'Cleap.Tests.REP57Forms.reflexive' does not depend on any axioms -/
#guard_msgs in #print axioms reflexive
/-- info: 'Cleap.Tests.REP57Forms.apart' does not depend on any axioms -/
#guard_msgs in #print axioms apart
/-- info: 'Cleap.Tests.REP57Forms.same_count' does not depend on any axioms -/
#guard_msgs in #print axioms same_count
/-- info: 'Cleap.Tests.REP57Forms.contradictions' does not depend on any axioms -/
#guard_msgs in #print axioms contradictions
/-- info: 'Cleap.Tests.REP57Forms.all_small' does not depend on any axioms -/
#guard_msgs in #print axioms all_small
/-- info: 'Cleap.Tests.REP57Forms.loose_least' does not depend on any axioms -/
#guard_msgs in #print axioms loose_least
/-- info: 'Cleap.Tests.REP57Forms.loose_same' does not depend on any axioms -/
#guard_msgs in #print axioms loose_same
/-- info: 'Cleap.Tests.REP57Forms.loose_differs' does not depend on any axioms -/
#guard_msgs in #print axioms loose_differs
/-- info: 'Cleap.Tests.REP57Forms.loose_unsolved' does not depend on any axioms -/
#guard_msgs in #print axioms loose_unsolved
/-- info: 'Cleap.Tests.REP57Forms.mix_pos' does not depend on any axioms -/
#guard_msgs in #print axioms mix_pos
/-- info: 'Cleap.Tests.REP57Forms.mix_fails' does not depend on any axioms -/
#guard_msgs in #print axioms mix_fails
/-- info: 'Cleap.Tests.REP57Forms.mix_names' does not depend on any axioms -/
#guard_msgs in #print axioms mix_names
/-- info: 'Cleap.Tests.REP57Forms.mix_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mix_holds
/-- info: 'Cleap.Tests.REP57Forms.mix_holds'' does not depend on any axioms -/
#guard_msgs in #print axioms mix_holds'
/-- info: 'Cleap.Tests.REP57Forms.mix_lucky' does not depend on any axioms -/
#guard_msgs in #print axioms mix_lucky
/-- info: 'Cleap.Tests.REP57Forms.mix_broken' does not depend on any axioms -/
#guard_msgs in #print axioms mix_broken
/-- info: 'Cleap.Tests.REP57Forms.later_name' does not depend on any axioms -/
#guard_msgs in #print axioms later_name
/-- info: 'Cleap.Tests.REP57Forms.twins_fail' does not depend on any axioms -/
#guard_msgs in #print axioms twins_fail
/-- info: 'Cleap.Tests.REP57Forms.normal_is_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms normal_is_one

end Cleap.Tests.REP57Forms
