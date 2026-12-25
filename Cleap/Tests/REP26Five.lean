import Cleap.Bridge.REP26Five
import Cleap.Tests.REP20Mix
import Cleap.Tests.REP9Independent

/-!
# Cleap.Tests.REP26Five: bundles of five generated observations (step REP26)

doc/TASK-LEAN-AFTER-562.md, REP26; `Cleap/Bridge/REP26Marked.lean`, `REP26Five.lean`. The two pairs of steps REP11 and
REP20, `inside` (`let x := coin; (x, x)`) and `outside` (`(false, false) <|> (true, true)`), with their four queries,
and a third one, `late`, with other numbers. The terms and tables are written by hand.

* **The five tell the two pairs apart, and the four don't**: `diagonal`.
* **Another numbering is accepted**: `late_same`, `late_rounds`.
* **Only the fifth replaced**: `inside_refused`, `late_fits`, `late_not_indexed`, `borrowed_four`.
* **A wildcard**: `wild_refused`, and `wildFive`, where nothing refuses it.
* **Tables**: `missing_place`, `wrong_place`, `wrong_place_lies`, `tables_apart`.
* **Rounds**: `cut_round`, `rounds_tell`.
-/

namespace Cleap.Tests.REP26Five

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.See Cleap.Trace.Five Cleap.Tests.TraceCount
open Cleap.Trace.Seen (SAgree up)
open Cleap.Trace.Constructor (SeenFollows Covers Tests)
open Cleap.Tests.REP11Queries Cleap.Tests.REP20Mix Cleap.Tests.REP9Independent
open KicsLean (ID Supply Flags searchAt)

/-! ## The two bundles -/

theorem inC_tests : ∀ n, Tests (inC.M1.L n fun _ => .false) :=
  reads_levels ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem outC_tests : ∀ n, Tests (outC.M1.L n fun _ => .false) :=
  reads_levels ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-- No place at all. -/
def noTable : ID → Option Nat := fun _ => none

/-- `inside` has no choice above its constructor, so its test needs no place. -/
theorem in_covers (n : Nat) : Covers noTable inside n := fun _ _ h => (List.not_mem_nil h).elim
theorem out_covers (n : Nat) : Covers oneSite outside n := Constructor.covers_of_placed outside_origins

def inFifth (n : Nat) : Fifth inside n := .of_eq inC.L (inC_tests n) rfl noTable (in_covers n)
def outFifth (n : Nat) : Fifth outside n := .of_eq outC.L (outC_tests n) rfl oneSite (out_covers n)

/-- **Five generated queries for `let x := coin; (x, x)`**, at every level. -/
def inFive (n : Nat) : Five inside n := ⟨inQ n, oneSite, inside_origins, inFifth n⟩
/-- **Five generated queries for `(false, false) <|> (true, true)`**, at every level. -/
def outFive (n : Nat) : Five outside n := ⟨outQ n, oneSite, outside_origins, outFifth n⟩

/-- The sources differ in the constructor test. -/
theorem seen_differs : ¬ SAgree (.seen (up inside)) (.seen (up outside)) := not_sagree [] (by decide)

/-- **The fifth observation is needed**: the four are seen the same, and the five aren't. Every client of the old
language agrees on the two pairs, and not every client of the extended one. -/
theorem diagonal (n n' : Nat) : (inFive n).four.Same oneSite (outFive n').four oneSite ∧ ¬ (inFive n).Same (outFive n') ∧
    (∀ {b : Ty} (c : Tm [.shared Bits] b), Agree (.letS inside c) (.letS outside c)) ∧ ¬ ClientsAgree inside outside :=
  have no : ¬ (inFive n).Same (outFive n') := fun h =>
    seen_differs (((inFive n).shown.same_iff (outFive n').shown).mp h).2.2.2.1
  ⟨diagonal_same n n', no, diagonal_clients, fun h => no ((five_iff_clients _ _).mpr h)⟩

/-! ## Another numbering

`late` has a choice in front that nobody asks for. So its one choice that counts has the number 1, and `outside`'s has
the number 0. -/

def late : Tm [] Bits :=
  .letS (coin 2) (.choice 1 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit true)))

set_option linter.unusedVariables false in
@[logic] def lateW : Bool × Bool := let y := (false <|> true); (false, false) <|> (true, true)
set_option linter.unusedVariables false in
@[logic] def lateF : Bool := match (let y := (false <|> true); (false, false) <|> (true, true)) with | (a, _) => a
set_option linter.unusedVariables false in
@[logic] def lateS : Bool := match (let y := (false <|> true); (false, false) <|> (true, true)) with | (_, b) => b
set_option linter.unusedVariables false in
@[logic] def lateR : Bool × Bool := let p := (let y := (false <|> true); (false, false) <|> (true, true)); (p.2, p.1)
set_option linter.unusedVariables false in
@[logic] def lateC : Bool := match (let y := (false <|> true); (false, false) <|> (true, true)) with | (_, _) => false

#guard_msgs (drop info) in
#logic_follows_match lateW against late as follows
#guard_msgs (drop info) in
#logic_follows_match lateF against (.fst late) as follows
#guard_msgs (drop info) in
#logic_follows_match lateS against (.snd late) as follows
#guard_msgs (drop info) in
#logic_follows_match lateR against (.letS late backward) as follows

theorem lateC_tests : ∀ n, Tests (lateC.M1.L n fun _ => .false) :=
  reads_levels ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

def lateSites : ID → Option Nat
  | .prog [0] => some 2
  | .prog [1] => some 1
  | _ => none

theorem late_origins : Origins lateSites late :=
  origins_of fun
    | 0, [], _, _, h => h
    | 0, _ :: _, _, _, h => nomatch h
    | 1, [], _, _, h => h
    | 1, _ :: _, _, _, h => nomatch h
    | _ + 2, _, _, hk, _ => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)) (Nat.not_lt_zero _)

/-- The table of the constructor test alone. It leaves out the choice that the test doesn't meet. -/
def lateTable : ID → Option Nat
  | .prog [1] => some 1
  | _ => none

theorem late_covers (n : Nat) : Covers lateTable late n
  | [] => ⟨rfl, rfl⟩
  | false :: _ => fun _ h => by cases List.mem_singleton.mp h; exact ⟨rfl, rfl⟩
  | true :: _ => fun _ h => by cases List.mem_singleton.mp h; exact ⟨rfl, rfl⟩

def lateFifth (n : Nat) : Fifth late n := .of_eq lateC.L (lateC_tests n) rfl lateTable (late_covers n)
def lateFive (n : Nat) : Five late n where
  four := ⟨lateW.L, lateF.L, lateS.L, lateR.L, lateW.follows n, lateF.follows n, lateS.follows n, lateR.follows n⟩
  places := lateSites
  origins := late_origins
  fifth := lateFifth n

theorem late_seen : SAgree (.seen (up late)) (.seen (up outside)) := sagree_of_bound 1 (by decide)

/-- **Accepted across numberings.** The five are seen the same, so every client of the extended language agrees. -/
theorem late_same (n n' : Nat) : (lateFive n).Same (outFive n') ∧ ClientsAgree late outside :=
  have h : (lateFive n).Same (outFive n') := ((lateFive n).shown.same_iff (outFive n').shown).mpr
    ⟨agree_of_bound 1 (by decide), agree_of_bound 1 (by decide), agree_of_bound 1 (by decide), late_seen,
      agree_of_bound 1 (by decide)⟩
  ⟨h, (five_iff_clients _ _).mp h⟩

/-! ## Only the fifth replaced -/

/-- **Refused**: the constructor test of `inside` isn't one of `outside`, by the index or by its outcomes, whatever table
it gets. The other four queries of `inside` are accepted (`allFour`, step REP20). -/
theorem inside_refused (n n' : Nat) (P : ID → Option Nat) : ¬ SeenFollows (inC.L n Supply.root) outside n' ∧
    ¬ Observes (Own.outputs Bit) P (inC.L n Supply.root) (seenTerm outside) := by
  constructor
  · intro h
    have h := h 0 [] List.mem_cons_self
    cases n <;> cases n' <;> exact nomatch h
  · intro h
    have h := h []
    cases n <;> exact nomatch h

/-- **Accepted by its outcomes**: the constructor test of `late`, with its own table, may stand for that of `outside`. -/
theorem late_fits (n : Nat) :
    Observes (Own.outputs Bit) lateTable (lateC.L n Supply.root) (seenTerm outside) :=
  (lateFifth n).fits_iff.mpr late_seen

/-- **The index refuses it all the same**: it asks for another identity. So a common index is more than the transfer
needs. -/
theorem late_not_indexed (n n' : Nat) : ¬ SeenFollows (lateC.L n Supply.root) outside n' := fun h => by
  have h := h 0 [] List.mem_cons_self
  cases n <;> cases n' <;> exact nomatch h

/-- A bundle for `outside` with the constructor test of `late`, without a common index. -/
def lateShown (n : Nat) : Shown outside :=
  { (outFive n).shown with
    constructor := lateC.L n Supply.root
    constructorTable := lateTable
    constructor_shows := late_fits n }

/-- It shows what `outside`'s own five show, and it tells `inside` apart like them. -/
theorem lateShown_same (n n' : Nat) : (lateShown n).Same (outFive n').shown ∧ ¬ (inFive n').shown.Same (lateShown n) :=
  ⟨((lateShown n).same_iff _).mpr ⟨.refl _, .refl _, .refl _, fun _ => rfl, .refl _⟩,
    fun h => (diagonal n' 0).2.2.2 (((inFive n').shown.iff_clients (lateShown n)).mp h)⟩

/-- **Four queries from one text and the fifth from another.** The four of `inside` with the constructor test of
`outside` are a bundle for `outside`. All five facts are true, and no written pair has these five queries. So the
bundle says how five programs behave, and not where they come from. -/
def borrowedFive (n : Nat) : Five outside n := ⟨allFour n, oneSite, outside_origins, outFifth n⟩
theorem borrowed_four (n n' : Nat) : (borrowedFive n).Same (outFive n') ∧ (borrowedFive n).four.whole = inW.L ∧
    (borrowedFive n).fifth.test = outC.L :=
  ⟨(five_iff_clients _ _).mpr (.refl _), rfl, rfl⟩

/-! ## A wildcard

`match … with | _ => false` is lifted to a constant. -/

set_option linter.unusedVariables false in
@[logic] def outWild : Bool := match (false, false) <|> (true, true) with | _ => false
set_option linter.unusedVariables false in
@[logic] def inWild : Bool := match (let x := (false <|> true); (x, x)) with | _ => false

example (n : Nat) (s : Supply) : outWild.L n s = .false := rfl
example (n : Nat) (s : Supply) : inWild.L n s = .false := rfl

/-- **Refused where the constructor has a choice above it**: it doesn't follow the test, no table helps, and its
function doesn't have the five equations. -/
theorem wild_refused (n n' : Nat) (P : ID → Option Nat) : ¬ SeenFollows (outWild.L n Supply.root) outside n' ∧
    ¬ Observes (Own.outputs Bit) P (outWild.L n Supply.root) (seenTerm outside) ∧
    ¬ Tests fun _ : BitPair => _root_.Bool.L.false :=
  ⟨fun h => (nomatch h 0 [] List.mem_cons_self), fun h => (nomatch h []), fun h => (nomatch h.fail)⟩

/-- **Accepted where the constructor is there already.** The equation of the program holds by computation with `inC`'s
function, though the text of `inWild` has no test. So **the written source needs a check of its own**: the bundle is
evidence of behaviour. -/
def wildFive (n : Nat) : Five inside n :=
  { inFive n with fifth := .of_eq inWild.L (inC_tests n) (by cases n <;> rfl) noTable (in_covers n) }
theorem wild_same (n n' : Nat) : (wildFive n).Same (inFive n') :=
  (five_iff_clients _ _).mpr (.refl _)

/-- Which constants the text of a lifted query uses that belong to the query itself. -/
def own (q : Lean.Name) : Lean.Elab.Term.TermElabM (List Lean.Name) := do
  return ((← Lean.getConstInfo (q ++ `L)).value!.getUsedConstants.filter fun c => q.isPrefixOf c).toList

-- The text tells them apart: a test has a function of its own, and a wildcard hasn't.
run_meta do
  let q (n : Lean.Name) := `Cleap.Tests ++ n
  for n in [`REP11Queries.inC, `REP11Queries.outC, `REP26Five.lateC] do
    unless (← (own (q n)).run') == [q n ++ `M1.L] do throwError "{n}: no test"
  for n in [`REP26Five.inWild, `REP26Five.outWild] do
    unless (← (own (q n)).run') == [] do throwError "{n}: a test"

/-! ## Tables -/

/-- **A missing place is refused**, and it shows: the request has no name. The table of the other four is right. -/
theorem missing_place (n : Nat) : Origins oneSite outside ∧ ¬ Covers noTable outside n ∧
    see (Own.outputs Bit) noTable (outC.L n Supply.root) [] [] = .need none :=
  ⟨outside_origins, fun h => (nomatch (h []).1), by cases n <;> rfl⟩

/-- A corrupt table: the place 2 for the choice at 1. -/
def badTable : ID → Option Nat
  | .prog [0] => some 2
  | _ => none

/-- **A wrong place is refused.** -/
theorem wrong_place (n : Nat) : ¬ Covers badTable outside n ∧
    see (Own.outputs Bit) badTable (outC.L n Supply.root) [] [] = .need (some 2) :=
  ⟨fun h => (nomatch (h []).1), by cases n <;> rfl⟩

/-- `outside` with its choice at the place 2. -/
def outside₂ : Tm [] Bits := .choice 2 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit true))

/-- **What a wrong table would prove.** The program is a constructor test of `outside₂` too, since a lifted program has
no places. Read through `outside`'s table on both sides the two observations are the same, and the sources differ in
this test. What fails is `Covers` for `outside₂`. -/
theorem wrong_place_lies (n n' : Nat) : SeenFollows (outC.L n Supply.root) outside₂ n ∧
    SeesSame (Own.outputs Bit) oneSite (outC.L n Supply.root) (Own.outputs Bit) oneSite (outC.L n' Supply.root) ∧
    ¬ SAgree (.seen (up outside)) (.seen (up outside₂)) ∧ ¬ Covers oneSite outside₂ n :=
  ⟨(outFifth n).follows, ((outFifth n).shows.sees_iff (outFifth n').shows).mpr (.refl _), not_sagree [] (by decide),
    fun h => nomatch (h []).1⟩

/-- **The two tables are premises of their own.** For `inside` the empty table is right for the constructor test, and
wrong for the first projection. A table that is right for the four is always right for the fifth. -/
theorem tables_apart (n : Nat) : Covers noTable inside n ∧ ¬ Origins noTable inside ∧
    ¬ Observes (Own.outputs Bit) noTable (inF.L n Supply.root) (.fst inside) ∧
    ∀ {P : ID → Option Nat} {e : Tm [] Bits} {m : Nat}, Origins P e → Covers P e m :=
  ⟨in_covers n, fun h => (nomatch h (.prog [0]) 1 rfl), fun h => by
    have h := h []
    cases n <;> exact (nomatch h), fun h => Constructor.covers_of_placed h⟩

/-! ## Rounds -/

/-- The choice between a choice of pairs and a pair. -/
def deep : Tm [] Bits := .choice 1 (.choice 2 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit true)))
  (.pair (.lit true) (.lit true))
/-- The same with a shared coin inside. -/
def flat : Tm [] Bits := .choice 1 (.letS (coin 2) (.pair (.var .here) (.var .here))) (.pair (.lit true) (.lit true))

@[logic] def deepC : Bool := match ((false, false) <|> (true, true)) <|> (true, true) with | (_, _) => false
@[logic] def flatC : Bool := match (let x := (false <|> true); (x, x)) <|> (true, true) with | (_, _) => false

theorem deepC_tests : ∀ n, Tests (deepC.M1.L n fun _ => .false) :=
  reads_levels ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem flatC_tests : ∀ n, Tests (flatC.M1.L n fun _ => .false) :=
  reads_levels ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-- The inner choice has the number 0, and the outer one 1. -/
def twoSites : ID → Option Nat
  | .prog [0] => some 2
  | .prog [1] => some 1
  | _ => none

theorem deep_origins : Origins twoSites deep :=
  origins_of fun
    | 0, [], _, _, h => h
    | 0, _ :: _, _, _, h => nomatch h
    | 1, [], _, _, h => h
    | 1, _ :: _, _, _, h => nomatch h
    | _ + 2, _, _, hk, _ => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)) (Nat.not_lt_zero _)
theorem flat_origins : Origins twoSites flat :=
  origins_of fun
    | 0, [], _, _, h => h
    | 0, _ :: _, _, _, h => nomatch h
    | 1, [], _, _, h => h
    | 1, _ :: _, _, _, h => nomatch h
    | _ + 2, _, _, hk, _ => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)) (Nat.not_lt_zero _)

def deepFifth (n : Nat) : Fifth deep n :=
  .of_eq deepC.L (deepC_tests n) rfl twoSites (Constructor.covers_of_placed deep_origins)
def flatFifth (n : Nat) : Fifth flat n :=
  .of_eq flatC.L (flatC_tests n) rfl twoSites (Constructor.covers_of_placed flat_origins)

/-- The round of a constructor test doesn't change with the level. -/
theorem fifth_level {e : Tm [] Bits} (g : ∀ n, Fifth e n) (n b : Nat) :
    viewRound (Own.outputs Bit) (g n).table (searchAt (g n).test n b) =
      viewRound (Own.outputs Bit) (g 0).table (searchAt (g 0).test 0 b) :=
  (g n).equal_budget (g 0) (fun _ => rfl) b

/-- **A cut round decides nothing.** With one node the two tests show no answer, the same flag and the same cost. The
sources agree in the other four tests and differ in this one, and complete rounds, of five nodes and of three, show it. -/
theorem cut_round (n n' : Nat) :
    viewRound (Own.outputs Bit) twoSites (searchAt deepC.L n 1) =
      viewRound (Own.outputs Bit) twoSites (searchAt flatC.L n' 1) ∧
    (Agree deep flat ∧ Agree (.fst deep) (.fst flat) ∧ Agree (.snd deep) (.snd flat) ∧
      Agree (.letS deep backward) (.letS flat backward)) ∧
    ¬ SAgree (.seen (up deep)) (.seen (up flat)) ∧
    viewRound (Own.outputs Bit) twoSites (searchAt deepC.L n 5) =
      ([(some false, [(some 1, true)]), (some false, [(some 1, false), (some 2, false)]),
        (some false, [(some 1, false), (some 2, true)])], Flags.none, 5) ∧
    viewRound (Own.outputs Bit) twoSites (searchAt flatC.L n' 3) =
      ([(some false, [(some 1, false)]), (some false, [(some 1, true)])], Flags.none, 3) := by
  have l (b) : viewRound (Own.outputs Bit) twoSites (searchAt deepC.L n b) =
      viewRound (Own.outputs Bit) twoSites (searchAt deepC.L 0 b) := fifth_level deepFifth n b
  have l' (b) : viewRound (Own.outputs Bit) twoSites (searchAt flatC.L n' b) =
      viewRound (Own.outputs Bit) twoSites (searchAt flatC.L 0 b) := fifth_level flatFifth n' b
  rw [l, l, l', l']
  exact ⟨by decide +kernel, ⟨agree_of_bound 2 (by decide), agree_of_bound 2 (by decide), agree_of_bound 2 (by decide),
    agree_of_bound 2 (by decide)⟩, not_sagree [false] (by decide),
    @of_decide_eq_true _ (instDecidableEqProd _ _) (by decide +kernel),
    @of_decide_eq_true _ (instDecidableEqProd _ _) (by decide +kernel)⟩

theorem outFive_complete (n : Nat) : (outFive n).Complete 3 3 where
  four := outQ_complete n
  fifth := (congrArg (·.2.1.budgetCut) (fifth_level outFifth n 3)).trans (by decide +kernel)
/-- One node is enough for the constructor test of `inside`, and three are needed for its other queries. -/
theorem inFive_complete (n : Nat) : (inFive n).Complete 3 1 where
  four := inQ_complete n
  fifth := (congrArg (·.2.1.budgetCut) (fifth_level inFifth n 1)).trans (by decide +kernel)
theorem lateFive_complete : (lateFive 0).Complete 3 3 where
  four := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  fifth := by decide +kernel

/-- **Ten complete rounds decide**: they are the same for `late` and `outside`, so every client agrees. No run of a
source is used. -/
theorem late_rounds : ClientsAgree late outside :=
  (rounds_iff_clients (lateFive 0) (outFive 0) lateFive_complete (outFive_complete 0)).mp
    { four :=
        { whole := fun x => iff_of_eq (congrArg (x ∈ ·) (by decide +kernel))
          first := fun x => iff_of_eq (congrArg (x ∈ ·) (by decide +kernel))
          second := fun x => iff_of_eq (congrArg (x ∈ ·) (by decide +kernel))
          reverse := fun x => iff_of_eq (congrArg (x ∈ ·) (by decide +kernel)) }
      fifth := fun x => iff_of_eq (congrArg (x ∈ ·) (by decide +kernel)) }

/-- **And they refute**: the answers of the ten rounds of `inside` and `outside` aren't the same. -/
theorem rounds_tell (n n' : Nat) : ¬ (inFive n).SameAnswers 3 1 (outFive n') 3 3 := fun h =>
  (diagonal 0 0).2.2.2 ((rounds_iff_clients (inFive n) (outFive n') (inFive_complete n) (outFive_complete n')).mp h)

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP26Five.diagonal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms diagonal
/-- info: 'Cleap.Tests.REP26Five.late_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms late_same
/-- info: 'Cleap.Tests.REP26Five.cut_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cut_round
/-- info: 'Cleap.Tests.REP26Five.late_rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms late_rounds
/-- info: 'Cleap.Tests.REP26Five.wrong_place_lies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wrong_place_lies

end Cleap.Tests.REP26Five
