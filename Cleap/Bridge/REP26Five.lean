import Cleap.Bridge.REP26Marked
library_module bridge

/-!
# Cleap.Bridge.REP26Five: five generated observations of one closed pair of bits (step REP26)

doc/TASK-LEAN-AFTER-562.md, REP26; doc/DESIGN.md D24, D33, Q22. Step REP9 needs five tests for a pair of bits: the whole
pair, each projection, the constructor alone, and the reverse demand of a shared pair (`five_iff`). Step REP11 reads
four of them off generated queries, and step REP17 the constructor test. Here they are one bundle.

* **`Five e n`**: the four queries of step REP11 with their proofs, and `Fifth e n`, a generated constructor test with its
  own equations, its own exposure premise and its own table. All five proofs speak of one term `e`.
* **`five_iff_clients`**: two bundles are seen the same **if and only if** every client of the source language with the
  constructor test has the same outcomes on both sources.
* **`rounds_iff_clients`**: the same from ten complete rounds.
* **`Shown`** is what the transfer uses: five lifted values with five tables, each of which shows the outcomes of one
  test of `e`. A common term is one way to get there (`Five.shown`), and no common numbering is assumed.

**Languages.** The compared pairs `e`, `e'` are terms of step C6 (`Tm`). The clients are those of REP9 (`STm`), a larger
language that has the constructor test; `up` takes a term to it. A compared pair with a constructor test inside isn't
covered. Nor are generated clients: `c` ranges over source clients.

**What isn't said.** That a query was generated from a written text. `Fifth` holds a lifted program and facts about it.
-/

namespace Cleap.Trace.Five

open KicsLean
open Cleap.Trace.Demand (Known)
open Cleap.Trace.Constructor (SeenFollows Covers Tests refPair)
open Cleap.Trace.Obs (Agree outcome backward)
open Cleap.Trace.Seen (STm SAgree up sbackward agree_mark agree_up)
open Cleap.Trace.See (see seen seen_inj SeesSame Queries Origins TwoBits Follows.see_run viewAnswer viewRound)

/-- **Every client of the extended language agrees** on two pairs of the old one, with the pair shared, or run at each
use. -/
def ClientsAgree (e e' : Tm [] TwoBits) : Prop :=
  (∀ {b : Ty} (c : STm [.shared TwoBits] b), SAgree (.letS (up e) c) (.letS (up e') c)) ∧
  (∀ {b : Ty} (c : STm [.code TwoBits] b), SAgree (.letN (up e) c) (.letN (up e') c))

/-- Equal sources agree. -/
theorem ClientsAgree.refl (e : Tm [] TwoBits) : ClientsAgree e e := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## One observation -/

section One

variable {α α' : Type} [Normalize α] [Normalize α'] {a : Ty} {o : Outputs α a} {o' : Outputs α' a}
  {P P' : ID → Option Nat} {t : α} {t' : α'} {e e' : Tm [] a}

/-- **`t` shows the outcomes of `e` through the table `P`**, at every list of alternatives. Nothing is said of identities. -/
def Observes (o : Outputs α a) (P : ID → Option Nat) (t : α) (e : Tm [] a) : Prop :=
  ∀ ks, see o P t ks [] = seen (outcome (run e ks))

theorem Observes.of_follows {n : Nat} (h : Follows o t e n) (hP : Origins P e) : Observes o P t e :=
  Follows.see_run h hP

theorem Observes.sees_iff (h : Observes o P t e) (h' : Observes o' P' t' e') :
    SeesSame o P t o' P' t' ↔ Agree e e' := forall_congr' fun ks => by
  rw [h, h']
  exact ⟨seen_inj, congrArg seen⟩

/-- **Which other sources an observation may stand for**: exactly those whose test has the same outcomes. -/
theorem Observes.fits_iff (h : Observes o P t e) : Observes o P t e' ↔ Agree e e' := forall_congr' fun ks => by
  rw [h]
  exact ⟨seen_inj, congrArg seen⟩

end One

/-- The constructor tests agree as terms of step C6 exactly if they agree in REP9's language. -/
theorem agree_seenTerm {e e' : Tm [] TwoBits} : Agree (seenTerm e) (seenTerm e') ↔ SAgree (.seen (up e)) (.seen (up e')) :=
  agree_mark.symm

/-! ## Five observations -/

/-- **Five lifted values that show the five tests of `e`**, each with a table of its own. -/
structure Shown (e : Tm [] TwoBits) where
  whole : Own.L TwoBits
  first : Own.L .bit
  second : Own.L .bit
  constructor : Own.L .bit
  reverse : Own.L TwoBits
  wholeTable : ID → Option Nat
  firstTable : ID → Option Nat
  secondTable : ID → Option Nat
  constructorTable : ID → Option Nat
  reverseTable : ID → Option Nat
  whole_shows : Observes (Own.outputs TwoBits) wholeTable whole e
  first_shows : Observes (Own.outputs .bit) firstTable first (.fst e)
  second_shows : Observes (Own.outputs .bit) secondTable second (.snd e)
  constructor_shows : Observes (Own.outputs .bit) constructorTable constructor (seenTerm e)
  reverse_shows : Observes (Own.outputs TwoBits) reverseTable reverse (.letS e backward)

/-- The five are seen the same, each through its own tables. -/
structure Shown.Same {e e' : Tm [] TwoBits} (s : Shown e) (s' : Shown e') : Prop where
  whole : SeesSame (Own.outputs TwoBits) s.wholeTable s.whole (Own.outputs TwoBits) s'.wholeTable s'.whole
  first : SeesSame (Own.outputs .bit) s.firstTable s.first (Own.outputs .bit) s'.firstTable s'.first
  second : SeesSame (Own.outputs .bit) s.secondTable s.second (Own.outputs .bit) s'.secondTable s'.second
  constructor : SeesSame (Own.outputs .bit) s.constructorTable s.constructor (Own.outputs .bit) s'.constructorTable
    s'.constructor
  reverse : SeesSame (Own.outputs TwoBits) s.reverseTable s.reverse (Own.outputs TwoBits) s'.reverseTable s'.reverse

section Transfer

variable {e e' : Tm [] TwoBits} {n n' : Nat}

/-- **Each observation decides its own test**, in both directions. -/
theorem Shown.same_iff (s : Shown e) (s' : Shown e') : s.Same s' ↔
    Agree e e' ∧ Agree (.fst e) (.fst e') ∧ Agree (.snd e) (.snd e') ∧ SAgree (.seen (up e)) (.seen (up e')) ∧
      Agree (.letS e backward) (.letS e' backward) := by
  have h₀ := s.whole_shows.sees_iff s'.whole_shows
  have h₁ := s.first_shows.sees_iff s'.first_shows
  have h₂ := s.second_shows.sees_iff s'.second_shows
  have h₃ := (s.constructor_shows.sees_iff s'.constructor_shows).trans agree_seenTerm
  have h₄ := s.reverse_shows.sees_iff s'.reverse_shows
  exact ⟨fun h => ⟨h₀.mp h.whole, h₁.mp h.first, h₂.mp h.second, h₃.mp h.constructor, h₄.mp h.reverse⟩,
    fun ⟨a, b, c, d, f⟩ => ⟨h₀.mpr a, h₁.mpr b, h₂.mpr c, h₃.mpr d, h₄.mpr f⟩⟩

/-- The five tests of old pairs, four of them written in the old language, decide every client of the new one. -/
theorem five_iff_up : (Agree e e' ∧ Agree (.fst e) (.fst e') ∧ Agree (.snd e) (.snd e') ∧
      SAgree (.seen (up e)) (.seen (up e')) ∧ Agree (.letS e backward) (.letS e' backward)) ↔ ClientsAgree e e' := by
  refine Iff.trans ?_ Seen.five_iff
  exact and_congr agree_up.symm (and_congr (agree_up (e := .fst e) (e' := .fst e')).symm
    (and_congr (agree_up (e := .snd e) (e' := .snd e')).symm (and_congr Iff.rfl
      (agree_up (e := .letS e backward) (e' := .letS e' backward)).symm)))

/-- **The transfer, from outcomes alone.** Five observations on each side, each shown to have the outcomes of its test
through its own table. No proof speaks of identities, levels or a common numbering of choices. -/
theorem Shown.iff_clients (s : Shown e) (s' : Shown e') : s.Same s' ↔ ClientsAgree e e' :=
  (s.same_iff s').trans five_iff_up

/-! ## The bundle of generated programs -/

/-- **A generated constructor test of `e`, at the level `n`**, with what step REP17 asks for: a function with the five
equations, a known pair, the program's own equation, constructors in step at the maps that **this program's** search
reaches, and a table for the choices above the constructor. No field is about the other four queries. -/
structure Fifth (e : Tm [] TwoBits) (n : Nat) where
  test : Program (Own.L .bit)
  arm : BitPair → _root_.Bool.L
  pair : BitPair
  table : ID → Option Nat
  arm_tests : Tests arm
  pair_known : Known pair
  test_eq : test n Supply.root = arm pair
  exposes : ∀ d, ∀ D ∈ levels (test n Supply.root) d, Constructor.Shown D pair (refPair e n)
  covers : Covers table e n

/-- **The exposure premise is exact**: it holds if and only if the program follows the constructor test of `e`. -/
theorem exposes_iff {t : _root_.Bool.L} {arm : BitPair → _root_.Bool.L} {pair : BitPair} (ha : Tests arm) (hp : Known pair)
    (ht : t = arm pair) :
    (∀ d, ∀ D ∈ levels t d, Constructor.Shown D pair (refPair e n)) ↔ SeenFollows t e n := by
  subst ht
  exact forall_congr' fun d => forall_congr' fun D => forall_congr' fun _ =>
    (Constructor.seen_step_iff ha hp (Constructor.target_known e n)).symm

theorem Fifth.follows (f : Fifth e n) : SeenFollows (f.test n Supply.root) e n :=
  (exposes_iff f.arm_tests f.pair_known f.test_eq).mp f.exposes

theorem Fifth.follows_term (f : Fifth e n) : Follows (Own.outputs .bit) (f.test n Supply.root) (seenTerm e) n :=
  seenFollows_iff.mp f.follows

theorem Fifth.shows (f : Fifth e n) : Observes (Own.outputs .bit) f.table (f.test n Supply.root) (seenTerm e) :=
  (covers_iff_see f.follows).mpr f.covers

/-- **The form for a generated query**: the function that the generator wrote, on the translation of `e`. The equation
is meant to hold by computation. -/
def Fifth.of_eq (test : Program (Own.L .bit)) {arm : BitPair → _root_.Bool.L} (ha : Tests arm)
    (h : test n Supply.root = arm (program owners e n Supply.root)) (table : ID → Option Nat) (hC : Covers table e n) :
    Fifth e n where
  test := test
  arm := arm
  pair := program owners e n Supply.root
  table := table
  arm_tests := ha
  pair_known := AlikePair.known (tr_alike n e .nil Supply.root 0)
  test_eq := h
  exposes := fun _ D _ => (AlikePair.exposes D (tr_alike n e .nil Supply.root 0)).imp fun _ _ _ => trivial
  covers := hC

/-- **Five generated programs for one term**: four proofs and one table from step REP11, and the constructor test with
its own premises and table. -/
structure Five (e : Tm [] TwoBits) (n : Nat) where
  four : Queries e n
  places : ID → Option Nat
  origins : Origins places e
  fifth : Fifth e n

/-- What the five show. -/
def Five.shown (f : Five e n) : Shown e where
  whole := f.four.whole n Supply.root
  first := f.four.first n Supply.root
  second := f.four.second n Supply.root
  constructor := f.fifth.test n Supply.root
  reverse := f.four.reverse n Supply.root
  wholeTable := f.places
  firstTable := f.places
  secondTable := f.places
  constructorTable := f.fifth.table
  reverseTable := f.places
  whole_shows := .of_follows f.four.whole_follows f.origins
  first_shows := .of_follows f.four.first_follows f.origins.fst
  second_shows := .of_follows f.four.second_follows f.origins.snd
  constructor_shows := f.fifth.shows
  reverse_shows := .of_follows f.four.reverse_follows f.origins.reverse

abbrev Five.Same (f : Five e n) (f' : Five e' n') : Prop := f.shown.Same f'.shown

/-- The five are seen the same exactly if the four of step REP11 are, and the constructor tests. -/
theorem Five.same_split (f : Five e n) (f' : Five e' n') : f.Same f' ↔ f.four.Same f.places f'.four f'.places ∧
    SeesSame (Own.outputs .bit) f.fifth.table (f.fifth.test n Supply.root) (Own.outputs .bit) f'.fifth.table
      (f'.fifth.test n' Supply.root) :=
  ⟨fun h => ⟨⟨h.whole, h.first, h.second, h.reverse⟩, h.constructor⟩,
    fun ⟨h, h'⟩ => ⟨h.whole, h.first, h.second, h', h.reverse⟩⟩

/-- **Five generated observations are enough, and none says too much.** Two bundles are seen the same if and only if
every client of the language with the constructor test agrees on the two sources. -/
theorem five_iff_clients (f : Five e n) (f' : Five e' n') : f.Same f' ↔ ClientsAgree e e' :=
  f.shown.iff_clients f'.shown

/-! ### Only the fifth replaced -/

/-- **A constructor test of another source is harmless exactly if the two sources agree in that test.** Then it shows
what a test of `e` shows, through its own table. -/
theorem Fifth.fits_iff (g : Fifth e' n') : Observes (Own.outputs .bit) g.table (g.test n' Supply.root) (seenTerm e) ↔
    SAgree (.seen (up e')) (.seen (up e)) := g.shows.fits_iff.trans agree_seenTerm

/-- It is a constructor test **of `e`**, in the sense of the index, exactly if the two tests ask the same questions with
the same identities. This is stricter: see `Cleap/Tests/REP26Five.lean`. -/
theorem Fifth.follows_iff (g : Fifth e' n) : SeenFollows (g.test n Supply.root) e n' ↔
    See.SameIds (seenTerm e') n (seenTerm e) n' := seenFollows_iff_ids g.follows

/-! ### Rounds -/

/-- **All five rounds are complete**, the four at the budget `b` and the constructor test at a budget of its own. -/
structure Five.Complete (f : Five e n) (b c : Nat) : Prop where
  four : f.four.Complete b
  fifth : (searchAt f.fifth.test n c).flags.budgetCut = false

/-- The answers of the five rounds, seen, are the same as sets. -/
structure Five.SameAnswers (f : Five e n) (b c : Nat) (f' : Five e' n') (b' c' : Nat) : Prop where
  four : f.four.SameAnswers f.places b f'.four f'.places b'
  fifth : ∀ x, x ∈ (searchAt f.fifth.test n c).answers.map (viewAnswer (Own.outputs .bit) f.fifth.table) ↔
    x ∈ (searchAt f'.fifth.test n' c').answers.map (viewAnswer (Own.outputs .bit) f'.fifth.table)

/-- **Five complete rounds on each side decide every client** of the language with the constructor test. -/
theorem rounds_iff_clients (f : Five e n) (f' : Five e' n') {b c b' c' : Nat} (h : f.Complete b c)
    (h' : f'.Complete b' c') : f.SameAnswers b c f' b' c' ↔ ClientsAgree e e' := by
  refine Iff.trans ?_ (five_iff_clients f f')
  rw [Five.same_split]
  have h₄ := (See.rounds_iff_clients f.four f'.four f.origins f'.origins h.four h'.four).trans
    (See.queries_iff_clients f.four f'.four f.origins f'.origins).symm
  have h₅ := See.complete_iff_sees (P := f.fifth.table) (P' := f'.fifth.table) (See.Follows.plain f.fifth.follows_term)
    (See.Follows.finishes f.fifth.follows_term) (See.Follows.plain f'.fifth.follows_term) h.fifth h'.fifth
  exact ⟨fun k => ⟨h₄.mp k.four, h₅.mp k.fifth⟩, fun k => ⟨h₄.mpr k.1, h₅.mpr k.2⟩⟩

/-- **Equal budgets**: where the sources agree in the constructor test, the two rounds of it are the same at every
budget, cut or not. The converse fails for a cut round. -/
theorem Fifth.equal_budget (g : Fifth e n) (g' : Fifth e' n') (h : SAgree (.seen (up e)) (.seen (up e'))) (b : Nat) :
    viewRound (Own.outputs .bit) g.table (searchAt g.test n b) =
      viewRound (Own.outputs .bit) g'.table (searchAt g'.test n' b) :=
  See.sees_equal_budget (See.Follows.plain g.follows_term) (See.Follows.plain g'.follows_term)
    ((g.shows.sees_iff g'.shows).mpr (agree_seenTerm.mpr h)) b

end Transfer

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Five.five_iff_clients' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms five_iff_clients
/-- info: 'Cleap.Trace.Five.Shown.iff_clients' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Shown.iff_clients
/-- info: 'Cleap.Trace.Five.rounds_iff_clients' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rounds_iff_clients
/-- info: 'Cleap.Trace.Five.exposes_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms exposes_iff
/-- info: 'Cleap.Trace.Five.Fifth.fits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fifth.fits_iff

end Cleap.Trace.Five
