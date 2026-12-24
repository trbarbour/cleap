import Cleap.Bridge.REP6Follows
import Cleap.Tests.TraceCount

/-!
# Cleap.Tests.REP6Match: generated `match`es on known pairs, by command (step REP6)

doc/TASK-LEAN-AFTER-451.md, REP6; `Cleap/Bridge/REP6Match.lean`, `REP6Follows.lean`. The pairs are those of step REP3,
written here again: `inT a b c` is `(a <|> b, c)`, `outT a b c` is `(a, c) <|> (b, c)`. Whole, they ask the same. The
statements about clients hold at every level. Registration and rollback are in
`Cleap/Bridge/E5Fixtures/FollowsMatch.lean`.
-/

namespace Cleap.Tests.REP6Match

open Cleap.Trace Cleap.Trace.Demand Cleap.Tests.TraceCount
open KicsLean (Answer DecisionMap Flags ID NonDet Normalize Probe Supply searchAt)

/-- The choice inside the pair. -/
def inT (a b c : Bool) : Tm [] Bits := .pair (.choice 1 (.lit a) (.lit b)) (.lit c)
/-- The choice outside. -/
def outT (a b c : Bool) : Tm [] Bits := .choice 1 (.pair (.lit a) (.lit c)) (.pair (.lit b) (.lit c))

@[logic] def fstIn : Bool := match (false <|> true, false) with | (a, _) => a
@[logic] def fstOut : Bool := match (false, false) <|> (true, false) with | (a, _) => a
@[logic] def sndIn : Bool := match (false <|> true, false) with | (_, b) => b
@[logic] def sndOut : Bool := match (false, false) <|> (true, false) with | (_, b) => b

/-! ## Both fields, inside and outside -/

/--
info: #logic_follows_match Cleap.Tests.REP6Match.sndOut: Cleap.Tests.REP6Match.sndOut.follows: at every level, `Cleap.Tests.REP6Match.sndOut` follows the supplied term
  (outT false true false).snd
`Cleap.Tests.REP6Match.sndOut.M1.L` returns the second field at every level: `Cleap.Tests.REP6Match.sndOut.follows.reads`.
Its choices are labelled [1]. The term and its labels are taken as given: that they are those of the written program is not checked
-/
#guard_msgs in
#logic_follows_match sndOut against (.snd (outT false true false)) as follows
#guard_msgs (drop info) in
#logic_follows_match sndIn against (.snd (inT false true false)) as follows
#guard_msgs (drop info) in
#logic_follows_match fstOut against (.fst (outT false true false)) as follows
#guard_msgs (drop info) in
#logic_follows_match fstIn against (.fst (inT false true false)) as follows

/-- **The two theorems, as a client writes them**: the helper is about the function that the generator wrote, with the
arm that the query passes; the other about the query. -/
example : ∀ n : Nat, Reads (fun _ y => y) (sndOut.M1.L n fun b => b) := sndOut.follows.reads
example : ∀ n : Nat, @Follows _root_.Bool.L inferInstance Bit (Own.outputs Bit) (sndOut.L n Supply.root)
    (.snd (outT false true false)) n := sndOut.follows

/-! ### Rounds: three nodes and one -/

/-- **The second field, at every level.** Outside, the choice has to be decided: two answers with three nodes, and
with two the search is cut after one. Inside, one answer with one node, and none without. The rounds are those of the
term, by its steps at reached maps (`Follows.roundOf_eq`); the kernel computes these at level zero. -/
theorem second_rounds (n : Nat) :
    roundOf (searchAt sndOut.L n 3) = (2, Flags.none, 3) ∧
    roundOf (searchAt sndOut.L n 2) = (1, { Flags.none with budgetCut := true }, 2) ∧
    roundOf (searchAt sndIn.L n 1) = (1, Flags.none, 1) ∧
    roundOf (searchAt sndIn.L n 0) = (0, { Flags.none with budgetCut := true }, 0) := by
  have o (b) : searchAt (reference (.snd (outT false true false))) n b = searchAt (reference _) 0 b :=
    search_level (fun D => refReads_same (reads_snd n) (reads_snd 0) follow_refBit D
      (program_alike (outT false true false) 0 Supply.root).knownRef) b
  have i (b) : searchAt (reference (.snd (inT false true false))) n b = searchAt (reference _) 0 b :=
    search_level (fun D => refReads_same (reads_snd n) (reads_snd 0) follow_refBit D
      (program_alike (inT false true false) 0 Supply.root).knownRef) b
  rw [(sndOut.follows n).roundOf_eq, (sndOut.follows n).roundOf_eq, (sndIn.follows n).roundOf_eq,
    (sndIn.follows n).roundOf_eq, o, o, i, i]
  decide +kernel

/-- **The first field** needs the choice in both: three nodes, and two are too few. -/
theorem first_rounds (n : Nat) :
    roundOf (searchAt fstOut.L n 3) = (2, Flags.none, 3) ∧
    roundOf (searchAt fstOut.L n 2) = (1, { Flags.none with budgetCut := true }, 2) ∧
    roundOf (searchAt fstIn.L n 3) = (2, Flags.none, 3) ∧
    roundOf (searchAt fstIn.L n 2) = (1, { Flags.none with budgetCut := true }, 2) := by
  have o (b) : searchAt (reference (.fst (outT false true false))) n b = searchAt (reference _) 0 b :=
    search_level (fun D => refReads_same (reads_fst n) (reads_fst 0) follow_refBit D
      (program_alike (outT false true false) 0 Supply.root).knownRef) b
  have i (b) : searchAt (reference (.fst (inT false true false))) n b = searchAt (reference _) 0 b :=
    search_level (fun D => refReads_same (reads_fst n) (reads_fst 0) follow_refBit D
      (program_alike (inT false true false) 0 Supply.root).knownRef) b
  rw [(fstOut.follows n).roundOf_eq, (fstOut.follows n).roundOf_eq, (fstIn.follows n).roundOf_eq,
    (fstIn.follows n).roundOf_eq, o, o, i, i]
  decide +kernel

/-- **Counts**: `false` twice outside and once inside, at every level and with no premise left. -/
theorem second_counts (n : Nat) :
    (valuesOf (Own.outputs Bit) (searchAt sndOut.L n 3).answers).count false = 2 ∧
    (valuesOf (Own.outputs Bit) (searchAt sndIn.L n 1).answers).count false = 1 := by
  have h := second_rounds n
  exact ⟨count_generated (d := 1) (sndOut.follows n) (congrArg (·.2.1.budgetCut) h.1) rfl,
    count_generated (d := 1) (sndIn.follows n) (congrArg (·.2.1.budgetCut) h.2.2.1) rfl⟩

/-- The decisions of an answer are at the term's places. -/
example {n : Nat} {v : Bool} {x : Answer _root_.Bool.L}
    (hx : Derives (Own.outputs Bit) (sndOut.L n Supply.root) v x) :
    (events (.snd (outT false true false)) (altsOf x.map)).map eventView =
      (x.map.map (decisionView (placeOf (.snd (outT false true false))))).reverse :=
  generated_places (sndOut.follows n) hx

/-! ### The same step by exposure

`AlikePair.second_step` uses REP3's rule, at one map. The alike pairs come from the general theorem of step REP2. -/

example (n : Nat) (D : DecisionMap) :
    InStep (SameValue .bit) (Normalize.probe D (sndOut.L n Supply.root))
      (KicsLean.Bool.L.probe D (sndL n (target (outT false true false) n))) :=
  AlikePair.second_step (p := program owners (outT false true false) n Supply.root)
    (program_alike (outT false true false) n Supply.root) (sndOut.follows.reads n) n D
example (n : Nat) (D : DecisionMap) :
    InStep (SameValue .bit) (Normalize.probe D (fstOut.L n Supply.root))
      (KicsLean.Bool.L.probe D (KicsLean.fst.L n (target (outT false true false) n))) :=
  AlikePair.first_step (p := program owners (outT false true false) n Supply.root)
    (program_alike (outT false true false) n Supply.root) (fstOut.follows.reads n) n D

/-! ## Other queries: names, shared values, a `match` inside a term -/

/-- The first of two runs of one named choice. -/
def firstRun : Tm [] Bit := .letN (coin 1) (.letS (.pair (.call .here) (.call .here)) (.fst (.var .here)))
#guard_msgs (drop info) in
#logic_follows_match gFst against firstRun as rep6
#guard_msgs (drop info) in
#logic_follows_match gSnd against (.snd (.pair (coin 1) (.choice 2 (.lit true) (.lit false)))) as rep6

/-- A shared choice in both fields, read once. -/
@[logic] def sharedFst : Bool := let c := (false <|> true); match (c, c) with | (a, _) => a
#guard_msgs (drop info) in
#logic_follows_match sharedFst against (.letS (coin 1) (.fst (.pair (.var .here) (.var .here)))) as follows

/-- The `match` as a field of the result: the theorem about values covers it, where a rule at one map would not. -/
@[logic] def inside : Bool × Bool := (match (false <|> true, false) with | (a, _) => a, true <|> false)
#guard_msgs (drop info) in
#logic_follows_match inside against (.pair (.fst (inT false true false)) (.choice 2 (.lit true) (.lit false)))
  as follows

/-- The result of the `match`, shared. -/
@[logic] def sharedResult : Bool × Bool := let r := (match (false <|> true, false) with | (a, _) => a); (r, r)
#guard_msgs (drop info) in
#logic_follows_match sharedResult against (.letS (.fst (inT false true false)) (.pair (.var .here) (.var .here)))
  as follows

/-! ### Without a `match`: the path of `#logic_follows`, and no helper -/

@[logic] def openSnd : Bool := let p := (false, false) <|> (true, false); p.2
/--
info: #logic_follows_match Cleap.Tests.REP6Match.openSnd: Cleap.Tests.REP6Match.openSnd.follows: at every level, `Cleap.Tests.REP6Match.openSnd` follows the supplied term
  (outT false true false).snd
It has no `match`, so there is no helper.
Its choices are labelled [1]. The term and its labels are taken as given: that they are those of the written program is not checked
-/
#guard_msgs in
#logic_follows_match openSnd against (.snd (outT false true false)) as follows
#guard_msgs (drop info) in
#logic_follows_match gShared against p4 as rep6

/-! ## Refuted -/

/-- **A swapped consumer.** The fields of these pairs are told apart by their values. -/
@[logic] def swapped : Bool := match (true <|> true, false <|> false) with | (_, b) => b
/--
error: #logic_follows_match: refuted: `Cleap.Tests.REP6Match.swapped` doesn't follow the supplied term
  ((Tm.choice 1 (Tm.lit true) (Tm.lit true)).pair (Tm.choice 2 (Tm.lit false) (Tm.lit false))).fst
The kernel computes, at level 2, that after 0 decision(s) the two ask for different things or end with different values (`Cleap.Trace.not_follows`).
At level 2 the generated program begins with the choice ID.prog [1] with arities [0, 0], and the translation of the term with the choice ID.prog [0] with arities [0, 0].
`Cleap.Tests.REP6Match.swapped.M1.L` returns the second field.
-/
#guard_msgs in
#logic_follows_match swapped against
  (.fst (.pair (.choice 1 (.lit true) (.lit true)) (.choice 2 (.lit false) (.lit false)))) as wrong
/-- Here the first decision is the same, and only the values differ. -/
example : howMany (.fst (outT false true false)) 1 true = some 1 ∧
    howMany (.snd (outT false true false)) 1 true = some 0 := ⟨rfl, rfl⟩
#guard_msgs (drop error) in
#logic_follows_match fstOut against (.snd (outT false true false)) as wrong

-- **Another decision site**: the unread choice is missing in the term, so the numbers move.
/--
error: #logic_follows_match: refuted: `Cleap.Tests.TraceCount.gSnd` doesn't follow the supplied term
  ((Tm.lit true).pair (Tm.choice 2 (Tm.lit true) (Tm.lit false))).snd
The kernel computes, at level 2, that after 0 decision(s) the two ask for different things or end with different values (`Cleap.Trace.not_follows`).
At level 2 the generated program begins with the choice ID.prog [1] with arities [0, 0], and the translation of the term with the choice ID.prog [0] with arities [0, 0].
`Cleap.Tests.TraceCount.gSnd.M1.L` returns the second field.
-/
#guard_msgs in
#logic_follows_match gSnd against (.snd (.pair (.lit true) (.choice 2 (.lit true) (.lit false)))) as wrong

/-! ### Agreement on the whole pair is no premise

`wholeIn` follows both terms. Its second field, by `match`, follows only the one of its own shape. -/

@[logic] def wholeIn : Bool × Bool := (false <|> true, false)
#guard_msgs (drop info) in
#logic_follows_match wholeIn against (inT false true false) as follows
/-- The whole pair of the other shape is in step too. The command finds no proof of it, and no difference. -/
theorem wholeIn_out (n : Nat) : Follows (Own.outputs Bits) (wholeIn.L n Supply.root) (outT false true false) n :=
  fun d D hD => by
    have e : Normalize.probe D (target (inT false true false) n) =
        Normalize.probe D (target (outT false true false) n) := by
      refine (congrArg (fun q => Probe.seq2 KicsLean.Pair.L.mk q _)
        (follow_refBit.choice D (.prog [0]) [0, 0] _)).trans ?_
      refine Eq.trans ?_ (follow_refPair.choice D (.prog [0]) [0, 0] _).symm
      rw [seq2_eq_andThen, andThen_askChoice]
      exact askChoice_congr fun
        | 0 | 1 | _ + 2 => rfl
    rw [← e]
    exact wholeIn.follows n d D hD
#guard_msgs (drop error) in
#logic_follows_match sndIn against (.snd (outT false true false)) as wrong
/-- What the refusal rests on, at every level. -/
theorem sndIn_out (n : Nat) : ¬ Follows (Own.outputs Bit) (sndIn.L n Supply.root) (.snd (outT false true false)) n :=
  fun h => by
    have h := h 0 [] List.mem_cons_self
    cases n <;> exact nomatch h

/-! ## No proof found, and no refutation

The first fields of the two pairs do ask the same, so nothing can be refuted here. The scrutinees have different
shapes, so the equation doesn't hold either. -/

/--
error: #logic_follows_match: no proof found: the two aren't equal by computation. At level 2 the generated program begins with the choice ID.prog [0] with arities [0, 0], and the translation of the term with the choice ID.prog [0] with arities [0, 0].
`Cleap.Tests.REP6Match.fstOut.M1.L` returns the first field.
This refutes nothing: at level 2 no difference was found within 6 decisions
-/
#guard_msgs in
#logic_follows_match fstOut against (.fst (inT false true false)) as other
/-- The claim is true. -/
theorem fstOut_in (n : Nat) : Follows (Own.outputs Bit) (fstOut.L n Supply.root) (.fst (inT false true false)) n :=
  fun d D hD => by
    have e : Normalize.probe D (target (.fst (inT false true false)) n) =
        Normalize.probe D (target (.fst (outT false true false)) n) := by
      cases n <;>
      · refine (follow_refBit.choice D (.prog [0]) [0, 0] _).trans
          (Eq.trans ?_ (follow_refBit.choice D (.prog [0]) [0, 0] _).symm)
        exact askChoice_congr fun
          | 0 | 1 | _ + 2 => rfl
    rw [e]
    exact fstOut.follows n d D hD

/-! ## Not supported -/

section Unsupported
set_option linter.unusedVariables false

@[logic] def capturing : Bool := let c := (false <|> true); match (true, false) with | (_, _) => c
/-- error: #logic_follows_match: not supported: the arm of `Cleap.Tests.REP6Match.capturing.M1.L` uses names from outside the `match` -/
#guard_msgs in
#logic_follows_match capturing against (coin 1) as follows

@[logic] def nested : Bool :=
  match (match ((false <|> true, true), false) with | (p, _) => p) with | (a, _) => a
/-- error: #logic_follows_match: not supported: `Cleap.Tests.REP6Match.nested` has more than one `match`; one is taken here -/
#guard_msgs in
#logic_follows_match nested against (coin 1) as follows

@[logic] def ofPair : Bool × Bool := match ((false <|> true, true), false) with | (p, _) => p
#guard_msgs (drop error) in
#logic_follows_match ofPair against (.pair (coin 1) (.lit true)) as follows

/-- error: #logic_follows_match: not supported: `Cleap.Tests.TraceCount.gIf.M1.L` doesn't have one arm; only a `match` with a single arm is taken -/
#guard_msgs in
#logic_follows_match gIf against (coin 1) as rep6

/--
error: #logic_follows_match: not supported: the term has an `if`:
  (coin 1).ite (coin 2) (coin 3)
-/
#guard_msgs in
#logic_follows_match fstIn against (.ite (coin 1) (coin 2) (coin 3)) as other

/-- error: #logic_follows_match: `Cleap.Tests.REP6Match.fstIn.follows` already exists; the generator does not overwrite or reuse it -/
#guard_msgs in
#logic_follows_match fstIn against (.fst (inT false true false)) as follows

end Unsupported

/-! ### The consumer of the constructor

`match p with | (_, _) => false` returns no field, and C6's language has no term for it. So the command refuses it, and
its meaning is stated here against REP3's reference consumer. -/

@[logic] def seenOut : Bool := match (false, false) <|> (true, true) with | (_, _) => false
/--
error: #logic_follows_match: not supported: the arm of `Cleap.Tests.REP6Match.seenOut.M1.L` doesn't return a bound field, but
  Bool.L.false
-/
#guard_msgs in
#logic_follows_match seenOut against (.lit false) as follows

theorem reads_seenOut : ∀ n, Reads (fun _ _ => .false) (seenOut.M1.L n fun _ => .false) := reads_levels
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-- **It asks for the constructor and nothing else**: of any alike pairs, whatever their fields are. -/
theorem seenOut_step {R S : _root_.Bool.L → KicsLean.Bool.L → Prop} {p : BitPair}
    {p' : KicsLean.Pair.L KicsLean.Bool.L KicsLean.Bool.L} (h : AlikePair R S p p') (n : Nat) (D : DecisionMap) :
    InStep (SameValue .bit) (Normalize.probe D (seenOut.M1.L n (fun _ => .false) p))
      (KicsLean.Bool.L.probe D (seenRef p')) :=
  Exposes.consumer (reads_seenOut n) reads_seenRef follow_bit follow_refBit (.inl h.known) h.knownRef
    ((h.exposes D).imp fun _ _ _ => .value ⟨false, rfl, rfl⟩)

/-! ## The premise that the pair is known

At level zero the generated `match` is cut on an unknown pair, and the owner's projection opens it. So the two are
different functions, and `Reads` says nothing of an unknown pair. -/

/-- The map at which the unknown pair `[0]` is a pair. -/
def opened : DecisionMap := [(.prog [0], .ctor 0 2)]

theorem hole_zero : Normalize.probe opened (sndOut.M1.L 0 (fun b => b) (.hole (.prog [0]))) = .cut ∧
    Normalize.probe opened (Prod.L.sndO (.hole (.prog [0]) : BitPair)) = .value (.hole (.arg 1 (.prog [0]))) :=
  ⟨(follow_bit.choice opened (.prog [0]) [2] _).trans rfl, (follow_bit.choice opened (.prog [0]) [2] _).trans rfl⟩

theorem not_owner_projection : ¬ ∀ (n : Nat) (p : BitPair), sndOut.M1.L n (fun b => b) p = Prod.L.sndO p := fun h => by
  have e := hole_zero
  rw [h 0, e.2] at e
  exact nomatch e.1

theorem hole_fails : ¬ OpensHoles (Normalize.probe (α := _root_.Bool.L)) (fun _ y => y)
    (sndOut.M1.L 0 fun b => b) := fun h => nomatch hole_zero.1.symm.trans (h opened (.prog [0]))

/-- No alike pair is unknown. -/
example {R S : _root_.Bool.L → KicsLean.Bool.L → Prop} (i : ID) (p' : KicsLean.Pair.L _ _) :
    ¬ AlikePair R S (.hole i) p' := fun h => h.known

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP6Match.sndOut.follows' does not depend on any axioms -/
#guard_msgs in #print axioms sndOut.follows
/-- info: 'Cleap.Tests.REP6Match.second_rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms second_rounds
/-- info: 'Cleap.Tests.REP6Match.seenOut_step' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms seenOut_step

end Cleap.Tests.REP6Match
