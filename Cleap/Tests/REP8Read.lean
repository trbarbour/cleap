import Cleap.Bridge.REP8Read
import Cleap.Tests.REP6Match
import Cleap.Tests.REP7Read

/-!
# Cleap.Tests.REP8Read: a written `match`, from its syntax to a proof (step REP8)

doc/TASK-LEAN-AFTER-476.md, REP8; `Cleap/Bridge/REP8Text.lean`, `Cleap/Bridge/REP8Read.lean`. For each program these are
written by hand, **before** the command that reads it: `…Origins`, where its choices stand; `…Match`, the `match` with its
binders and its arm; `…Sites`, the label that the choice of each identity should have. The command proves at every level
that the generated query follows the term that was read. The labels are compared with `…Sites` apart from that.

`(false <|> true, false)` is the choice inside the pair, `(false, false) <|> (true, false)` the choice of pairs.
-/

namespace Cleap.Tests.REP8Read

open Cleap.Trace Cleap.Tests.TraceCount Cleap.Tests.REP6Match Cleap.Tests.REP2Labels Cleap.Tests.GeneratedTrace
open Cleap.Trace.Demand (Reads)
open KicsLean (Answer DecisionMap ID Normalize Supply)

/-! ## Both fields, inside and outside -/

/-- `match (` has 7 bytes and `false ` has 6. -/
def inOrigins : List Pos := [⟨0, 13⟩]
/-- `match (false, false) ` has 21 bytes. -/
def outOrigins : List Pos := [⟨0, 21⟩]
/-- `match (false <|> true, false) with | (` has 38 bytes. -/
def fstInMatch : List Occurrence := [⟨⟨0, 0⟩, .named "a" 38, .wild 41, "a", 47⟩]
def sndInMatch : List Occurrence := [⟨⟨0, 0⟩, .wild 38, .named "b" 41, "b", 47⟩]
/-- `match (false, false) <|> (true, false) with | (` has 47 bytes. -/
def fstOutMatch : List Occurrence := [⟨⟨0, 0⟩, .named "a" 47, .wild 50, "a", 56⟩]
def sndOutMatch : List Occurrence := [⟨⟨0, 0⟩, .wild 47, .named "b" 50, "b", 56⟩]
/-- The only choice, in all four. -/
def oneSite : ID → Option Nat
  | .prog [0] => some 1
  | _ => none

/-- info: #logic_written_match: `Cleap.Tests.REP8Read.wFstIn.follows`: at every level, `Cleap.Tests.REP8Read.wFstIn` follows the term of its text, `Cleap.Tests.REP8Read.wFstIn.written`. Its choices: 1 in `wFstIn` at byte 13. Its `match`: in `wFstIn` at byte 0, with the binders `a` at byte 38 and `_` at byte 41, returns the first field, by `a` at byte 47, and `Cleap.Tests.REP8Read.wFstIn.M1.L` does so at every level: `Cleap.Tests.REP8Read.wFstIn.follows.reads` -/
#guard_msgs in
#logic_written_match as follows
@[logic] def wFstIn : Bool := match (false <|> true, false) with | (a, _) => a
#logic_written_match_end

#guard_msgs (drop info) in
#logic_written_match as follows
@[logic] def wSndIn : Bool := match (false <|> true, false) with | (_, b) => b
#logic_written_match_end

#guard_msgs (drop info) in
#logic_written_match as follows
@[logic] def wFstOut : Bool := match (false, false) <|> (true, false) with | (a, _) => a
#logic_written_match_end

#guard_msgs (drop info) in
#logic_written_match as follows
@[logic] def wSndOut : Bool := match (false, false) <|> (true, false) with | (_, b) => b
#logic_written_match_end

/-- The text, by hand. -/
example : wFstIn.written = ⟨[], ⟨"wFstIn", .bit,
    .matchPair 0 (.pair (.choice 13 (.lit false) (.lit true)) (.lit false)) (.named "a" 38) (.wild 41) "a" 47⟩⟩ := rfl

example : wFstIn.written.origins = inOrigins ∧ wFstIn.written.occurrences = fstInMatch := ⟨rfl, rfl⟩
example : wSndIn.written.origins = inOrigins ∧ wSndIn.written.occurrences = sndInMatch := ⟨rfl, rfl⟩
example : wFstOut.written.origins = outOrigins ∧ wFstOut.written.occurrences = fstOutMatch := ⟨rfl, rfl⟩
example : wSndOut.written.origins = outOrigins ∧ wSndOut.written.occurrences = sndOutMatch := ⟨rfl, rfl⟩

/-- The terms are those that step REP6 was given by hand. -/
example : wFstIn.written.source = .fst (inT false true false) := rfl
example : wSndIn.written.source = .snd (inT false true false) := rfl
example : wFstOut.written.source = .fst (outT false true false) := rfl
example : wSndOut.written.source = .snd (outT false true false) := rfl

/-- **What the command proves, written out.** -/
example : ∀ n : Nat, @Follows _root_.Bool.L inferInstance Bit (Own.outputs Bit) (wSndOut.L n Supply.root)
    wSndOut.written.source n := wSndOut.follows
example : ∀ n : Nat, Reads (fun _ y => y) (wSndOut.M1.L n fun b => b) := wSndOut.follows.reads

/-- The labels, at the places fixed by hand. The second field of the inner choice asks for nothing. -/
example : agreesOn oneSite wFstIn.written.source 1 = true ∧ agreesOn oneSite wFstOut.written.source 1 = true ∧
    agreesOn oneSite wSndOut.written.source 1 = true ∧ agreesOn (fun _ => none) wSndIn.written.source 0 = true := by
  decide

/-- **For every answer of the generated query**, at every level: its decisions are the events of the text. -/
theorem sndOut_places {n : Nat} {v : Bool} {x : Answer _root_.Bool.L}
    (hx : Derives (Own.outputs Bit) (wSndOut.L n Supply.root) v x) :
    (events wSndOut.written.source (altsOf x.map)).map eventView =
      (x.map.map (decisionView oneSite)).reverse :=
  frozen_events (wSndOut.follows n) (by decide : agreesOn oneSite _ 1 = true) hx

/-- **The only term that stands for the text**, and its one projection is the `match` of the text. -/
example (t : Tm [] Bit) (h : wSndOut.written.StandsFor t) : t = .snd (outT false true false) :=
  Except.ok.inj (((wSndOut.written.candidate_iff (by decide) t).mpr h).symm.trans
    (wSndOut.written.source_eq rfl))
example (t : Tm [] Bit) (h : wSndOut.written.StandsFor t) : t.projections.map some = [some .second] :=
  (wSndOut.written.occurrences_proj h).symm

/-! ### The earlier commands as controls

They accept the same query with the same term, and say what they said before. -/

#guard_msgs (drop info) in
#logic_follows_match wFstOut against wFstOut.written.source as control
#guard_msgs (drop info) in
#logic_follows_match wSndIn against (.snd (inT false true false)) as control
example : ∀ n : Nat, Follows (Own.outputs Bit) (wFstOut.L n Supply.root) wFstOut.written.source n := wFstOut.control

/-! ## Exchanged labels -/

/-- `match (false ` has 13 bytes, and the closing parenthesis of the first pair is byte 27. -/
def nestOrigins : List Pos := [⟨0, 13⟩, ⟨0, 29⟩]
def nestMatch : List Occurrence := [⟨⟨0, 0⟩, .named "a" 55, .wild 58, "a", 64⟩]
/-- The generator numbers a choice after its operands, so here too the outer one is the second. -/
def nestSites : ID → Option Nat
  | .prog [0] => some 1
  | .prog [1] => some 2
  | _ => none

#guard_msgs (drop info) in
#logic_written_match as follows
@[logic] def wNest : Bool := match (false <|> true, true) <|> (true, false) with | (a, _) => a
#logic_written_match_end

example : wNest.written.origins = nestOrigins ∧ wNest.written.occurrences = nestMatch := ⟨rfl, rfl⟩
/-- The term with the labels `s` inside and `s'` outside. -/
def nestT (s s' : Nat) : Tm [] Bit :=
  .fst (.choice s' (.pair (.choice s (.lit false) (.lit true)) (.lit true)) (.pair (.lit true) (.lit false)))
example : wNest.written.source = nestT 1 2 := rfl
theorem nest_agrees : agreesOn nestSites wNest.written.source 2 = true := by decide

-- **The generated query follows the term with the labels exchanged as well.**
#guard_msgs (drop info) in
#logic_follows_match wNest against nestT 2 1 as relabelled
/-- **The places fixed by hand refuse it**, at the first demanded event: the text begins with 2, and this term with 1. -/
theorem relabelled_fails : agreesOn nestSites (nestT 2 1) 2 = false ∧
    (events wNest.written.source [false, true]).map (·.site) = [2, 1] ∧
    (events (nestT 2 1) [false, true]).map (·.site) = [1, 2] := by decide
/-- And it doesn't stand for the text. -/
theorem relabelled_not : ¬ wNest.written.StandsFor (nestT 2 1) := fun h =>
  nomatch ((wNest.written.candidate_iff (by decide) _).mpr h : Except.ok (nestT 1 2) = Except.ok (nestT 2 1))

/-! ## An unused choice -/

/-- `match (true ` has 12 bytes; the second component begins at byte 23. -/
def unusedOrigins : List Pos := [⟨0, 12⟩, ⟨0, 29⟩]
def unusedMatch : List Occurrence := [⟨⟨0, 0⟩, .wild 47, .named "b" 50, "b", 56⟩]
/-- Only the second is ever decided. -/
def unusedSites : ID → Option Nat
  | .prog [1] => some 2
  | _ => none

#guard_msgs (drop info) in
#logic_written_match as follows
@[logic] def wUnused : Bool := match (true <|> false, false <|> true) with | (_, b) => b
#logic_written_match_end

example : wUnused.written.origins = unusedOrigins ∧ wUnused.written.occurrences = unusedMatch := ⟨rfl, rfl⟩
def unusedT (s : Nat) : Tm [] Bit :=
  .snd (.pair (.choice s (.lit true) (.lit false)) (.choice 2 (.lit false) (.lit true)))
example : wUnused.written.source = unusedT 1 := rfl
example : agreesOn unusedSites wUnused.written.source 1 = true := by decide

-- **A wrong label on the unused choice passes the proof and the table**, since nothing asks for it. The comparison with
-- the text sees it.
#guard_msgs (drop info) in
#logic_follows_match wUnused against unusedT 7 as wrongLabel
theorem unused_label : agreesOn unusedSites (unusedT 7) 1 = true ∧ ¬ wUnused.written.StandsFor (unusedT 7) :=
  ⟨by decide, fun h =>
    nomatch ((wUnused.written.candidate_iff (by decide) _).mpr h : Except.ok (unusedT 1) = Except.ok (unusedT 7))⟩

/-! ## Shadowing -/

/-- `let b := ` has 9 bytes, the second `let` is at byte 25, and the `match` at byte 50. -/
def shadowOrigins : List Pos := [⟨0, 15⟩, ⟨0, 39⟩]
def shadowMatch : List Occurrence := [⟨⟨0, 50⟩, .named "b" 71, .wild 74, "b", 80⟩]
/-- The `b` of the arm is the pattern's, and so the outer `a`. -/
def shadowSites : ID → Option Nat
  | .prog [1] => some 2
  | _ => none

#guard_msgs (drop info) in
#logic_written_match as follows
@[logic] def wShadow : Bool := let b := false <|> true; let a := true <|> false; match (a, b) with | (b, _) => b
#logic_written_match_end

example : wShadow.written.origins = shadowOrigins ∧ wShadow.written.occurrences = shadowMatch := ⟨rfl, rfl⟩
def shadowT (body : Tm [.shared Bit, .shared Bit] Bit) : Tm [] Bit :=
  .letS (coin 1) (.letS (.choice 2 (.lit true) (.lit false)) body)
example : wShadow.written.source = shadowT (.fst (.pair (.var .here) (.var (.there .here)))) := rfl
example : agreesOn shadowSites wShadow.written.source 1 = true := by decide
-- **The reading with the outer `b` is refuted.**
/--
error: #logic_follows_match: refuted: `Cleap.Tests.REP8Read.wShadow` doesn't follow the supplied term
  shadowT (Tm.var Var.here.there)
The kernel computes, at level 2, that after 0 decision(s) the two ask for different things or end with different values (`Cleap.Trace.not_follows`).
At level 2 the generated program begins with the choice ID.prog [1] with arities [0, 0], and the translation of the term with the choice ID.prog [0] with arities [0, 0].
`Cleap.Tests.REP8Read.wShadow.M1.L` returns the first field.
-/
#guard_msgs in
#logic_follows_match wShadow against shadowT (.var (.there .here)) as wrong

/-- The value that is taken apart doesn't see the pattern: its `a` is the outer one. -/
def innerMatch : List Occurrence := [⟨⟨0, 25⟩, .named "a" 49, .wild 52, "a", 58⟩]
#guard_msgs (drop info) in
#logic_written_match as follows
@[logic] def wInner : Bool := let a := false <|> true; match (a, true) with | (a, _) => a
#logic_written_match_end
example : wInner.written.occurrences = innerMatch := rfl
example : wInner.written.source = .letS (coin 1) (.fst (.pair (.var .here) (.lit true))) := rfl

/-! ## The `match` elsewhere -/

/-- The values of the pairs exchanged, against which `Cleap/Tests/REP8Refused.lean` compares `wFstOut`. -/
example : outT true false false = .choice 1 (.pair (.lit true) (.lit false)) (.pair (.lit false) (.lit false)) := rfl
#guard_msgs (drop info) in
#logic_written_match as follows
@[logic] def wOther : Bool := match (true, false) <|> (false, false) with | (a, _) => a
#logic_written_match_end
example : wOther.written.source = .fst (outT true false false) := rfl

/-- **In a definition that runs twice**: one written `match`, one generated function, two runs. -/
def callsOrigins : List Pos := [⟨0, 13⟩]
def callsMatch : List Occurrence := [⟨⟨0, 0⟩, .named "a" 38, .wild 41, "a", 47⟩]
def callsSites : ID → Option Nat
  | .prog [0, 0] => some 1
  | .prog [0, 1] => some 1
  | _ => none

#guard_msgs (drop info) in
#logic_written_match as follows
@[logic] def half : Bool := match (false <|> true, false) with | (a, _) => a
@[logic] def wCalls : Bool × Bool := (half, half)
#logic_written_match_end

example : wCalls.written.origins = callsOrigins ∧ wCalls.written.occurrences = callsMatch := ⟨rfl, rfl⟩
example : wCalls.written.source =
    .letN (.fst (inT false true false)) (.pair (.call .here) (.call .here)) := rfl
example : agreesOn callsSites wCalls.written.source 2 = true := by decide
/-- The helper is about the function of the definition, and the theorem about the query. -/
example : ∀ n : Nat, Reads (fun x _ => x) (half.M1.L n fun a => a) := wCalls.follows.reads

-- **Its result shared**: one run, read twice.
#guard_msgs (drop info) in
#logic_written_match as follows
@[logic] def wResult : Bool × Bool := let r := (match (false <|> true, false) with | (a, _) => a); (r, r)
#logic_written_match_end
example : wResult.written.source = .letS (.fst (inT false true false)) (.pair (.var .here) (.var .here)) := rfl
example : wResult.written.occurrences = [⟨⟨0, 10⟩, .named "a" 48, .wild 51, "a", 57⟩] := rfl

-- **A value from a definition of the block**, as one alternative; and an arm in parentheses.
#guard_msgs (drop info) in
#logic_written_match as follows
@[logic] def some_ : Bool × Bool := (false <|> true, true)
@[logic] def wPart : Bool := match some_ <|> (true, false) with | (_, b) => (b)
#logic_written_match_end
example : wPart.written.origins = [⟨0, 7⟩, ⟨1, 12⟩] := rfl
example : wPart.written.source =
    .letN (inT false true true) (.snd (.choice 2 (.call .here) (.pair (.lit true) (.lit false)))) := rfl

/-- **The usual layout**: line breaks count as bytes. -/
def layoutMatch : List Occurrence := [⟨⟨0, 0⟩, .wild 40, .named "b" 43, "b", 49⟩]
#guard_msgs (drop info) in
#logic_written_match as follows
/-- A doc comment. -/
@[logic] def wLayout : Bool :=
  match (false <|> true, false) with
  | (_, b) => b
#logic_written_match_end
example : wLayout.written.occurrences = layoutMatch := rfl
example : wLayout.written.source = wSndIn.written.source := rfl

/-! ## The premise of the preservation lemma

`MBlock.candidate_iff` asks that no two choices have one place. Without that two terms can stand for one text. The
reader can't make such a block, and the command checks it. -/

/-- Two choices at the byte 7. -/
def twoAtOne : MBlock := ⟨[], ⟨"q", .bit, .matchPair 0 (.pair (.choice 7 (.lit false) (.lit true))
  (.choice 7 (.lit false) (.lit true))) (.named "a" 30) (.wild 33) "a" 39⟩⟩

theorem needs_nodup : ¬ twoAtOne.origins.Nodup ∧ ∃ t t' : Tm [] Bit,
    twoAtOne.StandsFor t ∧ twoAtOne.StandsFor t' ∧ t ≠ t' := by
  have h (s s' : Nat) (hs : twoAtOne.originOf s = some ⟨0, 7⟩) (hs' : twoAtOne.originOf s' = some ⟨0, 7⟩) :
      twoAtOne.StandsFor (.fst (.pair (coin s) (coin s'))) :=
    .query (.matchPair (σ := .first) (.pair (.choice hs (.lit _) (.lit _)) (.choice hs' (.lit _) (.lit _)))
      (.first nofun))
  exact ⟨by decide, _, _, h 1 2 rfl rfl, h 2 1 rfl rfl, nofun⟩

/-! ## Texts without a `match` are read as before

`Block.candidate_toM` says that they have the same candidate. That the two readers agree on the syntax is tested. -/

open Lean Cleap.Bridge.REP7Read Cleap.Bridge.REP8Read in
/-- Reads the declarations with both readers and compares. Declares nothing. -/
elab "#same_reading" ds:command* "#same_reading_end" : command => do
  let ds := ds.map (·.raw)
  match readBlock .missing ds, readMBlock .missing ds with
  | .ok b, .ok b' => unless b.toM = b' do throwError "the two readers disagree"
  | .error (_, e), .error (_, e') => unless e == e' do throwError "other refusals: {e}; {e'}"
  | _, _ => throwError "only one of the readers accepts"

#same_reading
@[logic] def pick : Bool := false <|> true
@[logic] def q : (Bool × Bool) := let x := (pick <|> true); let y := ((x, x) <|> (pick, false)); y
#same_reading_end
#same_reading
@[logic] def r : Bool := (true, false).1
#same_reading_end
#same_reading
def r : Bool := true
#same_reading_end

example : REP7Read.wTwo.written.toM.candidate = .ok p5 := (Block.candidate_toM _).trans rfl

/-! ## The premise that the pair is known

As in step REP6: at level zero the generated function is cut on an unknown pair, and the owner's projection opens it.
`Reads` says nothing of an unknown pair, and a text of the language has none. -/

theorem hole_zero :
    Normalize.probe opened (wSndOut.M1.L 0 (fun b => b) (.hole (.prog [0]))) = .cut ∧
    Normalize.probe opened (Prod.L.sndO (.hole (.prog [0]) : BitPair)) = .value (.hole (.arg 1 (.prog [0]))) :=
  REP6Match.hole_zero

/-! ## Two `match`es: which function belongs to which

The command refuses these. The generator numbers its functions within one definition: the `match` in a value before the
one that takes it apart, and that one before those in its arm. `MText.occurrences` lists them in the same order. -/

@[logic] def twoFirst : Bool × Bool :=
  (match (false <|> true, true) with | (a, _) => a, match (true, true <|> false) with | (a, _) => a)
def twoFirstT : Tm [] Bits :=
  .pair (.fst (inT false true true)) (.fst (.pair (.lit true) (.choice 2 (.lit true) (.lit false))))

theorem reads₁ : ∀ n, Reads (fun x _ => x) (twoFirst.M1.L n fun a => a) := reads_levels
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem reads₂ : ∀ n, Reads (fun x _ => x) (twoFirst.M2.L n fun a => a) := reads_levels
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-- The translation in which one function stands at both places. -/
def with₁ (n : Nat) : Own.L Bits :=
  program (matched (Matchers.ofFst (fun n => twoFirst.M1.L n fun a => a) reads₁)) twoFirstT n Supply.root
def with₂ (n : Nat) : Own.L Bits :=
  program (matched (Matchers.ofFst (fun n => twoFirst.M2.L n fun a => a) reads₂)) twoFirstT n Supply.root

/-- **The kernel accepts either function at both places**, because it unfolds them to the same thing. So a proof that
goes through doesn't say which function stands where. That has to come from the record of the occurrences. -/
theorem either (n : Nat) : twoFirst.L n Supply.root = with₁ n ∧ twoFirst.L n Supply.root = with₂ n := by
  constructor <;> cases n <;> rfl

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP8Read.wFstIn.follows' does not depend on any axioms -/
#guard_msgs in #print axioms wFstIn.follows
/-- info: 'Cleap.Tests.REP8Read.sndOut_places' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sndOut_places
/-- info: 'Cleap.Tests.REP8Read.relabelled_not' depends on axioms: [propext] -/
#guard_msgs in #print axioms relabelled_not

end Cleap.Tests.REP8Read
