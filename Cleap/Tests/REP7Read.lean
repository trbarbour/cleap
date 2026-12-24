import Cleap.Bridge.REP7Read
import Cleap.Bridge.REP2Follows
import Cleap.Tests.REP2Labels

/-!
# Cleap.Tests.REP7Read: generated queries against the text that they were written as (step REP7)

doc/TASK-LEAN-AFTER-451.md, REP7; `Cleap/Bridge/REP7Text.lean`, `Cleap/Bridge/REP7Read.lean`. For each program two
things are written here by hand, **before** the command that reads it: `…Origins`, where its choices stand in the
text, and `…Sites`, the label that the choice of each identity should have. Then

1. the reader's record is compared with `…Origins`;
2. `#logic_follows` proves that the real lift follows the term that was read;
3. `agreesOn` compares every event of every trace with `…Sites`.

No table is computed from a term. The labels count the operators `<|>` in the order of the text, from 1, the
definitions of a block before its query. An identity `.prog [k]` is the generator's number `k`, where a choice comes
after both of its operands; `.prog [k, j]` is number `k` in the code that the use number `j` runs.
-/

namespace Cleap.Tests.REP7Read

open Cleap.Trace Cleap.Tests.TraceCount Cleap.Tests.GeneratedTrace Cleap.Tests.REP2Labels
open KicsLean (Answer ID Supply)

/-! ## One shared choice that is read twice -/

/-- `let x := ` has 9 bytes and `false ` has 6. -/
def sharedOrigins : List Pos := [⟨0, 15⟩]
def sharedSites : ID → Option Nat
  | .prog [0] => some 1
  | _ => none

/-- info: #logic_written: `Cleap.Tests.REP7Read.wShared.written` is the text of `Cleap.Tests.REP7Read.wShared`. Its choices: 1 in `wShared` at byte 15 -/
#guard_msgs in
#logic_written
@[logic] def wShared : Bool × Bool := let x := false <|> true; (x, x)
#logic_written_end

/-- The text, by hand. -/
example : wShared.written = ⟨[], ⟨"wShared", .pair .bit .bit,
    .letIn "x" (.choice 15 (.lit false) (.lit true)) (.pair (.name "x") (.name "x"))⟩⟩ := rfl
example : wShared.written.source = p4 := rfl
example : wShared.written.origins = sharedOrigins := rfl

/--
info: #logic_follows Cleap.Tests.REP7Read.wShared: Cleap.Tests.REP7Read.wShared.follows: at every level, `Cleap.Tests.REP7Read.wShared` follows the supplied term
  wShared.written.source ⋯
Its choices are labelled [1]. The term and its labels are taken as given: that they are those of the written program is not checked
-/
#guard_msgs in
#logic_follows wShared against wShared.written.source as follows
example : agreesOn sharedSites wShared.written.source 1 = true := by decide

/-! ## Two choices, and the labels exchanged -/

/-- `(false ` has 7 bytes; the second component begins at byte 17. -/
def twoOrigins : List Pos := [⟨0, 7⟩, ⟨0, 23⟩]

#guard_msgs (drop info) in
#logic_written
@[logic] def wTwo : Bool × Bool := (false <|> true, false <|> true)
#logic_written_end

example : wTwo.written.source = p5 := rfl
example : wTwo.written.origins = twoOrigins := rfl
#guard_msgs (drop info) in
#logic_follows wTwo against wTwo.written.source as follows

-- `twoSites` is the table of `Cleap/Tests/GeneratedTrace.lean`, written there by hand: the first component is 1.
theorem two_agrees : agreesOn twoSites wTwo.written.source 2 = true := by decide

/-- **For every answer of the real lift**, at every level: its decisions, oldest first, are the events of the text, at
the places fixed by hand. -/
theorem two_places {n : Nat} {v : Bool × Bool} {x : Answer Pairs}
    (hx : Derives (Own.outputs Bits) (wTwo.L n Supply.root) v x) :
    (events wTwo.written.source (altsOf x.map)).map eventView = demands twoSites x :=
  frozen_events (wTwo.follows n) two_agrees hx

/-- **The relabelled `p5` passes the first comparison**: the real lift follows it too, at every level. -/
example (n : Nat) : Follows (Own.outputs Bits) (wTwo.L n Supply.root) relabelled n :=
  follows_of_eq relabelled n rfl
#guard_msgs (drop info) in
#logic_follows wTwo against relabelled as followsRelabelled

/-- **And fails the second**, at the first demanded event: the text begins at 1 and this term at 2. -/
theorem relabelled_fails : agreesOn twoSites relabelled 2 = false ∧
    mismatch (demands twoSites mixedAnswer) ((events relabelled [false, true]).map eventView) =
      some (0, some 1, some 2) := by decide

/-- It doesn't stand for the text either, since only the candidate does. -/
theorem relabelled_not : ¬ wTwo.written.StandsFor relabelled := fun h =>
  nomatch ((wTwo.written.candidate_iff (by decide) relabelled).mpr h : Except.ok p5 = Except.ok relabelled)
example : wTwo.written.StandsFor wTwo.written.source :=
  (wTwo.written.candidate_iff (by decide) _).mp (wTwo.written.source_eq rfl)

/-- **Why the table has to be fixed apart**: against places that are read off the term itself, it agrees. -/
example : agreesOn (placeOf relabelled) relabelled 2 = true := by decide

/-- One label for two operators. Again the lift follows it; the second event is the wrong one. -/
def merged : Tm [] Bits := .pair (coin 1) (coin 1)
#guard_msgs (drop info) in
#logic_follows wTwo against merged as followsMerged
example : agreesOn twoSites merged 2 = false ∧
    mismatch (demands twoSites mixedAnswer) ((events merged [false, true]).map eventView) =
      some (1, some 2, some 1) := by decide

/-! ## One operator that runs twice: two fresh calls -/

/-- The only operator is in `pick`, the first declaration. -/
def bothOrigins : List Pos := [⟨0, 6⟩]
/-- **Two identities, one label**: the use number 0 of `pick` and the use number 1. -/
def bothSites : ID → Option Nat
  | .prog [0, 0] => some 1
  | .prog [0, 1] => some 1
  | _ => none

#guard_msgs (drop info) in
#logic_written
@[logic] def pick : Bool := false <|> true
@[logic] def wBoth : Bool × Bool := (pick, pick)
#logic_written_end

example : wBoth.written.source = twice := rfl
example : wBoth.written.origins = bothOrigins := rfl
#guard_msgs (drop info) in
#logic_follows wBoth against wBoth.written.source as follows
example : agreesOn bothSites wBoth.written.source 2 = true := by decide

/-- A run of the program has two invocations of the one place. -/
example : invocations (events wBoth.written.source [false, true]) = [(⟨1, 0⟩, false), (⟨1, 1⟩, true)] := by decide
/-- The text with two operators has the same traces, and the lift doesn't follow it. -/
example : traces wBoth.written.source 2 = traces wTwo.written.source 2 := rfl
#guard_msgs (drop error) in
#logic_follows wBoth against wTwo.written.source as wrong

/-! ### One call, shared -/

def onceSites : ID → Option Nat
  | .prog [0, 0] => some 1
  | _ => none

#guard_msgs (drop info) in
#logic_written
@[logic] def pickOnce : Bool := false <|> true
@[logic] def wOnce : Bool × Bool := let r := pickOnce; (r, r)
#logic_written_end

example : wOnce.written.origins = [⟨0, 6⟩] := rfl
#guard_msgs (drop info) in
#logic_follows wOnce against wOnce.written.source as follows
example : agreesOn onceSites wOnce.written.source 1 = true := by decide
/-- The two programs differ in what is shared, and each lift refutes the other's text. -/
example : traces wOnce.written.source 1 = some [([false], (false, false)), ([true], (true, true))] := rfl
#guard_msgs (drop error) in
#logic_follows wOnce against wBoth.written.source as wrong
#guard_msgs (drop error) in
#logic_follows wBoth against wOnce.written.source as wrong

/-! ### Which run comes first depends on the run

`x` and `y` are two runs of one operator, with fixed identities. The outer choice decides which is demanded first. So an
invocation is neither a place in the text nor an identity. -/

/-- The query's operator is after `let x := flip; let y := flip; (x, y) `. -/
def swapOrigins : List Pos := [⟨0, 6⟩, ⟨1, 37⟩]
def swapSites : ID → Option Nat
  | .prog [0, 0] => some 1
  | .prog [0, 1] => some 1
  | .prog [2] => some 2
  | _ => none

#guard_msgs (drop info) in
#logic_written
@[logic] def flip : Bool := false <|> true
@[logic] def wSwap : Bool × Bool := let x := flip; let y := flip; (x, y) <|> (y, x)
#logic_written_end

example : wSwap.written.origins = swapOrigins := rfl
#guard_msgs (drop info) in
#logic_follows wSwap against wSwap.written.source as follows
example : agreesOn swapSites wSwap.written.source 3 = true := by decide

/-- The decisions of a run of the reference, oldest first, by identity. -/
def identities {a : Ty} (e : Tm [] a) (v : Val a) (ks : List Bool) : List ID :=
  ((derivationAt e 0 v ks).map.map Prod.fst).reverse

/-- The same invocations, and the identities of the two runs exchanged. -/
example :
    (invocations (events wSwap.written.source [false, false, true])).map Prod.fst = [⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩] ∧
    (invocations (events wSwap.written.source [true, false, true])).map Prod.fst = [⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩] ∧
    identities wSwap.written.source (false, true) [false, false, true] = [.prog [2], .prog [0, 0], .prog [0, 1]] ∧
    identities wSwap.written.source (false, true) [true, false, true] = [.prog [2], .prog [0, 1], .prog [0, 0]] := by
  decide

/-! ## The order of the text isn't the generator's -/

/-- `(false <|> true) ` has 17 bytes, and the third operator is after 27. -/
def nestOrigins : List Pos := [⟨0, 7⟩, ⟨0, 17⟩, ⟨0, 27⟩]
/-- The outer operator is the second one written, and gets the last number. -/
def nestSites : ID → Option Nat
  | .prog [0] => some 1
  | .prog [1] => some 3
  | .prog [2] => some 2
  | _ => none

#guard_msgs (drop info) in
#logic_written
@[logic] def wNest : Bool := (false <|> true) <|> (true <|> false)
#logic_written_end

example : wNest.written.origins = nestOrigins := rfl
#guard_msgs (drop info) in
#logic_follows wNest against wNest.written.source as follows
example : agreesOn nestSites wNest.written.source 2 = true := by decide
/-- The first demanded event is at the second operator. -/
example : events wNest.written.source [true, false] = [⟨2, true⟩, ⟨3, false⟩] := rfl
/-- The table that follows the generator's numbers is wrong, and seen at once. -/
example : agreesOn (fun | .prog [k] => some (k + 1) | _ => none) wNest.written.source 2 = false := by decide

/-! ## A choice that nothing demands -/

def unusedOrigins : List Pos := [⟨0, 15⟩]

set_option linter.unusedVariables false in
#guard_msgs (drop info) in
#logic_written
@[logic] def wUnused : Bool := let x := false <|> true; false
#logic_written_end

example : wUnused.written.source = p3 := rfl
example : wUnused.written.origins = unusedOrigins := rfl
#guard_msgs (drop info) in
#logic_follows wUnused against wUnused.written.source as follows
/-- There is no event, so any table agrees. -/
example : events wUnused.written.source [] = [] ∧ agreesOn (fun _ => none) wUnused.written.source 0 = true := by decide

/-- **So a wrong label here is beyond both comparisons**, and only the text refuses it. -/
def unusedM : Tm [] Bit := .letS (coin 7) (.lit false)
#guard_msgs (drop info) in
#logic_follows wUnused against unusedM as followsM
example : agreesOn (fun _ => none) unusedM 0 = true := by decide
example : ¬ wUnused.written.StandsFor unusedM := fun h =>
  nomatch ((wUnused.written.candidate_iff (by decide) unusedM).mpr h : Except.ok p3 = Except.ok unusedM)

/-! ## Binders: one that is shadowed, and other names -/

/-- The first `let` has 25 bytes with the space after it, and `let x := x ` has 11. -/
def shadowOrigins : List Pos := [⟨0, 15⟩, ⟨0, 36⟩]

#guard_msgs (drop info) in
#logic_written
@[logic] def wShadow : Bool × Bool := let x := false <|> true; let x := x <|> true; (x, x)
#logic_written_end
#guard_msgs (drop info) in
#logic_written
@[logic] def wAlpha : Bool × Bool := let x := false <|> true; let y := x <|> true; (y, y)
#logic_written_end

/-- The bound term sees the outer `x`, and the rest sees the inner one. -/
def shadowT : Tm [] Bits :=
  .letS (coin 1) (.letS (.choice 2 (.var .here) (.lit true)) (.pair (.var .here) (.var .here)))
example : wShadow.written.source = shadowT := rfl
example : wShadow.written.origins = shadowOrigins ∧ wAlpha.written.origins = shadowOrigins := ⟨rfl, rfl⟩
/-- **The names of binders don't matter**: other text, the same term and the same lift. -/
example : wShadow.written ≠ wAlpha.written ∧ wShadow.written.source = wAlpha.written.source := ⟨by decide, rfl⟩
example : wShadow.L = wAlpha.L := rfl
#guard_msgs (drop info) in
#logic_follows wShadow against wShadow.written.source as follows
#guard_msgs (drop info) in
#logic_follows wAlpha against wAlpha.written.source as follows
example : agreesOn twoSites wShadow.written.source 2 = true := by decide

/-- A reader that takes the outer binder. The lift refutes it. -/
def outerT : Tm [] Bits :=
  .letS (coin 1) (.letS (.choice 2 (.var .here) (.lit true)) (.pair (.var (.there .here)) (.var (.there .here))))
#guard_msgs (drop error) in
#logic_follows wShadow against outerT as wrong

/-- A `let` hides a definition of the same name, as in Lean: no call here. -/
def hiddenSites : ID → Option Nat
  | .prog [0] => some 2
  | _ => none
#guard_msgs (drop info) in
#logic_written
@[logic] def hid : Bool := false <|> true
@[logic] def wHidden : Bool × Bool := let hid := true <|> false; (hid, hid)
#logic_written_end
example : wHidden.written.origins = [⟨0, 6⟩, ⟨1, 16⟩] := rfl
#guard_msgs (drop info) in
#logic_follows wHidden against wHidden.written.source as follows
example : agreesOn hiddenSites wHidden.written.source 1 = true := by decide

/-! ## Layout: lines, comments and parentheses -/

/-- The first line has 24 bytes from `(` on, and its end is one more. The next has 4 spaces and `((false) `, which has
9. The operator in the comment isn't one. -/
def layoutOrigins : List Pos := [⟨0, 38⟩]
#guard_msgs (drop info) in
#logic_written
/-- A doc comment isn't part of the text. -/
@[logic] def wLayout : (Bool) × Bool :=
  (let x := -- <|> not one
    ((false) <|> true)
   (x, (x)))
#logic_written_end
example : wLayout.written.source = p4 := rfl
example : wLayout.written.origins = layoutOrigins := rfl
-- The text can also be run.
#guard wLayout.written.origins.length == 1

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP7Read.two_places' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms two_places
/-- info: 'Cleap.Tests.REP7Read.relabelled_not' depends on axioms: [propext] -/
#guard_msgs in #print axioms relabelled_not
/-- info: 'Cleap.Tests.REP7Read.wTwo.follows' does not depend on any axioms -/
#guard_msgs in #print axioms wTwo.follows

end Cleap.Tests.REP7Read
