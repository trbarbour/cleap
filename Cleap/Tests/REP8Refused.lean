import Cleap.Bridge.REP8Read
import Cleap.Tests.REP8Read

/-!
# Cleap.Tests.REP8Refused: how a request about a written `match` fails (step REP8)

doc/TASK-LEAN-AFTER-476.md, REP8, items 1 and 3; `Cleap/Bridge/REP8Read.lean`. Four kinds of failure, each with its own
words: *not read* (the reader refuses the text), *no correspondence* (Lean's body, Lean's matcher or the generated
function isn't what the text says), *refuted* (a computed difference) and *no proof found*. None leaves anything behind.
-/

set_option linter.unusedVariables false

namespace Cleap.Tests.REP8Refused

open Cleap.Trace Cleap.Tests.TraceCount

/-! ## Not read: the shape of the `match` -/

/-- error: #logic_written_match: not read: an arm that computes: only an arm that returns a name of its pattern is read -/
#guard_msgs in
#logic_written_match as follows
@[logic] def n1 : Bool := match (match (false <|> true, true) with | (a, b) => (b, a)) with | (a, _) => a
#logic_written_match_end

/-- error: #logic_written_match: not read: a nested `match`, in the value that another takes apart -/
#guard_msgs in
#logic_written_match as follows
@[logic] def n2 : Bool := match (match (false <|> true, true) with | (a, _) => a, true) with | (a, _) => a
#logic_written_match_end

/-- error: #logic_written_match: not read: a nested `match`, in the arm of another -/
#guard_msgs in
#logic_written_match as follows
@[logic] def n3 : Bool := match (false <|> true, true) with | (a, b) => match (b, a) with | (c, _) => c
#logic_written_match_end

/-- error: #logic_written_match: not read: the arm at byte 62 of its body captures `c` from outside the `match`: only an arm that returns a name of its pattern is read -/
#guard_msgs in
#logic_written_match as follows
@[logic] def n4 : Bool := let c := false <|> true; match (true, false) with | (_, _) => c
#logic_written_match_end

/-- error: #logic_written_match: not read: the arm at byte 37 of its body captures `pick` from outside the `match`: only an arm that returns a name of its pattern is read -/
#guard_msgs in
#logic_written_match as follows
@[logic] def pick : Bool := false <|> true
@[logic] def n5 : Bool := match (true, false) with | (a, _) => pick
#logic_written_match_end

/-- error: #logic_written_match: not read: a constant arm: only an arm that returns a name of its pattern is read -/
#guard_msgs in
#logic_written_match as follows
@[logic] def n6 : Bool := match (false <|> true, true) with | (_, _) => false
#logic_written_match_end

/-- error: #logic_written_match: not read: an arm that computes: only an arm that returns a name of its pattern is read -/
#guard_msgs in
#logic_written_match as follows
@[logic] def n7 : Bool := match (false <|> true, true) with | (a, b) => a <|> b
#logic_written_match_end

/-- error: #logic_written_match: not read: no binder and no earlier declaration of the block has the name `c` -/
#guard_msgs in
#logic_written_match as follows
@[logic] def n8 : Bool := match (false <|> true, true) with | (a, b) => c
#logic_written_match_end

/-- error: #logic_written_match: not read: the block has no `match`; `#logic_written` reads it -/
#guard_msgs in
#logic_written_match as follows
@[logic] def n9 : Bool := false <|> true
#logic_written_match_end

/-- error: #logic_written_match: not read: the block has 2 `match`es: exactly one is read -/
#guard_msgs in
#logic_written_match as follows
@[logic] def n10 : Bool × Bool :=
  (match (false <|> true, true) with | (a, _) => a, match (true, true) with | (_, b) => b)
#logic_written_match_end

/-! ## Not read: patterns, options and types -/

/-- error: #logic_written_match: not read: a `match` with 2 arms: only one arm is read -/
#guard_msgs in
#logic_written_match as follows
@[logic] def p1 : Bool := match (false <|> true, true) with | (true, _) => true | (false, b) => b
#logic_written_match_end

/-- error: #logic_written_match: not read: a value in a pattern: the `match` would have more than one arm. Only names and `_` are read -/
#guard_msgs in
#logic_written_match as follows
@[logic] def p2 : Bool := match (false <|> true, true) with | (true, b) => b
#logic_written_match_end

/-- error: #logic_written_match: not read: the pattern binds `a` twice -/
#guard_msgs in
#logic_written_match as follows
@[logic] def p3 : Bool := match (false <|> true, true) with | (a, a) => a
#logic_written_match_end

/-- error: #logic_written_match: not read: a pattern inside a pattern -/
#guard_msgs in
#logic_written_match as follows
@[logic] def p4 : Bool := match ((false <|> true, true), true) with | ((a, _), _) => a
#logic_written_match_end

/-- error: #logic_written_match: not read: only the pattern `(l, r)` of a pair is read -/
#guard_msgs in
#logic_written_match as follows
@[logic] def p5 : Bool × Bool := match (false <|> true, true) with | p => p
#logic_written_match_end

/-- error: #logic_written_match: not read: only the pattern `(l, r)` of a pair is read -/
#guard_msgs in
#logic_written_match as follows
@[logic] def p6 : Bool := match (false <|> true, true) with | ⟨a, _⟩ => a
#logic_written_match_end

/-- error: #logic_written_match: not read: a `match` on several values: only one is read -/
#guard_msgs in
#logic_written_match as follows
@[logic] def p7 : Bool := match false <|> true, true with | a, _ => a
#logic_written_match_end

/-- error: #logic_written_match: not read: a proof bound by `match` isn't in the written language -/
#guard_msgs in
#logic_written_match as follows
@[logic] def p8 : Bool := match h : (false <|> true, true) with | (a, _) => a
#logic_written_match_end

/-- error: #logic_written_match: not read: a motive of a `match` isn't in the written language -/
#guard_msgs in
#logic_written_match as follows
@[logic] def p9 : Bool := match (motive := Bool × Bool → Bool) (false <|> true, true) with | (a, _) => a
#logic_written_match_end

/-- error: #logic_written_match: not read: an option of `match` isn't in the written language -/
#guard_msgs in
#logic_written_match as follows
@[logic] def p10 : Bool := match (generalizing := false) (false <|> true, true) with | (a, _) => a
#logic_written_match_end

/-- error: #logic_written_match: not read: an arm with several patterns: only one is read -/
#guard_msgs in
#logic_written_match as follows
@[logic] def p11 : Bool := match (false <|> true, true) with | (a, _) | (_, a) => a
#logic_written_match_end

/-- error: #logic_written_match: not read: only a name of one part is read -/
#guard_msgs in
#logic_written_match as follows
@[logic] def p12 : Bool := match (false <|> true, true) with | (x.y, _) => true
#logic_written_match_end

/-- error: #logic_written_match: not read: the `match` at byte 0 of its body doesn't take a pair of two `Bool`s apart -/
#guard_msgs in
#logic_written_match as follows
@[logic] def t1 : Bool × Bool := match ((false <|> true, true), true) with | (a, _) => a
#logic_written_match_end

/-- error: #logic_written_match: not read: the `match` at byte 0 of its body doesn't take a pair of two `Bool`s apart -/
#guard_msgs in
#logic_written_match as follows
@[logic] def t2 : Bool := match (false <|> true) with | (a, _) => a
#logic_written_match_end

/-- error: #logic_written_match: not read: the body of `t3` isn't of the type that is written -/
#guard_msgs in
#logic_written_match as follows
@[logic] def t3 : Bool × Bool := match (false <|> true, true) with | (a, _) => a
#logic_written_match_end

/-- error: #logic_written_match: not read: no binder and no earlier declaration of the block has the name `c` -/
#guard_msgs in
#logic_written_match as follows
@[logic] def t4 : Bool := match (c, true) with | (a, _) => a
#logic_written_match_end

/-! ## No correspondence: a macro gives the text another meaning

The reader knows the syntax alone, so it reads these texts as they stand. The declared body shows the change. -/

section Pattern
/-- The names of the pattern are bound the other way round. -/
local macro_rules
  | `(match $e:term with | ($a:ident, $b:ident) => $c:ident) => `(match $e:term with | Prod.mk $b $a => $c)

/--
error: #logic_written_match: no correspondence: Lean gave the text of `m1` another meaning. The text has the binder `a` of the pattern at byte 37, and the declared body is
  match (Logic.choice 14 false fun x => true, true) with
  | (b, a) => a
A macro or another declaration of the same name can do that
-/
#guard_msgs in
#logic_written_match as follows
@[logic] def m1 : Bool := match (false <|> true, true) with | (a, b) => a
#logic_written_match_end
end Pattern

section Arm
/-- The arm returns the other field, under the same names. -/
local macro_rules
  | `(match $e:term with | ($a:ident, $b:ident) => $_:ident) => `(match $e:term with | Prod.mk $a $b => $b)

/--
error: #logic_written_match: no correspondence: Lean gave the text of `m2` another meaning. The text has the name `a` in the arm of the `match` at byte 0, and the declared body is
  match (Logic.choice 14 false fun x => true, true) with
  | (a, b) => b
A macro or another declaration of the same name can do that
-/
#guard_msgs in
#logic_written_match as follows
@[logic] def m2 : Bool := match (false <|> true, true) with | (a, b) => a
#logic_written_match_end
end Arm

section Value
/-- The parts of a pair are exchanged, in the value. -/
local macro_rules
  | `(match ($x:term, $y:term) with | ($a:ident, $b:ident) => $c:ident) =>
    `(match Prod.mk $y $x with | Prod.mk $a $b => $c)

/--
error: #logic_written_match: no correspondence: Lean gave the text of `m3` another meaning. The text has the choice at byte 13, and the declared body is
  match (true, Logic.choice 13 false fun x => true) with
  | (a, b) => a
A macro or another declaration of the same name can do that
-/
#guard_msgs in
#logic_written_match as follows
@[logic] def m3 : Bool := match (false <|> true, true) with | (a, b) => a
#logic_written_match_end
end Value

section Macro
/-- A block that a macro writes. -/
local macro "written_by_macro" : command => `(command|
  #logic_written_match as follows
  @[logic] def m4 : Bool := match (false <|> true, true) with | (a, _) => a
  #logic_written_match_end)

/-- error: #logic_written_match: not read: some of this isn't written in the file: a macro made it -/
#guard_msgs in
written_by_macro
end Macro

/-! ## No correspondence: another matcher in Lean's body

`declaredAsM` is given the body of `wFstIn` with one part exchanged. A function of the matcher's type that hands the
fields over the other way round isn't accepted. -/

/-- As `match`, and the fields exchanged. -/
def swapMatch.{u} (motive : Bool × Bool → Sort u) (p : Bool × Bool) (f : (a b : Bool) → motive (b, a)) : motive p :=
  match p with | (a, b) => f b a
/-- As `match`. -/
def sameMatch.{u} (motive : Bool × Bool → Sort u) (p : Bool × Bool) (f : (a b : Bool) → motive (a, b)) : motive p :=
  match p with | (a, b) => f a b

open Lean Meta Cleap.Bridge.REP8Read in
/-- What the comparison says of the body of `wFstIn` when `m` stands for its matcher, or without a change. -/
def withMatcher (m : Option Name) : MetaM String := do
  let some e := ((← getEnv).find? `LogicSkel.Cleap.Tests.REP8Read.wFstIn).bind Cleap.Meta.valueOrProof?
    | throwError "no body"
  let e ← Cleap.Meta.withoutMarks e
  let e := match m with
    | some m => mkAppN (mkConst m [1]) e.getAppArgs
    | none => e
  let openers ← pairOpeners e
  match declaredAsM openers.contains (Name.mkSimple ·) [] REP8Read.wFstIn.written.query.body e with
  | .ok () => return "the same"
  | .error what => return s!"the text has {what}"

/-- info: "the same" -/
#guard_msgs in #eval withMatcher none
/-- info: "the same" -/
#guard_msgs in #eval withMatcher ``sameMatch
/-- info: "the text has the `match` at byte 0, and the function there doesn't take a pair apart" -/
#guard_msgs in
#eval withMatcher ``swapMatch

/-! ## The proof with one part exchanged

`Cleap.Bridge.REP8Read.prove` takes the query, the text and the definition whose function belongs to the `match`. A test
gives it a part from another program. What it adds is dropped. -/

/-- The texts that the tests below use, by the names of their queries. -/
def texts : List (Lean.Name × MBlock) := [(`wFstIn, REP8Read.wFstIn.written), (`wSndOut, REP8Read.wSndOut.written),
  (`wFstOut, REP8Read.wFstOut.written), (`wOther, REP8Read.wOther.written), (`wCalls, REP8Read.wCalls.written)]

open Lean Cleap.Bridge.REP8Read in
/-- The proof that `q` follows the term of the text `w`, with the function of `owner`. -/
elab "#prove_exchanged " q:ident " with " w:ident " by " owner:ident : command => do
  let ns := `Cleap.Tests.REP8Read
  let f ← Cleap.Meta.Atomic.dryRun <| Elab.Command.liftTermElabM do
    let written := ns ++ w.getId ++ `written
    let some block := texts.lookup w.getId | throwError "no text"
    prove { q := ns ++ q.getId, block, written, owner := ns ++ owner.getId, name := ns ++ q.getId ++ `exchanged }
  logInfo m!"proved, with `{f.fn}`"

-- Nothing exchanged.
/-- info: proved, with `Cleap.Tests.REP8Read.wFstIn.M1.L` -/
#guard_msgs in
#prove_exchanged wFstIn with wFstIn by wFstIn

-- **The function reads the other field.**
/-- error: #logic_written_match: no correspondence: the text names the first field, and `Cleap.Tests.REP8Read.wSndIn.M1.L` returns the second -/
#guard_msgs in
#prove_exchanged wFstIn with wFstIn by wSndIn

-- **The text names the other field.**
/-- error: #logic_written_match: no correspondence: the text names the first field, and `Cleap.Tests.REP8Read.wSndIn.M1.L` returns the second -/
#guard_msgs in
#prove_exchanged wSndIn with wFstIn by wSndIn

-- A definition without a `match`.
/-- error: #logic_written_match: no correspondence: the generator wrote no `Cleap.Tests.REP8Read.wCalls.M1.L` for the `match` of `Cleap.Tests.REP8Read.wCalls` -/
#guard_msgs in
#prove_exchanged wCalls with wCalls by wCalls

-- **A computed difference**: the text has the choice outside, and the query asks for nothing.
/--
error: #logic_written_match: refuted: `Cleap.Tests.REP8Read.wSndIn` doesn't follow the term of `Cleap.Tests.REP8Read.wSndOut.written`. The kernel computes, at level 2, that after 0 decision(s) the two ask for different things or end with different values (`Cleap.Trace.not_follows`).
At level 2 the generated program begins with `Bool.L.false`, and the term of the text with the choice KicsLean.ID.prog [0] with arities [0, 0].
-/
#guard_msgs in
#prove_exchanged wSndIn with wSndOut by wSndIn

-- Two different values after the same decision.
/--
error: #logic_written_match: refuted: `Cleap.Tests.REP8Read.wFstOut` doesn't follow the term of `Cleap.Tests.REP8Read.wOther.written`. The kernel computes, at level 2, that after 1 decision(s) the two ask for different things or end with different values (`Cleap.Trace.not_follows`).
At level 2 the generated program begins with the choice KicsLean.ID.prog [0] with arities [0, 0], and the term of the text with the choice KicsLean.ID.prog [0] with arities [0, 0].
-/
#guard_msgs in
#prove_exchanged wFstOut with wOther by wFstOut

/-! **No proof found**: the pairs have different shapes. The two do ask the same, so the claim is true. -/

/--
error: #logic_written_match: no proof found: `Cleap.Tests.REP8Read.wFstOut` and the term of `Cleap.Tests.REP8Read.wFstIn.written` aren't equal by computation. At level 2 the generated program begins with the choice KicsLean.ID.prog [0] with arities [0, 0], and the term of the text with the choice KicsLean.ID.prog [0] with arities [0, 0].
This refutes nothing: at level 2 no difference was found within 6 decisions
-/
#guard_msgs in
#prove_exchanged wFstOut with wFstIn by wFstOut

/-- As `REP6Match.fstOut_in`, for the term of the text. -/
theorem fstOut_in (n : Nat) : Follows (Own.outputs Bit) (REP8Read.wFstOut.L n KicsLean.Supply.root)
    (.fst (REP6Match.inT false true false)) n :=
  fun d D hD => by
    have e : KicsLean.Normalize.probe D (target (.fst (REP6Match.inT false true false)) n) =
        KicsLean.Normalize.probe D (target (.fst (REP6Match.outT false true false)) n) := by
      cases n <;>
      · refine (Demand.follow_refBit.choice D (.prog [0]) [0, 0] _).trans
          (Eq.trans ?_ (Demand.follow_refBit.choice D (.prog [0]) [0, 0] _).symm)
        exact Demand.askChoice_congr fun
          | 0 | 1 | _ + 2 => rfl
    rw [e]
    exact REP8Read.wFstOut.follows n d D hD
example : REP8Read.wFstIn.written.source = .fst (REP6Match.inT false true false) := rfl

/-! **The function of another definition**, with the same equations for the same field. Nothing about its values tells it
apart; the record of the occurrence does. -/

/-- error: #logic_written_match: no correspondence: the `match` is written in `Cleap.Tests.REP8Read.wFstOut`, and `Cleap.Tests.REP8Read.wFstIn.M1.L` belongs to `Cleap.Tests.REP8Read.wFstIn` -/
#guard_msgs in
#prove_exchanged wFstOut with wFstOut by wFstIn

/-! ## Two limits of the languages -/

/-- error: #logic_written_match: not supported: `Cleap.Tests.REP8Refused.c1` makes no choice, so its lift takes no supply -/
#guard_msgs in
#logic_written_match as follows
@[logic] def c1 : Bool := match (true, false) with | (a, _) => a
#logic_written_match_end

/-! **A definition without a choice.** C6 numbers each call, and the generator gives no number to a call whose code takes
no supply. So the later choice is number 1 there and 0 here, and the claim is false as stated. -/

/--
error: #logic_written_match: refuted: `Cleap.Tests.REP8Refused.c2` doesn't follow the term of `Cleap.Tests.REP8Refused.c2.written`. The kernel computes, at level 2, that after 0 decision(s) the two ask for different things or end with different values (`Cleap.Trace.not_follows`).
At level 2 the generated program begins with a pair, and the term of the text with a pair.
Without a choice: `fixed`. A call of such a definition takes a number in C6's language and none in the generated program, so later choices may have other numbers
-/
#guard_msgs in
#logic_written_match as follows
@[logic] def fixed : Bool := match (true, false) with | (a, _) => a
@[logic] def c2 : Bool × Bool := (fixed, false <|> true)
#logic_written_match_end

/-! ## What is taken, and what a failure leaves -/

/-- error: #logic_written_match: `Cleap.Tests.REP8Refused.c3.written` already exists; the generator does not overwrite or reuse it -/
#guard_msgs in
#logic_written_match as written
@[logic] def c3 : Bool := match (false <|> true, true) with | (a, _) => a
#logic_written_match_end

namespace Taken
def c4.follows.reads : Nat := 0
/-- error: #logic_written_match: `Cleap.Tests.REP8Refused.Taken.c4.follows.reads` already exists; the generator does not overwrite or reuse it -/
#guard_msgs in
#logic_written_match as follows
@[logic] def c4 : Bool := match (false <|> true, true) with | (a, _) => a
#logic_written_match_end
end Taken

run_cmd do
  for x in [`n1, `n4, `pick, `n5, `p2, `t1, `m1, `m2, `m3, `m4, `c1, `fixed, `c2, `c3, `Taken.c4] do
    let n := `Cleap.Tests.REP8Refused ++ x
    for m in [n ++ `L, n ++ `written, n ++ `follows, `LogicSkel ++ n] do
      if (← Lean.getEnv).contains m then throwError "{m} was left behind"

end Cleap.Tests.REP8Refused
