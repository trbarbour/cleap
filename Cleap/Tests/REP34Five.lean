import Cleap.Tests.REP26Five
import Cleap.Tests.REP34Made

/-!
# Cleap.Tests.REP34Five: what the producer's bundles say, and what stops queries of another text (step REP34)

doc/TASK-LEAN-AFTER-625.md, REP34; `Cleap/Bridge/REP34Assemble.lean`, `Cleap/Tests/REP34Producer.lean`. The families are
imported from `Cleap/Tests/REP34Made.lean`.

* **Against the bundles written by hand** (step REP26): the same terms, the same entries, the same answers.
* **Three levels**: `levels` asks of each family what the kernel, the five bodies alone (`pairOf`), and the inspector
  say.
* **Whitespace and characters of several bytes**: the same term and the same programs, and other places.
* **Queries that aren't those of the text**: each is stopped, and by whom.
* **A record attached afterwards**: accepted in the same module, wrong text included.
* **More texts**, each produced and undone.
-/

namespace Cleap.Tests.REP34Five

open Lean Elab Command
open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.See Cleap.Trace.Five Cleap.Tests.REP30Tools Cleap.Tests.REP34Producer Cleap.Tests.REP34Made
open Cleap.Tests.TraceCount Cleap.Tests.REP11Queries Cleap.Tests.REP20Mix Cleap.Tests.REP26Five

/-! ## Against the evidence written by hand -/

/-- The producer finds the two terms that were written by hand. -/
theorem same_terms : out.term = outside ∧ ins.term = inside := ⟨rfl, rfl⟩

/-- **The producer's bundles show what the handwritten ones show**, and they tell the two pairs apart as those do. -/
theorem same_answers (n n' : Nat) : (out.five n).Same (outFive n') ∧ (ins.five n).Same (inFive n') ∧
    ¬ (ins.five n).Same (out.five n') :=
  ⟨(five_iff_clients _ _).mpr (.refl _), (five_iff_clients _ _).mpr (.refl _),
    fun h => (diagonal 0 0).2.2.2 ((five_iff_clients (ins.five n) (out.five n')).mp h)⟩

/-- **The table that nobody wrote** has the handwritten entry, and none at the identities around it. -/
theorem same_table (n : Nat) : (out.five n).places (.prog [0]) = oneSite (.prog [0]) ∧
    (ins.five n).places (.prog [0]) = oneSite (.prog [0]) ∧ (out.five n).places (.prog []) = none ∧
    (out.five n).places (.prog [1]) = none ∧ (out.five n).places (.prog [0, 0]) = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

-- They have code like any other definition.
#guard out.text == outText && placeOf out.term (.prog [0]) == some 1 && (out.five 3).places (.prog [0]) == some 1

/-- Two choices of one text, each with its own operator: from the identity by the bundle's table to the label, and from
there to the byte. -/
theorem nest_places (n : Nat) : (nest.five n).places (.prog [1]) = some 1 ∧ nest.written.originOf 1 = some ⟨0, 14⟩ ∧
    (nest.five n).places (.prog [0]) = some 2 ∧ nest.written.originOf 2 = some ⟨0, 41⟩ := ⟨rfl, rfl, rfl, rfl⟩
#guard operatorAt nestText 14 && operatorAt nestText 41

/-! ## Whitespace, and characters of several bytes -/

/-- **One term for two texts**, so nothing that is stated about the term and the programs can tell the texts apart. The
places are 15 and 33 in the one pair, and 15 and 16 in the other. -/
theorem one_term_two_places : far.term = out.term ∧ wide.term = ins.term ∧
    out.written.originOf 1 = some ⟨0, 15⟩ ∧ far.written.originOf 1 = some ⟨0, 33⟩ ∧
    ins.written.originOf 1 = some ⟨0, 15⟩ ∧ wide.written.originOf 1 = some ⟨0, 16⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem far_same (n n' : Nat) : (far.five n).Same (out.five n') ∧ (wide.five n).Same (ins.five n') :=
  ⟨(five_iff_clients _ _).mpr (.refl _), (five_iff_clients _ _).mpr (.refl _)⟩

/-- How many characters of a text stand before this byte. -/
def charactersBefore (text : String) (byte : Nat) : Nat := ((String.fromUTF8! (text.toUTF8.extract 0 byte))).length

-- **Places are counted in bytes.** Counted in characters, both would point beside the operator.
#guard operatorAt farText 33 && charactersBefore farText 33 == 30 && !operatorAt farText 30
#guard operatorAt wideText 16 && charactersBefore wideText 16 == 15 && !operatorAt wideText 15

/-- A family of the fixtures. -/
def made (root : Name) : Family := .of (`Cleap.Tests.REP34Made ++ root)

-- The programs are equal, constant by constant.
run_cmd do
  for (a, b) in [(`out, `far), (`ins, `wide)] do
    for r in Role.all do
      if let some c := differ (← getEnv) (made a r) (made b r) then throwError "{c} differs"

/-! ## Bundles from hand and from elsewhere -/

/-- The four queries of `ins` with the constructor test of `out`, as in step REP26. The producer's own facts are used,
and the kernel accepts it. -/
def borrowed (n : Nat) : Five out.term n :=
  { out.five n with four := ⟨ins.whole.L, ins.first.L, ins.second.L, ins.reverse.L,
      (Follows.iff_ids (ins.whole.follows n)).mpr
        ((sameIds_iff_agree inside_origins outside_origins oneSite_inj).mpr (agree_of_bound 1 (by decide))),
      (Follows.iff_ids (ins.first.follows n)).mpr
        ((sameIds_iff_agree inside_origins.fst outside_origins.fst oneSite_inj).mpr (agree_of_bound 1 (by decide))),
      (Follows.iff_ids (ins.second.follows n)).mpr
        ((sameIds_iff_agree inside_origins.snd outside_origins.snd oneSite_inj).mpr (agree_of_bound 1 (by decide))),
      (Follows.iff_ids (ins.reverse.follows n)).mpr
        ((sameIds_iff_agree inside_origins.reverse outside_origins.reverse oneSite_inj).mpr
          (agree_of_bound 1 (by decide)))⟩ }
/-- A constant in the place of the constructor test. -/
def wild (n : Nat) : Five ins.term n :=
  { ins.five n with fifth := .of_eq inWild.L (ins.seen.tests n) (by cases n <;> rfl) noTable (in_covers n) }
theorem harmless (n n' : Nat) : (borrowed n).Same (out.five n') ∧ (wild n).Same (ins.five n') :=
  ⟨(five_iff_clients _ _).mpr (.refl _), (five_iff_clients _ _).mpr (.refl _)⟩

/-! ## Three levels

Every bundle below is accepted by the kernel, or this module wouldn't compile. `pairOf` looks at the five bodies alone.
The inspector looks at the text as well. -/

def borrowedPrograms : Family := fun r => if r = .seen then made `out r else made `ins r
def wildPrograms : Family := fun r => if r = .seen then `Cleap.Tests.REP26Five.inWild else made `ins r
def lift (q : Name) : Option Name := some (`Cleap.Tests.REP34Made ++ q ++ `L)

/-- The family, its programs, the text that is asked for, the bundle, whether the bodies observe one pair, and the
inspector's answer. -/
def levels : List (Name × Family × String × Option Name × Bool × Except REP30Tools.Refusal Unit) := [
  -- Made by the producer.
  (`out, made `out, outText, ``out.five, true, .ok ()),
  (`ins, made `ins, inText, ``ins.five, true, .ok ()),
  (`far, made `far, farText, ``far.five, true, .ok ()),
  (`wide, made `wide, wideText, ``wide.five, true, .ok ()),
  (`both, made `both, bothText, ``both.five, true, .ok ()),
  (`nest, made `nest, nestText, ``nest.five, true, .ok ()),
  -- Another spacing, or another name: only the text differs.
  (`out, made `out, farText, ``out.five, true, .error (.otherText outText)),
  (`ins, made `ins, wideText, ``ins.five, true, .error (.otherText inText)),
  -- A true bundle with programs of another family, and with a wildcard.
  (`out, borrowedPrograms, outText, ``borrowed, false, .error (.otherProgram .whole (lift `ins.whole))),
  (`ins, wildPrograms, inText, ``wild, false,
    .error (.otherProgram .seen (some (`Cleap.Tests.REP26Five.inWild ++ `L)))),
  -- The bundle of one family for the other: the programs are equal, and have another name.
  (`out, made `far, outText, ``far.five, true, .error (.otherProgram .whole (lift `far.whole))),
  -- **A matching record attached afterwards, in the same module: accepted.**
  (`late, made `late, outText, none, true, .ok ()),
  -- **So is a record that is wrong**, with a bundle and with theorems about its places.
  (`forged, made `forged, farText, ``forged.five, true, .ok ()),
  (`bare, made `bare, outText, none, true, .error .noRecord)]

/-- Checks one line of the table. -/
def checkLevel : Name × Family × String × Option Name × Bool × Except REP30Tools.Refusal Unit → CommandElabM Unit
  | (root, programs, text, bundle, onePair, answer) => do
    let bodies := match pairOf (← getEnv) programs with | .ok _ => true | .error _ => false
    unless bodies == onePair do throwError "{root}: one pair: {bodies}"
    let found ← inspect (`Cleap.Tests.REP34Made ++ root) text bundle
    unless (repr found).pretty == (repr answer).pretty do
      throwError "{root}, {bundle}: expected {repr answer}, found {repr found}"
run_cmd levels.forM checkLevel

-- The producer's own last step looks at the bundle too, and not only at the queries.
run_cmd do
  let .error (.otherProgram .whole _) ← inspectFive (`Cleap.Tests.REP34Made.out) outText ``far.five
    | throwError "not refused"

-- A record that is attached in another module is refused, though it is the right one.
def _root_.Cleap.Tests.REP34Made.bare.text : String := "(false, false) <|> (true, true)"
run_cmd checkLevel (`bare, made `bare, outText, none, true, .error (.otherModule .whole))

/-- **What a wrong record does to the evidence.** The kernel has accepted every theorem of `forged`, and each is true.
`forged.place` leads to byte 33 of a text that these queries weren't made from. That text has an operator there; the one
that was written has its operator at byte 15. -/
theorem forged_place : forged.written = far.written ∧ forged.written ≠ out.written ∧ forged.term = out.term ∧
    placeOf forged.term (.prog [0]) = some 1 ∧ forged.written.originOf 1 = some ⟨0, 33⟩ :=
  ⟨rfl, by decide, rfl, rfl, rfl⟩

/-! ## Queries that aren't those of the text -/

/-- Runs the producer and undoes it; the first error, or nothing. -/
def failure (text : String) (declare : Declare := declareFive) : CommandElabM (Option String) := Cleap.Meta.Atomic.dryRun do
  let before := (← get).messages
  try
    produceFive `trial text declare
    match Cleap.Meta.Atomic.newErrors before (← get).messages with
    | [] => return none
    | e :: _ => return some (← e.data.toString)
  catch e => return some (← e.toMessageData.toString)

/-- Declares each query from a text of its own. -/
def declareFrom (texts : Role → String) : Declare := fun _ root => do
  for r in Role.all do
    let w ← ofExcept ((read (← getEnv) (texts r)).mapError reprStr)
    elabCommand (← definition w.stx (Family.of root r) r)
/-- Declares the five, with a wildcard in `seen`. -/
def declareWild : Declare := fun w root => do
  for r in Role.all do
    if r = .seen then
      let name := mkIdent (Family.of root r)
      elabCommand (← `(set_option linter.unusedVariables false in
        @[logic] def $name : Bool := match $(w.stx):term with | _ => false))
    else elabCommand (← definition w.stx (Family.of root r) r)
/-- Declares the five, with the first projection in the place of the second. -/
def declareTwice : Declare := fun w root => do
  for r in Role.all do
    elabCommand (← definition w.stx (Family.of root r) (if r = .second then .first else r))

/-- Asserts that the producer stops with a message that starts so. -/
def stops (text start : String) (declare : Declare := declareFive) : CommandElabM Unit := do
  match ← failure text declare with
  | none => throwError "{repr text}: produced"
  | some found => unless found.startsWith start do throwError "{repr text}: {found}"

/-- `inText` with one more name. It has the same behaviour and another term. -/
def aliasText : String := "let x := false <|> true; let y := x; (y, y)"

-- `whole` is compared with the text before anything is proved.
run_cmd stops outText "meaning: " (declareFrom fun _ => inText)
run_cmd stops inText "meaning: " (declareFrom fun _ => aliasText)
-- A projection of the other pair, and the wrong projection: step REP6 finds no proof.
run_cmd stops inText "#logic_follows_match: no proof found" (
  declareFrom fun r => if r = .first then outText else inText)
run_cmd stops inText "#logic_follows_match: no proof found" declareTwice
-- The constructor test of the other pair: its equation fails, both ways.
run_cmd stops inText "Type mismatch" (declareFrom fun r => if r = .seen then outText else inText)
run_cmd stops outText "Type mismatch" (declareFrom fun r => if r = .seen then inText else outText)
-- A wildcard, also for `inText`, where a true bundle could be made with it (`wild`).
run_cmd stops inText "evidence: `Cleap.Tests.REP34Five.trial.seen` tests no constructor" declareWild
run_cmd stops outText "evidence: `Cleap.Tests.REP34Five.trial.seen` tests no constructor" declareWild

/-- **Only the inspector stops these.** One query was written from `aliasText`. The evidence is found and the kernel has
accepted the bundle for `inText` when the inspector is asked, since a name for a name changes no behaviour. -/
def onlyInspector : List Role := [.first, .second, .seen, .reverse]
run_cmd
  for r in onlyInspector do
    stops inText "inspector: Cleap.Tests.REP30Tools.Refusal.otherBody"
      (declareFrom fun r' => if r' = r then aliasText else inText)

/-! ## More texts -/

-- **Produced**, each with all its evidence, and undone.
run_cmd
  for text in [
      "((((false <|> true) <|> true) <|> false) <|> true, (true <|> (false <|> true)))",
      "let x := false <|> true; let x := x <|> x; (x, x)",
      "let unused := false <|> true; (true, false)",
      "let «a b» := false <|> true; («a b», «a b»)"] do
    if let some why ← failure text then throwError "{repr text}: {why}"
-- **Refused by the reader.** Lean's parser turns `\r\n` into `\n` before it counts, so the places would be wrong by one;
-- the reader looks at the bytes of the string and says so.
run_cmd stops "(false,\r\n false) <|> (true, true)" "reader: Cleap.Tests.REP30Tools.Refusal.notRead \"internal: a place"
run_cmd stops "(false, true)" "reader: Cleap.Tests.REP30Tools.Refusal.notRead \"it makes no choice"
run_cmd stops "(x, false <|> true)" "reader: Cleap.Tests.REP30Tools.Refusal.notRead \"no `let`"

-- Nothing of a trial stays.
run_cmd do
  let left := (← getEnv).constants.foldStage2 (s := []) fun s n _ =>
    if (`Cleap.Tests.REP34Five.trial).isPrefixOf (privateToUserName n) then n :: s else s
  unless left.isEmpty do throwError "left behind: {left}"

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP34Made.out.five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms out.five
/-- info: 'Cleap.Tests.REP34Made.nest.five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms nest.five
/-- info: 'Cleap.Tests.REP34Made.nest.place' depends on axioms: [propext] -/
#guard_msgs in #print axioms nest.place
/-- info: 'Cleap.Tests.REP34Five.same_answers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms same_answers
/-- info: 'Cleap.Tests.REP34Five.harmless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms harmless

end Cleap.Tests.REP34Five
