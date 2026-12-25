import Cleap.Tests.REP26Five
import Cleap.Tests.REP30Made

/-!
# Cleap.Tests.REP30Origin: which families and bundles have the origin that they claim (step REP30)

doc/TASK-LEAN-AFTER-588.md, REP30; `Cleap/Bridge/REP30Origin.lean`, `Cleap/Tests/REP30Tools.lean`. The queries are
imported from `Cleap/Tests/REP30Made.lean`.

* **Honest**: `outBundle`, `insBundle`.
* **Good evidence of behaviour, without the origin**: `borrowed`, `wild`, `twice`, `moved`, and `borrowedFive` and
  `wildFive` of step REP26. The kernel accepts each of them as a bundle.
* **Families**: another text, a stale body, a late record, a renamed query, a missing or doubled one, a wildcard.
* **Without a text**: what the five bodies alone tell apart (`pairOf`), and what they don't.
* **Where it ends**: `forged` and `byHand` are accepted.
-/

namespace Cleap.Tests.REP30Origin

open Lean Elab Command
open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.See Cleap.Trace.Five Cleap.Tests.TraceCount
open Cleap.Trace.Constructor (Covers Tests)
open Cleap.Tests.REP11Queries Cleap.Tests.REP20Mix Cleap.Tests.REP26Five
open Cleap.Tests.REP30Made Cleap.Tests.REP30Tools
open KicsLean (ID Supply)

/-! ## The honest bundles -/

#guard_msgs (drop info) in
#logic_follows_match out.whole against outside as follows
#guard_msgs (drop info) in
#logic_follows_match out.first against (.fst outside) as follows
#guard_msgs (drop info) in
#logic_follows_match out.second against (.snd outside) as follows
#guard_msgs (drop info) in
#logic_follows_match out.reverse against (.letS outside backward) as follows
#guard_msgs (drop info) in
#logic_follows_match ins.whole against inside as follows
#guard_msgs (drop info) in
#logic_follows_match ins.first against (.fst inside) as follows
#guard_msgs (drop info) in
#logic_follows_match ins.second against (.snd inside) as follows
#guard_msgs (drop info) in
#logic_follows_match ins.reverse against (.letS inside backward) as follows

theorem out_tests : ∀ n, Tests (out.seen.M1.L n fun _ => .false) :=
  reads_levels ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem ins_tests : ∀ n, Tests (ins.seen.M1.L n fun _ => .false) :=
  reads_levels ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

def outFour (n : Nat) : Queries outside n := ⟨out.whole.L, out.first.L, out.second.L, out.reverse.L,
  out.whole.follows n, out.first.follows n, out.second.follows n, out.reverse.follows n⟩
def insFour (n : Nat) : Queries inside n := ⟨ins.whole.L, ins.first.L, ins.second.L, ins.reverse.L,
  ins.whole.follows n, ins.first.follows n, ins.second.follows n, ins.reverse.follows n⟩

/-- **The five queries of one text, with the proofs of step REP26.** -/
def outBundle (n : Nat) : Five outside n :=
  ⟨outFour n, oneSite, outside_origins, .of_eq out.seen.L (out_tests n) rfl oneSite (out_covers n)⟩
def insBundle (n : Nat) : Five inside n :=
  ⟨insFour n, oneSite, inside_origins, .of_eq ins.seen.L (ins_tests n) rfl noTable (in_covers n)⟩

/-- Asserts an answer of the inspector. -/
def expect (root : Name) (text : String) (bundle : Option Name) (answer : Except REP30Tools.Refusal Unit) : CommandElabM Unit := do
  let found ← inspect (`Cleap.Tests.REP30Made ++ root) text bundle
  unless (repr found).pretty == (repr answer).pretty do
    throwError "{root}, {bundle}: expected {repr answer}, found {repr found}"

-- **Accepted**, for imported programs.
run_cmd expect `out outText ``outBundle (.ok ())
run_cmd expect `ins inText ``insBundle (.ok ())
run_cmd expect `far farText none (.ok ())

/-! ### From an identity to the written operator -/

/-- The text of `out`, as the reader gives it. -/
def outWritten : Text := .choice 15 (.pair (.lit false) (.lit false)) (.pair (.lit true) (.lit true))
run_cmd do
  let w ← ofExcept ((read (← getEnv) outText).mapError reprStr)
  unless w.block == pairBlock "pair" outWritten do throwError "another text: {repr w.block}"

/-- `outside` is the term of that text, and so the only one that stands for it (`Block.candidate_iff`). -/
theorem out_candidate : (pairBlock "pair" outWritten).candidate = .ok outside := rfl

/-- **The whole way**, with nothing left to look up by hand: the identity that `out.whole` asks for has the label 1 in
the bundle's table, and the label 1 is the operator at byte 15. -/
theorem out_place (n : Nat) : (outBundle n).places (.prog [0]) = some 1 ∧
    ∃ p, (pairBlock "pair" outWritten).originOf 1 = some p :=
  (outBundle n).place_written (by decide) out_candidate rfl
example : (pairBlock "pair" outWritten).originOf 1 = some ⟨0, 15⟩ := rfl
#guard operatorAt outText 15

/-! ## Bundles that the kernel accepts, without the origin -/

/-- `borrowedFive` of step REP26 with the queries of these families: the four of `ins`, and the test of `out`. -/
def borrowed (n : Nat) : Five outside n :=
  have ids {a : Ty} {e e' : Tm [] a} (h : Origins oneSite e) (h' : Origins oneSite e') (k : Agree e e') :
      SameIds e n e' n := (sameIds_iff_agree h h' oneSite_inj).mpr k
  { four := ⟨ins.whole.L, ins.first.L, ins.second.L, ins.reverse.L,
      (Follows.iff_ids (ins.whole.follows n)).mpr (ids inside_origins outside_origins (agree_of_bound 1 (by decide))),
      (Follows.iff_ids (ins.first.follows n)).mpr
        (ids inside_origins.fst outside_origins.fst (agree_of_bound 1 (by decide))),
      (Follows.iff_ids (ins.second.follows n)).mpr
        (ids inside_origins.snd outside_origins.snd (agree_of_bound 1 (by decide))),
      (Follows.iff_ids (ins.reverse.follows n)).mpr
        (ids inside_origins.reverse outside_origins.reverse (agree_of_bound 1 (by decide)))⟩
    places := oneSite
    origins := outside_origins
    fifth := (outBundle n).fifth }
/-- `wildFive` of step REP26: a constant in the place of the constructor test. -/
def wild (n : Nat) : Five inside n :=
  { insBundle n with fifth := .of_eq inWild.L (ins_tests n) (by cases n <;> rfl) noTable (in_covers n) }
/-- **No query for the second field**: the first projection stands there. `inside` has one bit in both fields, so all
that is claimed is true. -/
def twice (n : Nat) : Five inside n :=
  { insBundle n with four := { insFour n with
      second := ins.first.L
      second_follows := (Follows.iff_ids (ins.first.follows n)).mpr
        ((sameIds_iff_agree inside_origins.fst inside_origins.snd oneSite_inj).mpr (agree_of_bound 1 (by decide))) } }

theorem moved_origins : Origins badTable outside₂ :=
  origins_of fun
    | 0, [], _, _, h => h
    | 0, _ :: _, _, _, h => nomatch h
    | _ + 1, _, _, hk, _ => absurd (Nat.lt_of_succ_lt_succ hk) (Nat.not_lt_zero _)
/-- **A changed place**: the very programs of `out`, for the term with the label 2, and with the table that goes with it.
Table and term agree, so nothing in the bundle is wrong. The text has no second choice. -/
def moved (n : Nat) : Five outside₂ n where
  four := ⟨out.whole.L, out.first.L, out.second.L, out.reverse.L, out.whole.follows n, out.first.follows n,
    out.second.follows n, out.reverse.follows n⟩
  places := badTable
  origins := moved_origins
  fifth := .of_eq out.seen.L (out_tests n) rfl badTable (Constructor.covers_of_placed moved_origins)

/-- **All of them are harmless**: they show what the honest bundles show. So no theorem about what a client sees can
refuse them, `moved` apart, which speaks of another source. -/
theorem harmless (n n' : Nat) : (borrowed n).Same (outBundle n') ∧ (wild n).Same (insBundle n') ∧
    (twice n).Same (insBundle n') :=
  ⟨(five_iff_clients _ _).mpr (.refl _), (five_iff_clients _ _).mpr (.refl _), (five_iff_clients _ _).mpr (.refl _)⟩
theorem moved_programs (n : Nat) : (moved n).four.whole = (outBundle n).four.whole ∧
    (moved n).fifth.test = (outBundle n).fifth.test ∧
    (pairBlock "pair" outWritten).candidate ≠ .ok outside₂ ∧ (pairBlock "pair" outWritten).originOf 2 = none :=
  ⟨rfl, rfl, (nomatch ·), rfl⟩

/-- The lift with this name in the fixtures. -/
def lift (q : Name) : Option Name := some (`Cleap.Tests.REP30Made ++ q ++ `L)

-- **Refused**, whichever of the two texts is asked for.
run_cmd expect `out outText ``borrowed (.error (.otherProgram .whole (lift `ins.whole)))
run_cmd expect `ins inText ``borrowed (.error (.otherProgram .seen (lift `out.seen)))
run_cmd expect `ins inText ``wild (.error (.otherProgram .seen (some (`Cleap.Tests.REP26Five.inWild ++ `L))))
run_cmd expect `ins inText ``twice (.error (.otherProgram .second (lift `ins.first)))
run_cmd expect `out outText ``moved (.error .otherTerm)
-- The bundles of step REP26 have programs of other names.
run_cmd expect `out outText ``borrowedFive (.error (.otherProgram .whole (some (`Cleap.Tests.REP11Queries.inW ++ `L))))
run_cmd expect `ins inText ``wildFive (.error (.otherProgram .whole (some (`Cleap.Tests.REP11Queries.inW ++ `L))))

/-- A renamed program: another constant with the same value. -/
def renamed.L : KicsLean.Program Bool.L := out.first.L
def aliased (n : Nat) : Five outside n :=
  { outBundle n with four := { outFour n with first := renamed.L, first_follows := out.first.follows n } }
example : renamed.L = out.first.L := rfl
run_cmd expect `out outText ``aliased (.error (.otherProgram .first (some ``renamed.L)))

/-! ## Families -/

-- The client expects a text that isn't the one of the imported family, be it by one space.
run_cmd expect `out inText none (.error (.otherText outText))
run_cmd expect `out farText none (.error (.otherText outText))
-- A stale body: the record is new and the programs are old.
run_cmd expect `stale outText none (.error (.otherMeaning "the choice at byte 15"))
-- No record, and a record that is written later, in another module.
run_cmd expect `bare outText none (.error .noRecord)
def _root_.Cleap.Tests.REP30Made.bare.text : String := "(false, false) <|> (true, true)"
run_cmd expect `bare outText none (.error (.otherModule .whole))
-- A family under another name has no record.
run_cmd expect `other outText none (.error .noRecord)
-- A missing query, a doubled one, a wildcard, a query of the other pair.
run_cmd expect `lacking inText none (.error (.missing .second))
run_cmd expect `doubled inText none (.error (.otherBody .second (`Cleap.Tests.REP30Made ++ `doubled.second.M1.G._f)))
run_cmd expect `loose inText none (.error (.otherBody .seen (`Cleap.Tests.REP30Made ++ `loose.seen.L)))
run_cmd expect `mixed inText none (.error (.otherBody .seen (`Cleap.Tests.REP30Made ++ `mixed.seen.L)))
-- Another meaning of the notation, where the programs were declared.
run_cmd expect `turned "(false <|> true, false)" none (.error (.otherMeaning "the choice at byte 7"))

/-! ### Texts that aren't read -/

/-- Asserts that a text isn't read. -/
def refused (text why : String) : CommandElabM Unit := do
  match read (← getEnv) text with
  | .error (.notRead found) => unless found == why do throwError "{text}: {found}"
  | .error _ | .ok _ => throwError "{text}: read"

run_cmd refused "(true, true)" "it makes no choice, so its lift takes no supply"
run_cmd refused "false <|> true" "the body of `pair` isn't of the type that is written"
run_cmd refused "(x, false <|> true)" "no `let` and no earlier declaration of the block has the name `x`"
run_cmd refused "(false <|> true, true).1" "a term of the kind `Lean.Parser.Term.proj` isn't in the written language"
run_cmd refused "(false <|> true, true))" "<pair>:1:22: expected end of input"

/-! ## What the five bodies tell by themselves -/

/-- The pair that the bodies of a family observe, or why there isn't one. -/
def bodies (f : Family) : CommandElabM (Except REP30Tools.Refusal Expr) := return pairOf (← getEnv) f
def made (root : Name) : Family := .of (`Cleap.Tests.REP30Made ++ root)

/-- The queries of steps REP11 and REP26, which were written one by one. -/
def outHand : Family
  | .whole => `Cleap.Tests.REP11Queries.outW
  | .first => `Cleap.Tests.REP11Queries.outF
  | .second => `Cleap.Tests.REP11Queries.outS
  | .seen => `Cleap.Tests.REP11Queries.outC
  | .reverse => `Cleap.Tests.REP11Queries.outR
def inHand : Family
  | .whole => `Cleap.Tests.REP11Queries.inW
  | .first => `Cleap.Tests.REP11Queries.inF
  | .second => `Cleap.Tests.REP11Queries.inS
  | .seen => `Cleap.Tests.REP11Queries.inC
  | .reverse => `Cleap.Tests.REP11Queries.inR
/-- The programs of `borrowedFive` and `wildFive`. -/
def borrowedHand : Family := fun r => if r = .seen then outHand r else inHand r
def wildHand : Family := fun r => if r = .seen then `Cleap.Tests.REP26Five.inWild else inHand r

-- **Refused without any record**: the five don't observe one pair.
run_cmd do
  for f in [borrowedHand, wildHand, made `mixed, made `loose] do
    let .error (.otherPair .seen) ← bodies f | throwError "not refused: {f .whole}"

-- **One pair, and that is all.** Two texts have the same five bodies, and so do five separate writings.
run_cmd do
  let .ok e ← bodies (made `out) | throwError "no pair"
  for f in [made `far, made `forged, made `byHand, outHand] do
    let .ok e' ← bodies f | throwError "no pair: {f .whole}"
    unless e == e' do throwError "another pair: {f .whole}"
  let .ok e' ← bodies (made `ins) | throwError "no pair"
  if e == e' then throwError "the same pair"

-- `doubled` isn't refused by this: which field a function returns isn't in the five bodies.
run_cmd do
  let .ok _ ← bodies (made `doubled) | throwError "refused"

/-- **The smallest counterexample to finding the text again.** The bodies of `out` and `far` are equal, constant by
constant. Their texts aren't, and the operator has another place. So no program that reads only the bodies can say
where it was written. -/
def farWritten : Text := outWritten.moved (· + 1)
run_cmd do
  let env ← getEnv
  for r in Role.all do
    if let some c := differ env (made `out r) (made `far r) then throwError "{c} differs"
  let w ← ofExcept ((read env farText).mapError reprStr)
  unless w.block == pairBlock "pair" farWritten do throwError "another text: {repr w.block}"
/-- One term, two places. -/
theorem one_term : (pairBlock "pair" farWritten).candidate = .ok outside ∧
    (pairBlock "pair" outWritten).originOf 1 = some ⟨0, 15⟩ ∧ (pairBlock "pair" farWritten).originOf 1 = some ⟨0, 16⟩ :=
  ⟨candidate_moved _ _ _ out_candidate, rfl, rfl⟩

/-! ## Where it ends

The inspector finds out whether the programs are those of a text. It can't find out who wrote them, or the record. -/

-- Written by hand, five times, and accepted: the claim is true.
run_cmd expect `byHand outText none (.ok ())
-- **The first false claim that passes.** The programs of `forged` were made from `outText`. The record says `farText`.
run_cmd expect `forged farText none (.ok ())
run_cmd expect `forged outText none (.error (.otherText farText))

-- The inspector leaves nothing behind.
run_cmd do
  for ns in [`Cleap.Tests.REP30Origin, .anonymous] do
    for r in Role.all do
      if (← getEnv).contains (ns ++ Family.of `REP30Again r ++ `L) then throwError "left behind"

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP30Origin.out_place' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms out_place
/-- info: 'Cleap.Tests.REP30Origin.harmless' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms harmless
/-- info: 'Cleap.Tests.REP30Origin.moved_programs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms moved_programs
/-- info: 'Cleap.Tests.REP30Origin.one_term' depends on axioms: [propext] -/
#guard_msgs in #print axioms one_term

end Cleap.Tests.REP30Origin
