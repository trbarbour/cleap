import Cleap.Bridge.V31Tests

/-!
# Cleap.Bridge.V33Tests: the repaired exception to refusal G3, by production's own path (step V33)

doc/REVIEW-LEAN-DURING-478.md section 1. Test module. `Cleap.Bridge.V31Tests` has the repairs apart and together, with
production beside them. Here every answer is production's: `PairGen.productionVerdict` for a unit that the lifter made,
and `PairGen.checkedUnit` for a hand-written one that is entered in the lifter's record. Both look the checker up in the
environment, dispatch on the unit, and go through `PairGen.g3Exception`.
-/

namespace Cleap.Bridge.V33Tests

open Lean Meta Elab
open Cleap.Bridge.V24Decide (Subject Found decideUnit)
open Cleap.Bridge.V26Tests (same bound0 sameUnit declare exceptionText proveUnit evidenceOf)
open Cleap.Bridge.V30Tests (Edit edited boxed inBox newer)
open Cleap.Bridge.V31Tests (admitted lifters sparing twice successor elsewhere newerNamed without)
open Cleap.Meta.PairGen (checkedUnit productionVerdict)

/-! ## The harness -/

/-- The first line of an answer. -/
def line (s : String) : String := V31Check.firstLine s

/-- Enters the hand-written unit `same` in the lifter's record, as a lift of `List.filter`'s source. -/
def record : MetaM Unit :=
  modifyEnv fun env =>
    match (Cleap.Meta.liftedFunExt.getState env).find? ``List.filter with
    | some f => Cleap.Meta.liftedFunExt.addEntry env (``List.filter, { f with lift := sameUnit.unit ++ `L })
    | none => env

/-- Production's answer about the unit `same`. -/
def asked : MetaM String := return line (exceptionText (← checkedUnit `same.G))

/-- Production's verdict on a level, and the reason when the exception is withheld. -/
def verdict (G : Name) : MetaM String := do
  match ← productionVerdict .withException G with
  | .accept => return "accepted"
  | .noRecord c => return c.text
  | .refuse why =>
    let some reason := (why.splitOn "is withheld: ")[1]? | return s!"refused: {line why}"
    return s!"withheld: {line reason}"

/-- A hand-written unit, declared by `cmds`, with the unchanged unit's evidence where the kernel takes it. -/
def hand (what : String) (cmds : List String) (evidence : Bool := true) : MetaM Unit := do
  let (_, ds) ← V28Tests.unchanged
  withoutModifyingEnv do
    declare cmds
    record
    let how ← if evidence then V26Tests.carry `same ds else pure "isn't given"
    logInfo m!"{what}; evidence: {how}\n  {← asked}"

/-! ## Nothing in the asking module changes the answer about a good unit -/

/-- An instance for every type whatever, which runs a choice's alternative twice. -/
def anywhere : String := "@[reducible, instance 100000] def anywhere {α : Type} [KicsLean.NonDet α] : KicsLean.NonDet α where
  choice i ars alts := KicsLean.NonDet.choice i ars fun j => let _r := alts j; alts j
  fail := KicsLean.NonDet.fail
  hole := KicsLean.NonDet.hole
  guard := KicsLean.NonDet.guard
  cut := KicsLean.NonDet.cut"

/-- `id` before every obligation. -/
def wrapped : String := V31Tests.meaning "wrapped" "Cleap.Bridge.V23Rec.Obl"
  "`(@id Prop (@Cleap.Bridge.V23Rec.Obl _ _ $(a[0]!) $(a[1]!) $(a[2]!) $(a[3]!) $(a[4]!)))"

/-- A coercion between two types of the class. -/
def coerced : String := "instance {α : Type} : Coe (_root_.List.L α) (Unit → _root_.List.L α) := ⟨fun x _ => x⟩"

/-- What a module could declare, each harmless or not, after a unit and its evidence. -/
def later : List (String × List String) := [
  ("nothing", []), ("an instance for lists", [newer]), ("an instance for every type", [anywhere]),
  ("a choice that means another", [twice]), ("a sum that means a successor", [successor]),
  ("an instance named for the level's arms", [sparing]), ("a coercion", [coerced]),
  ("`id` before an obligation", [wrapped]), ("an obligation about another unit", [elsewhere]),
  ("all but the last", [newer, anywhere, twice, successor, coerced, wrapped])]

-- The four units with their evidence, imported.
/--
info: nothing: [accepted]
---
info: an instance for lists: [accepted]
---
info: an instance for every type: [accepted]
---
info: a choice that means another: [accepted]
---
info: a sum that means a successor: [accepted]
---
info: an instance named for the level's arms: [accepted]
---
info: a coercion: [accepted]
---
info: `id` before an obligation: [accepted]
---
info: an obligation about another unit: [accepted]
---
info: all but the last: [accepted]
-/
#guard_msgs in
#eval show MetaM Unit from do
  for (what, cmds) in later do
    withoutModifyingEnv do
      declare cmds
      logInfo m!"{what}: {(← admitted.mapM fun u => verdict (u ++ `G)).eraseDups}"

-- And the evidence made after the declaration: `#logic_occurrences` proves the direct statement, or nothing.
/--
info: nothing: made; accepted
---
info: an instance for lists: made; accepted
---
info: an instance for every type: made; accepted
---
info: a choice that means another: made; accepted
---
info: a sum that means a successor: made; accepted
---
info: an instance named for the level's arms: made; accepted
---
info: a coercion: made; accepted
---
info: `id` before an obligation: made; accepted
---
info: an obligation about another unit: made; accepted
---
info: all but the last: made; accepted
-/
#guard_msgs in
#eval show MetaM Unit from do
  for (what, cmds) in later do
    withoutModifyingEnv do
      declare lifters
      declare cmds
      let some u ← V24Decide.subject? `same | throwError "not lifted"
      let made ← try proveUnit u; pure "made" catch e => pure s!"not made: {line (← e.toMessageData.toString)}"
      logInfo m!"{what}: {made}; {← verdict `same.G}"

/-! ## The three failures of step V31

The second is the table above. -/

-- The first: a matcher that runs a choice's alternative twice. The lifter's own unit; then hand-written units with the
-- other instance in the matcher's level alone and in its fuel function alone; then the unit as it is.
/--
info: the lifter's unit; evidence: takes
  withheld: outside the class: the occurrences of `same.G` cannot be read: its matcher `same.M1.L` may run a continuation otherwise than once: `same.M1.G
---
info: the matcher's level; evidence: takes
  withheld: outside the class: the occurrences of `same.G` cannot be read: its matcher `same.M1.L` may run a continuation otherwise than once: `same.M1.G
---
info: the matcher's fuel function; evidence: takes
  withheld: the arm written for `Nat.zero` is not the one in `same.M1.L`.
---
info: as it is; evidence: takes
  proved, sites 0 1r 2r
-/
#guard_msgs in
#eval show MetaM Unit from do
  let (_, ds) ← V28Tests.unchanged
  withoutModifyingEnv do
    declare (newer :: sparing :: lifters)
    logInfo m!"the lifter's unit; evidence: {← V26Tests.carry `same ds}\n  {← verdict `same.G}"
  let cmds := same bound0 1 2
  let around (i : Nat) : List String :=
    cmds.take i ++ [newerNamed] ++ (cmds.drop i).take 1 ++ [without] ++ cmds.drop (i + 1)
  hand "the matcher's level" (around 0)
  hand "the matcher's fuel function" (around 1)
  hand "as it is" cmds

/-- What `V21Read.checkMatcher` says of the matcher of `same`. -/
def matcherChecked : MetaM String := do
  withLocalDeclD `α (mkSort 1) fun α => do
    withLocalDecl `inst .instImplicit (mkApp (mkConst ``KicsLean.NonDet) α) fun i => do
      try V21Read.checkMatcher `same.G `same.M1.L α i; return "passes" catch _ => return "refused"

/-- The comparison of the matcher's fuel function, with the instance for lists given or found in scope, as
`V31Tests.matcherPasses` has it for the level. -/
def fuelPasses (inst : Option Expr) : MetaM Bool := do
  withLocalDeclD `α (mkSort 1) fun α => do
    withLocalDecl `inst .instImplicit (mkApp (mkConst ``KicsLean.NonDet) α) fun i => do
      let on (n : Name) := mkApp2 (mkConst n) α i
      let cls ← mkAppOptM ``V20Filter.IsCaseBoolL
        #[mkApp (mkConst ``_root_.List.L) α, inst.map (·.beta #[α]), on `same.M1.L, on `same.M1.G]
      return (← V21Exact.exactly cls #[`same.M1.L, `same.M1.G]).isNone

-- Each comparison with the instance found, then given; and the check itself. The instance given tells the levels apart.
-- For the fuel function it makes no difference: its class has the instance in the cut at fuel 0 alone, which runs
-- nothing and is compared by conversion. The written arm is compared as text, and refuses the last one (above).
/--
info: a good matcher: level true, true; fuel function true, true; passes
---
info: beside a later instance: level false, true; fuel function true, true; passes
---
info: a later instance in both: level true, false; fuel function true, true; refused
---
info: in the fuel function alone: level false, true; fuel function true, true; passes
-/
#guard_msgs in
#eval show MetaM Unit from do
  let given := some (mkConst ``_root_.List.L.instNonDet)
  let cmds := same bound0 1 2
  for (what, cmds) in [("a good matcher", cmds), ("beside a later instance", cmds ++ [newer]),
      ("a later instance in both", newer :: cmds),
      ("in the fuel function alone", cmds.take 1 ++ [newer] ++ cmds.drop 1)] do
    withoutModifyingEnv do
      declare cmds
      logInfo m!"{what}: level {← V31Tests.matcherPasses none}, {← V31Tests.matcherPasses given}; fuel function {
        ← fuelPasses none}, {← fuelPasses given}; {← matcherChecked}"

-- The third: a theorem about another unit, under the unit's name. The lifter's unit is good, and so is the theorem.
/-- info: withheld: `same.occObl` has another type than this unit's -/
#guard_msgs in
#eval show MetaM Unit from withoutModifyingEnv do
  declare (elsewhere :: lifters)
  let some u ← V24Decide.subject? `same | throwError "not lifted"
  let .ok f ← decideUnit u | throwError "outside the class"
  discard <| V31Tests.byTheorem ``List.filter.occObl u f []
  logInfo (← verdict `same.G)

/-! ## A statement that isn't direct

The dispatcher asks it of whatever a class states, so a slip in the class's own statement is found too. -/

/--
info: as it is: accepted
---
info: another unit: a recursion on a list with a predicate: its obligation is not directly about `List.filter`: its fuel function is `V23Lams.reject.L`
---
info: another unit's data: a recursion on a list with a predicate: its obligation is not directly about `List.filter`: `List.filter.occTerm` is not what was handed over
---
info: elaborated in scope: a recursion on a list with a predicate: its obligation is not directly about `List.filter`: its fuel function is `Function.const (Nat → KicsLean.Supply → (KicsLean.Supply → α✝ → Bool.L) → List.L α✝ → List.L α✝) List.filter.L
-/
#guard_msgs in
#eval show TermElabM Unit from do
  let some u ← V24Decide.subject? ``List.filter | throwError "not lifted"
  let some other ← V24Decide.subject? `Cleap.Bridge.V23Lams.reject | throwError "not lifted"
  let c := V24Checker.filterClass
  let ask (what : String) (stated : Subject → TermElabM Expr) : TermElabM Unit := do
    try discard <| { c with stated }.obligation u; logInfo m!"{what}: accepted"
    catch e => logInfo m!"{what}: {line (← e.toMessageData.toString)}"
  ask "as it is" c.stated
  ask "another unit" fun _ => c.stated other
  ask "another unit's data" fun u => do
    let .ok f ← decideUnit other | throwError "outside the class"
    V24Decide.stated f (← V24Decide.oblType u)
  withoutModifyingEnv do
    declare [elsewhere]
    ask "elaborated in scope" fun u => do
      let (f, _) ← V24Decide.reading u
      V24Decide.stated f (← V33Before.oblType u)

/-! ## Evidence with another type

Each theorem is `same.occObl`, and the kernel has taken it: its type unfolds to the obligation, or it is that of a unit
with the same values. -/

/--
info: as it is: proved, sites 0 1r 2r
---
info: other names: proved, sites 0 1r 2r
---
info: an alias: withheld: `same.occObl` has another type than this unit's
---
info: eta-expanded: withheld: `same.occObl` has another type than this unit's
---
info: another unit's functions: withheld: `same.occObl` has another type than this unit's
---
info: no theorem: withheld: there is no `same.occObl`
-/
#guard_msgs in
#eval show MetaM Unit from do
  let ds : List Declaration := (← V28Tests.unchanged).2
  let ask (what : String) (type : MetaM (Option Expr)) : MetaM Unit := withoutModifyingEnv do
    declare (same bound0 1 2 ++ [V30Tests.again, "abbrev alias {α : Type} [KicsLean.NonDet α] := @same.L α _"])
    record
    unless (← V26Tests.carry `same (ds.take 3)) == "takes" do throwError "no data"
    if let some type ← type then
      let some (.thmDecl v) := ds.getLast? | throwError "no obligation"
      check type
      addDecl (.thmDecl { v with type })
      Cleap.Meta.recordGeneratedProofs #[v.name]
    logInfo m!"{what}: {← asked}"
  ask "as it is" (some <$> V31Tests.about sameUnit fun α i l g m o e => return V31Tests.obl α i l g m o e)
  ask "other names" (some <$> V31Tests.about sameUnit (fun α i l g m o e => return V31Tests.obl α i l g m o e)
    (`β, .implicit) (`other, .instImplicit))
  ask "an alias" (some <$> V31Tests.about sameUnit fun α i _ g m o e =>
    return V31Tests.obl α i (mkApp2 (mkConst `alias) α i) g m o e)
  ask "eta-expanded" (some <$> V31Tests.about sameUnit fun α i l g m o e =>
    return V31Tests.obl α i (.lam `n (mkConst ``Nat) (.app l (.bvar 0)) .default) g m o e)
  ask "another unit's functions" (some <$> V31Tests.about sameUnit fun α i _ _ _ o e => do
    let on (n : Name) := mkApp2 (mkConst n) α i
    return V31Tests.obl α i (on ``List.filter.L) (on ``List.filter.G) (on ``List.filter.M1.L) o e)
  ask "no theorem" (return none)

/-! ## The other controls -/

-- `Nat.succ n` for `n + 1` is **a cost, and no bad run**: the kernel takes the unchanged unit's evidence, and both
-- run alike. The comparison is of texts, and refuses it. A macro that writes the unit so was accepted until step V33.
/--
info: a successor in place of a sum; evidence: takes
  withheld: the arm written for `Nat.succ` is not the one in `same.L`.
---
info: the same, by a macro; evidence: takes
  withheld: the arm written for `Nat.succ` is not the one in `same.M1.L`.
---
info: a fuel function with its result in a box; evidence: rejects
  withheld: outside the class: `same.L` doesn't take a supply, a predicate and a list, in this order
---
info: two calls at one site; evidence: rejects
  withheld: the two readings differ.
---
info: both recursive calls at one site; evidence: rejects
  withheld: the two readings differ.
---
info: the first arm run twice; evidence: takes
  withheld: outside the class: the occurrences of `same.G` cannot be read: its matcher `same.M1.L` may run a continuation otherwise than once: `same.M1.G
---
info: the level run twice; evidence: takes
  withheld: outside the class: its fuel level may make another call than its one: `same.L (n + 1) s p
---
info: no evidence; evidence: isn't given
  withheld: `same.occTerm` is not its term
-/
#guard_msgs in
#eval show MetaM Unit from do
  hand "a successor in place of a sum" (← edited [] [⟨3, "(n + 1) s", "(Nat.succ n) s"⟩])
  hand "the same, by a macro" (successor :: same bound0 1 2)
  hand "a fuel function with its result in a box" (← edited (boxed "b.list") inBox)
  hand "two calls at one site" (same "let d := p (Cleap.Supply.site 1 s) h" 1 2)
  hand "both recursive calls at one site" (same bound0 1 1)
  hand "the first arm run twice" (same bound0 1 2 "let _r := c (); c ()")
  hand "the level run twice" (← edited [] [⟨3, "| n + 1 => fun s p x => same.G",
    "| n + 1 => fun s p x =>
      let _r := same.G (fun s p t => same.L n s p t) (n + 1) s p x
      same.G"⟩])
  hand "no evidence" (same bound0 1 2) (evidence := false)

end Cleap.Bridge.V33Tests
