import Cleap.Bridge.V24Checker
import Cleap.Bridge.V23Tests
import Cleap.Bridge.V24Supply

/-!
# Cleap.Bridge.V24Exception: refusal G3 with its exception (steps V24.4 and V25)

doc/TASK-V24.md T5; doc/TASK-V25.md T3 to T6. Test module. `V24Checker` is imported here, so production's own
checks grant the exception. The checkers that must not lift the refusal are given as arguments
(`productionVerdictBy`): each is the real one with another proposal, since the proposal is what isn't trusted.
What depends on imports is in `Cleap.Bridge.V25Before`, `V25After` and `V25Without`.
-/

namespace Cleap.Bridge.V24Exception

open Lean Meta
open Cleap.Meta.PairGen (Verdict G3Checker G3Policy productionVerdict productionVerdictBy recToRefS sitesOf writtenArm
  functionArms fuelOf)

def verdictText : Verdict → String
  | .accept => "accepted"
  | .refuse why => s!"refused: {why}"
  | .noRecord c => c.text

/-- Production's verdicts on some levels, with the exception. -/
def verdicts (Gs : List Name) : MetaM Unit := do
  for G in Gs do logInfo m!"{G}: {verdictText (← productionVerdict .withException G)}"

/-- The same with a checker given. -/
def verdictsBy (c : MetaM (Option G3Checker)) (Gs : List Name) : MetaM Unit := do
  for G in Gs do logInfo m!"{G}: {verdictText (← productionVerdictBy c G)}"

/-- The real checker with another proposal. -/
def proposing (p : Name → MetaM Name) : MetaM (Option G3Checker) :=
  return (← G3Policy.checker .withException).map ({ · with propose := p })

/-! ## Granted -/

/--
info: List.filter.G: accepted
---
info: Cleap.Bridge.V23Lams.reject.G: accepted
---
info: Cleap.Bridge.V23Lams.inside.G: accepted
---
info: Cleap.Bridge.V23Lams.redex.G: accepted
-/
#guard_msgs in
#eval verdicts [``List.filter.G, ``V23Lams.reject.G, ``V23Lams.inside.G, ``V23Lams.redex.G]

-- V25, T6: no other level in scope whose verdict the policy changes
/--
info: #[`Cleap.Bridge.V23Lams.inside.G, `Cleap.Bridge.V23Lams.redex.G, `Cleap.Bridge.V23Lams.reject.G, `List.filter.G]
-/
#guard_msgs in
#eval show MetaM _ from do
  let Gs := (← Cleap.Meta.PairGen.recordOutcomes).map (·.2.1) |>.filter fun
    | .str _ "G" => true
    | _ => false
  let mut changed := #[]
  for G in Gs do
    if verdictText (← productionVerdict .ordinary G) != verdictText (← productionVerdict .withException G) then
      if (← productionVerdict .withException G) == .accept then changed := changed.push G
  return changed.qsort (·.toString < ·.toString)

/-! ## Withheld: the refusal stands, and says why -/

-- the ordinary policy
/--
info: refused: #logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3)
-/
#guard_msgs in
#eval show MetaM Unit from do logInfo m!"{verdictText (← productionVerdict .ordinary ``List.filter.G)}"

-- a unit with two readings; another table under the unit's name; not a lifted unit; its call run twice
/--
info: Cleap.Bridge.V23Lams.nested.G: refused: #logic_pairing: `Cleap.Bridge.V23Lams.nested.G` has a function containing a recursive call handed to `@Cleap.Bridge.V23Lams.nested.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V23Lams.nested.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: its arm can't be read: an operation in place of a Boolean: `Bool.L.true`.
From the source: bind (ask 0) (select (read 0) (call 1) (op1 0 (select (read 0) (op0 0) (call 2))))
---
info: Cleap.Bridge.V23Lams.takeOrStop.G: refused: #logic_pairing: `Cleap.Bridge.V23Lams.takeOrStop.G` has a function containing a recursive call handed to `@Cleap.Bridge.V23Lams.takeOrStop.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V23Lams.takeOrStop.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: `Cleap.Bridge.V23Lams.takeOrStop.occOps` is not its table of operations
---
info: Cleap.Bridge.V21Twin.twice.G: refused: #logic_pairing: `Cleap.Bridge.V21Twin.twice.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `Cleap.Bridge.V21Twin.twice.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: `Cleap.Bridge.V21Twin.twice` is not a lifted unit
---
info: Cleap.Bridge.V23Tests.sameSite.G: refused: two independent recursive calls at one supply `site 1 s`
The exception to this refusal is withheld: `Cleap.Bridge.V23Tests.sameSite` is not a lifted unit
-/
#guard_msgs in
#eval verdicts [``V23Lams.nested.G, ``V23Lams.takeOrStop.G, ``V21Twin.twice.G, ``V23Tests.sameSite.G]

/-! ## V25, T3: checkers that don't lift the refusal

`List.filter` has evidence. No proposal but that one lifts its refusal. -/

/-- Runs with one more theorem of `List.filter`'s obligation, by `val`. -/
def withTheorem (n : Name) (val : Expr) (registered : Bool) (x : MetaM Unit) : MetaM Unit :=
  withoutModifyingEnv do
    let ty := (← getConstInfo ``List.filter.occObl).type
    addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := val })
    if registered then Cleap.Meta.recordGeneratedProofs #[n]
    x

-- it throws; it runs out of heartbeats, and what follows it doesn't
/--
info: List.filter.G: refused: #logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: a limit of the analysis
-/
#guard_msgs in
#eval verdictsBy (proposing fun _ => throwError "a limit of the analysis") [``List.filter.G]

set_option maxHeartbeats 20000 in
/--
info: List.filter.G: refused: #logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: (deterministic) timeout at `«the proposal»`, maximum number of heartbeats (20000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
---
info: List.filter.G: accepted
-/
#guard_msgs in
#eval show MetaM Unit from do
  verdictsBy (proposing fun _ => do
    let mut e := mkNatLit 0
    for _ in [:1000000000] do
      e := mkApp (mkConst ``Nat.succ) e
      Core.checkSystem "the proposal"
    throwError "{e}") [``List.filter.G]
  verdicts [``List.filter.G]

-- another unit's theorem; none
/--
info: List.filter.G: refused: #logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: `Cleap.Bridge.V23Lams.reject.occObl` has another type than this unit's
-/
#guard_msgs in
#eval verdictsBy (proposing fun _ => return ``V23Lams.reject.occObl) [``List.filter.G]

/--
info: List.filter.G: refused: #logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: there is no `Cleap.Bridge.V24Exception.gone`
-/
#guard_msgs in
#eval verdictsBy (proposing fun _ => return `Cleap.Bridge.V24Exception.gone) [``List.filter.G]

-- the right type, and not registered; the same registered; one that the proposal itself adds
/--
info: List.filter.G: refused: #logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: `Cleap.Bridge.V24Exception.again` is not a registered generated proof
---
info: List.filter.G: accepted
---
info: List.filter.G: refused: #logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: there is no `Cleap.Bridge.V24Exception.again`
-/
#guard_msgs in
#eval show MetaM Unit from do
  let n := `Cleap.Bridge.V24Exception.again
  for registered in [false, true] do
    withTheorem n (mkConst ``List.filter.occObl) registered <|
      verdictsBy (proposing fun _ => return n) [``List.filter.G]
  verdictsBy (proposing fun _ => do
    let ty := (← getConstInfo ``List.filter.occObl).type
    addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := mkConst ``List.filter.occObl })
    Cleap.Meta.recordGeneratedProofs #[n]
    return n) [``List.filter.G]

-- the right type and registered, by an axiom more
/--
info: List.filter.G: refused: #logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: `Cleap.Bridge.V24Exception.again` rests on [Cleap.Bridge.V24Exception.assumed]
-/
#guard_msgs in
#eval show MetaM Unit from withoutModifyingEnv do
  let ty := (← getConstInfo ``List.filter.occObl).type
  let ax := `Cleap.Bridge.V24Exception.assumed
  addDecl (.axiomDecl { name := ax, levelParams := [], type := ty, isUnsafe := false })
  let n := `Cleap.Bridge.V24Exception.again
  withTheorem n (mkConst ax) true <| verdictsBy (proposing fun _ => return n) [``List.filter.G]

-- an obligation that isn't about the level: a slip of the trusted function that is caught
/--
info: List.filter.G: refused: #logic_pairing: `List.filter.G` has a function containing a recursive call handed to `@List.filter.M1.L`, whose calls of it are not modelled: inlining may copy it, so one occurrence in `List.filter.G.eq_def` would stand for several calls; refused (step V13 G3)
The exception to this refusal is withheld: its obligation says nothing about `List.filter.G`
-/
#guard_msgs in
#eval verdictsBy (return (← G3Policy.checker .withException).map fun c => { c with
    obligation := fun G => return { ← c.obligation G with statement := mkConst ``True } })
  [``List.filter.G]

/-! ## The exception answers G3, and nothing else -/

/-- Declares theorem `n`, that a level and its fuel function are what they are. -/
def about (G n : Name) : MetaM Unit := do
  let c ← mkAppM ``Prod.mk #[mkConst G, mkConst (← fuelOf G)]
  addDecl (.thmDecl { name := n, levelParams := [], type := ← mkEq c c, value := ← mkEqRefl c })
  Cleap.Meta.recordGeneratedProofs #[n]

/-- A checker for a level that isn't a lifted unit's: its obligation is any proposition about it, with the level
itself for data, and the proof is there. Only a trusted function can do this. -/
def lax (n : Name) : MetaM (Option G3Checker) :=
  return some {
    obligation := fun G => return {
      term := mkConst G, table := mkConst G, sites := ← sitesOf G, statement := (← getConstInfo n).type }
    -- the unit and the matcher as they are: whatever term is handed over, nothing is found
    write := fun G _ _ => return {
      arm := ← writtenArm G fun xs ys arm => mkLambdaFVars (xs ++ ys) arm
      functions := ← [``List.filter.M1.G, ``List.filter.M1.L, G, ← fuelOf G].mapM fun f => do
        let (on, arms) ← functionArms f fun xs c ys arm => return (c, ← mkLambdaFVars (xs ++ ys) arm)
        -- the arm with calls is given by itself
        return {
          name := f, on
          arms := arms.toList.filter fun (_, arm) => !arm.getUsedConstants.contains ``Cleap.Supply.site } }
    propose := fun _ => return n }

-- V25, T5. Another check of the same pass: a level that G3 refuses, and with a site that isn't literal. The
-- evidence is good, and the site is refused. With good evidence and literal sites, the level passes.
/--
info: Cleap.Bridge.V23Tests.both.G: refused: #logic_pairing: `Cleap.Bridge.V23Tests.both.G` makes a recursive call at a supply whose digit or base is not a literal site of the level's supply in `Cleap.Bridge.V23Tests.both.G.eq_def`: its identity cannot be determined before inlining, so the call is refused (step V13 G3)
---
info: Cleap.Bridge.V23Tests.sameSite.G: accepted
-/
#guard_msgs in
#eval show MetaM Unit from withoutModifyingEnv do
  for G in [``V23Tests.both.G, ``V23Tests.sameSite.G] do
    let n := G ++ `lax
    about G n
    verdictsBy (lax n) [G]

-- Another check of the rule: the evidence for `List.filter` is valid, and the rule for a recursion refuses
-- its shape.
/--
error: #logic_pairing: `List.filter.G` is not one level of a recursion with a supply and one fixed parameter (no fixed parameter, or two or more, are outside step V10.1)
-/
#guard_msgs in
#eval show MetaM Unit from do discard <| recToRefS ``List.filter.L

-- The comparison of step V20 asks what the checks say by themselves, here too.
/-- info: (some true, "accepted") -/
#guard_msgs in
#eval show MetaM _ from do
  return ((← V20G3Class.productionRefusal ``List.filter.G).map (·.isG3),
    verdictText (← productionVerdict .withException ``List.filter.G))

/-! ## V25, H7: the checker is looked up once for a refused level, and not at all for another -/

-- a level that no check refuses; one that is accepted by the exception; one that is refused; and one with
-- both of G3's faults, where the first answer serves for the second
/--
info: #[(`Cleap.Bridge.V24Supply.good.G, "accepted", 0), (`List.filter.G, "accepted", 1),
  (`Cleap.Bridge.V23Tests.sameSite.G, "refused:", 1), (`Cleap.Bridge.V21Twin.twice.G, "accepted", 1)]
-/
#guard_msgs in
#eval show MetaM _ from withoutModifyingEnv do
  let n := `Cleap.Bridge.V24Exception.again
  about ``V21Twin.twice.G n
  let mut counts := #[]
  for (G, c) in [(``V24Supply.good.G, G3Policy.checker .withException),
      (``List.filter.G, G3Policy.checker .withException), (``V23Tests.sameSite.G, G3Policy.checker .withException),
      (``V21Twin.twice.G, lax n)] do
    let asked ← IO.mkRef 0
    let v ← productionVerdictBy (do asked.modify (· + 1); c) G
    counts := counts.push (G, ((verdictText v).take 8).toString, ← asked.get)
  return counts

/-! ## V25, T4: two policies at once -/

/-- Runs `x` as a task of its own. -/
def spawn (x : MetaM String) : MetaM (Task (Except Exception String)) := do
  let run ← Core.wrapAsync (fun () => x.run') none
  BaseIO.asTask (prio := .dedicated) (run ()).toBaseIO

/-- Two validations of one level, one with the exception and one without. Each stops where it asks for its
checker, and the steps are those that broke the mutable cell of step V24: the first asks; the second asks; the
first ends; the second goes on and ends. Then the other order. -/
def interleaved (first second : G3Policy) (G : Name) : MetaM (List String) := do
  let firstAsked ← IO.Promise.new
  let secondAsked ← IO.Promise.new
  let firstEnded ← IO.Promise.new
  let a ← spawn do
    let r ← productionVerdictBy (do
      firstAsked.resolve ()
      discard <| IO.wait secondAsked.result?
      first.checker) G
    firstEnded.resolve ()
    return verdictText r
  let b ← spawn do
    return verdictText (← productionVerdictBy (do
      discard <| IO.wait firstAsked.result?
      secondAsked.resolve ()
      discard <| IO.wait firstEnded.result?
      second.checker) G)
  return [← ofExcept (← IO.wait a), ← ofExcept (← IO.wait b)].map fun s => (s.take 8).toString

/-- info: [["accepted", "refused:"], ["refused:", "accepted"]] -/
#guard_msgs in
#eval show MetaM _ from
  return [← interleaved .withException .ordinary ``List.filter.G,
    ← interleaved .ordinary .withException ``List.filter.G]

end Cleap.Bridge.V24Exception
