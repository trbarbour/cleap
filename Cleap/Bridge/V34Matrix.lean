import Cleap.Bridge.V34Unit

/-!
# Cleap.Bridge.V34Matrix: what each decision about a unit comes to in the scope of the caller (step V34)

doc/TASK-LEAN-PARALLEL-501.md, V34. Test-only. Nothing here decides anything new: `row` asks the functions of the
baseline, and step V31's experimental controls, one after another. It is called by `#eval` in modules that import the
units of `Cleap.Bridge.V34Unit` and change one setting each, so the setting is the caller's.

**What is expected is fixed here** (`expected`, `types`): it is written from names, in this module, and the modules
with the settings have no say in it.
-/

namespace Cleap.Bridge.V34Matrix

open Lean Meta Elab
open Cleap.Bridge.V24Decide (Subject Found decideUnit oblType stated)
open Cleap.Bridge.V31Check (Answer Repairs validate current firstLine)
open Cleap.Bridge.V34Unit (subject Named)
open Cleap.Meta.PairGen (G3Reading runApart writtenFault?)

/-! ## What is expected -/

/-- **The obligation of a unit, by hand**, from its five names at the statement's own type and instance. -/
def expected (u : Subject) : Expr :=
  let own (n : Name) : Expr := mkApp2 (.const n []) (.bvar 1) (.bvar 0)
  .forallE `α (.sort (.succ .zero)) (.forallE `inst (.app (.const ``KicsLean.NonDet []) (.bvar 0))
    (mkAppN (.const ``V23Rec.Obl []) #[.bvar 1, .bvar 0, own (u.unit ++ `L), own (u.unit ++ `G), own u.matcher,
      own (u.unit ++ `occOps), .const (u.unit ++ `occTerm) []]) .instImplicit) .implicit

/-- The types of `honest`'s functions, elaborated here. -/
def FuelType : Type 1 := ∀ {α : Type} [KicsLean.NonDet α],
  Nat → KicsLean.Supply → Named α → _root_.List.L α → _root_.List.L α
def LevelType : Type 1 := ∀ {α : Type} [KicsLean.NonDet α],
  (KicsLean.Supply → Named α → _root_.List.L α → _root_.List.L α) → Nat → KicsLean.Supply → Named α →
    _root_.List.L α → _root_.List.L α
def MatcherType : Type 1 := ∀ {γ : Type} [KicsLean.NonDet γ],
  Nat → (Unit → _root_.List.L γ) → (Unit → _root_.List.L γ) → _root_.Bool.L → _root_.List.L γ

/-- Each function, the definition above that is its type, and the constants for instances in its text. -/
def types : List (Name × Name × List Name) := [
  (`L, ``FuelType, [``_root_.List.L.instNonDet]),
  (`G, ``LevelType, [``_root_.List.L.instNonDet]),
  (`M1.L, ``MatcherType, [``_root_.List.L.instNonDet])]

/-! ## The columns -/

def yes (b : Bool) : String := if b then "yes" else "no"

/-- An answer, or the first line of why there is none. It is asked apart, as production asks its checker. -/
def cell (x : MetaM String) : MetaM String := do
  match ← runApart x with
  | .ok s => return s
  | .error why => return s!"fails: {firstLine why}"

/-- The unit's data, as the constants under its name hold it. Nothing is elaborated or converted for it. -/
def data (u : Subject) : MetaM Found := do
  let value (n : Name) : MetaM Expr := do
    let some (.defnInfo ci) := (← getEnv).find? (u.unit ++ n) | throwError "there is no `{u.unit ++ n}`"
    return ci.value
  let some term := V27Write.unquoteTm (← value `occTerm) | throwError "`{u.unit}` has no term"
  return { term, ops := ← value `occOps }

/-- A unit with a name for it, and the theorem that is to be its evidence. -/
structure Trial where
  name : String
  unit : Subject
  thm : Name := unit.unit ++ `occObl

/-- The validator with both of step V31's repairs, on the statement that is fixed above. -/
def onFixed (t : Trial) : MetaM Answer := do
  let f ← data t.unit
  validate ⟨true, true⟩ t.unit (do G3Reading.ofStated (← stated f (expected t.unit))) t.thm

/-- **One row.** The statement as the baseline elaborates it where this is called: whether it is the expected one
letter for letter, by Lean's conversion, and by the kernel's. Then whether the class reads the body, whether the unit
is the text that is written for it, elaborated here or from step V31's templates, and at which stage each validator
stops. `current` is production's checker. -/
def row (t : Trial) : MetaM (List (String × String)) := do
  let u := t.unit
  let f ← data u
  let statement := (oblType u).run'
  let handed : MetaM G3Reading := do G3Reading.ofStated (← stated f (← statement))
  let written (r : Repairs) : MetaM String := cell do
    match ← writtenFault? u.G (← r.write u (V23Arm.quoteTm f.term) f.ops) with
    | none => return "same"
    | some why => return s!"differs: {firstLine why}"
  let ask (r : Repairs) : MetaM String := cell do return (← validate r u handed t.thm).text
  return [
    ("literal", ← cell do return yes ((← statement) == expected u)),
    ("converts", ← cell do return yes (← isDefEq (← statement) (expected u))),
    ("kernel", ← cell do
      return yes (← ofExceptKernelException (Kernel.isDefEq (← getEnv) {} (← statement) (expected u)))),
    ("body", ← cell do
      match ← decideUnit u with
      | .ok _ => return "read"
      | .error w => return s!"withheld, {firstLine (← w.message.toString)}"),
    ("elaborated text", ← written ⟨false, false⟩),
    ("template text", ← written ⟨false, true⟩),
    ("current", ← cell do return (← current u t.thm).text),
    ("neither", ← ask ⟨false, false⟩),
    ("direct", ← ask ⟨true, false⟩),
    ("templates", ← ask ⟨false, true⟩),
    ("both", ← ask ⟨true, true⟩),
    ("both, fixed statement", ← cell do return (← onFixed t).text)]

/-! ## The trials -/

/-- The units that are right. The last is refused for its spelling. -/
def right : List Trial := [`honest, `renamed, `succ].map fun n => { name := n.toString, unit := subject n }

/-- The negative controls: the three units, and `honest` with the theorem of `renamed`. -/
def wrong : List Trial := ([`twice, `shared, `box].map fun n => { name := n.toString, unit := subject n }) ++
  [{ name := "another's theorem", unit := subject `honest, thm := (subject `renamed).unit ++ `occObl }]

/-- What a caller may do to a computation. -/
abbrev Ambient := ∀ {β : Type}, MetaM β → MetaM β

/-- What production's checker, and step V31's validator with both repairs, may never accept. -/
def guarded : List String := ["current", "both", "both, fixed statement"]

/-- An answer without its reason. -/
def stageOf (answer : String) : String := ((answer.splitOn ": ").headD answer)

/-- **A setting, tried on every unit.** `what` names it. The whole matrix is appended to the file that the environment
variable `V34_OUT` names, and printed is only what rests on the fixed statement, since the rest is a record of the
baseline (`scripts/v34/matrix.sh`). It is an error if a guarded validator accepts a control. -/
def trySetting (what : String) (ambient : Ambient := id) : MetaM Unit := do
  let home ← getMainModule
  let mut lines := #[]
  for (t, isRight) in right.map (·, true) ++ wrong.map (·, false) do
    let r ← ambient (row t)
    unless isRight do
      for (column, answer) in r do
        if guarded.contains column && answer.startsWith "accepted" then
          throwError "`{column}` accepts `{t.name}`"
    lines := lines ++ r.toArray.map fun (column, answer) => s!"{home}\t{what}\t{t.name}\t{column}\t{answer}\n"
    if isRight then
      for (column, answer) in r do
        if column == "both, fixed statement" then logInfo m!"{what}, {t.name}: {stageOf answer}"
  if let some file ← IO.getEnv "V34_OUT" then
    IO.FS.withFile file .append fun h => h.putStr (String.join lines.toList)

/-! ## The record

The types and the instances of `honest`, against what is written above. -/

/--
info: L: [List.L.instNonDet]
---
info: G: [List.L.instNonDet]
---
info: M1.L: [List.L.instNonDet]
-/
#guard_msgs in
#eval show MetaM Unit from do
  let env ← getEnv
  for (n, ty, instances) in types do
    let some (.defnInfo f) := env.find? ((subject `honest).unit ++ n) | throwError "no `{n}`"
    let some (.defnInfo t) := env.find? ty | throwError "no `{ty}`"
    unless f.type == t.value do throwError "`{n}` has another type"
    let mut found := []
    let some eqDef ← getUnfoldEqnFor? f.name (nonRec := true) | throwError "`{n}` has no equation"
    for c in (← getConstInfo eqDef).type.getUsedConstants do
      if let some ci := env.find? c then
        if ci.type.getForallBody.getAppFn.isConstOf ``KicsLean.NonDet then found := found ++ [c]
    logInfo m!"{n}: {found}"
    unless found == instances do throwError "`{n}` has other instances: {found}"

end Cleap.Bridge.V34Matrix
