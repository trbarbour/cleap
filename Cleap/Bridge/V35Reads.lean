import Cleap.Bridge.V35Unit

/-!
# Cleap.Bridge.V35Reads: what each read of production's checker comes to in the caller's setting (step V35)

doc/TASK-LEAN-AFTER-526.md, V35. Test-only: production's own functions, asked one after another, with nothing decided
anew. The parts are asked apart, each as production runs it (`PairGen.runApart`), so a part is asked too where an
earlier one refuses. `ask` holds the whole answer besides, by production's path: the unit is entered in the lifter's
record, and `PairGen.checkedUnit` looks the checker up in the environment.
-/

namespace Cleap.Bridge.V35Reads

open Lean Meta Elab
open Cleap.Bridge.V24Decide (Subject)
open Cleap.Bridge.V35Unit (subject)
open Cleap.Bridge.V31Check (firstLine)
open Cleap.Meta.PairGen (G3Exception G3Site runApart sitesOf writtenFault? evidenceFault? checkedUnit g3Exception)

/-! ## What is expected, written from names -/

/-- The obligation of a unit at its five names. -/
def expected (u : Subject) : Expr :=
  let own (n : Name) : Expr := mkApp2 (.const n []) (.bvar 1) (.bvar 0)
  .forallE `α (.sort (.succ .zero)) (.forallE `inst (.app (.const ``KicsLean.NonDet []) (.bvar 0))
    (mkAppN (.const ``V23Rec.Obl []) #[.bvar 1, .bvar 0, own (u.unit ++ `L), own (u.unit ++ `G), own u.matcher,
      own (u.unit ++ `occOps), .const (u.unit ++ `occTerm) []]) .instImplicit) .implicit

/-- The sites of `List.filter`'s step. -/
def expectedSites : String := "0 1r 2r"

/-! ## The reads -/

/-- A unit, and the theorem offered as its evidence. -/
structure Case where
  name : String
  unit : Subject
  thm : Name := unit.unit ++ `occObl
  /-- Whether it may be accepted. -/
  right : Bool := false

/-- The unit that production lifts, and the units of `V35Unit`. -/
def cases : List Case := [
  { name := "List.filter", unit := ⟨``List.filter, ``List.filter, `List.filter.M1.L⟩, right := true },
  { name := "honest", unit := subject `honest, right := true },
  { name := "named", unit := subject `named, right := true },
  { name := "wrong theorem", unit := subject `honest, thm := (subject `renamed).unit ++ `occObl },
  { name := "duplicated arm", unit := subject `twice },
  { name := "quiet call", unit := subject `quiet },
  { name := "choice run twice", unit := subject `choosing }]

/-- What the parts say, each by itself. -/
structure Reads where
  /-- The statement as production makes it: the expected one, or why there is none. -/
  statement : String
  /-- The sites read from the level. -/
  sites : String
  /-- The class's own decision on the unit. -/
  own : String
  /-- The unit's text against the one written for its term. -/
  body : String
  deriving BEq

def orWhy (x : MetaM String) : MetaM String := do
  match ← runApart x with
  | .ok s => return s
  | .error why => return s!"fails: {firstLine why}"

/-- The data under a unit's name. -/
def data (u : Subject) : MetaM (Expr × Expr) := do
  let value (n : Name) : MetaM Expr := do
    let some (.defnInfo ci) := (← getEnv).find? (u.unit ++ n) | throwError "there is no `{u.unit ++ n}`"
    return ci.value
  return (← value `occTerm, ← value `occOps)

def reads (u : Subject) : MetaM Reads := do
  return {
    statement := ← orWhy do
      return if (← (V24Decide.oblType u).run') == expected u then "expected" else "ANOTHER"
    sites := ← orWhy do return G3Site.line (← sitesOf u.G)
    own := ← orWhy do
      match ← V24Decide.decideUnit u with
      | .ok _ => return "fits"
      | .error w => return s!"withheld: {firstLine (← w.message.toString)}"
    body := ← orWhy do
      let (term, table) ← data u
      match ← writtenFault? u.G (← V31Write.write u term table) with
      | none => return "same"
      | some why => return s!"differs: {firstLine why}" }

/-- Enters a unit in the lifter's record, in the place of `List.filter`'s. -/
def record (u : Subject) : MetaM Unit :=
  modifyEnv fun env =>
    match (Cleap.Meta.liftedFunExt.getState env).find? u.source with
    | some f => Cleap.Meta.liftedFunExt.addEntry env (u.source, { f with lift := u.unit ++ `L })
    | none => env

/-- **Production's answer.** Where another theorem is offered, the checker that production looks up is asked with this
theorem for its own proposal, which isn't trusted. -/
def ask (c : Case) : MetaM G3Exception := withoutModifyingEnv do
  record c.unit
  if c.thm == c.unit.unit ++ `occObl then checkedUnit c.unit.G
  else
    let checker? := Cleap.Meta.PairGen.G3Policy.withException.checker
    g3Exception (return (← checker?).map fun k => { k with propose := fun _ => return c.thm }) c.unit.G

def answer (c : Case) : MetaM String := do
  match ← ask c with
  | .none => return "no checker"
  | .withheld why => return s!"withheld: {firstLine why}"
  | .proved r => return s!"proved, sites {G3Site.line r.sites}"

/-! ## What a question could leave behind -/

/-- What a caller could see of a question: declarations, registered proofs, lifted functions, messages, and whether
the level's unfolding equation is there. -/
def traces : MetaM (List Nat × List Bool) := do
  let env ← getEnv
  return ([env.constants.map₂.toList.length, (Cleap.Meta.generatedProofExt.getState env).size,
      (Cleap.Meta.liftedFunExt.getState env).toList.length, (← getThe Core.State).messages.toList.length],
    cases.map fun c => env.contains (c.unit.G ++ `eq_def))

/-! ## The matrix -/

/-- What a caller does to a question. -/
abbrev Caller := ∀ {β : Type}, MetaM β → MetaM β

/-- Every transparency that a caller can set. -/
def transparencies : List (String × TransparencyMode) := [("default", .default), ("all", .all), ("implicit", .implicit),
  ("instances", .instances), ("reducible", .reducible), ("none", .none)]

/-- Production's answer by the read that stops it, or the whole answer where that isn't known here. -/
def stage (answer : String) : String :=
  let known : List (String × String) := [("proved, sites", "accepted"), ("is in no supported class", "types"),
    ("what it states is not the obligation", "lemma"), ("cannot be read", "reading"), ("is about the sites", "sites"),
    ("the arm written for", "text"), ("doesn't have one arm", "text"), ("has another type than", "theorem")]
  ((known.find? fun (what, _) => (answer.splitOn what).length > 1).map (·.2)).getD answer

/-- The class's decision by the check that stops it. -/
def ownStage (own : String) : String :=
  if own == "fits" then own else if (own.splitOn "doesn't take a supply").length > 1 then "types" else stage own

/-- **One case under a caller's setting**: its name; the statement, the sites, the class's decision and the text, each
by itself; and what production says. An error if a wrong case is accepted, or if a statement is made that isn't the
expected one. -/
def row (caller : Caller) (c : Case) : MetaM (List String) := do
  let r ← caller (reads c.unit)
  let a ← caller (answer c)
  if stage a == "accepted" && !c.right then throwError "ACCEPTED: `{c.name}`"
  if r.statement == "ANOTHER" then throwError "another statement for `{c.name}`"
  let text := if r.body == "same" then r.body else stage r.body
  return [c.name, if r.statement == "expected" then "made" else r.statement, r.sites, ownStage r.own, text, stage a]

/-- The rows of every case at every transparency, asked in the caller's scope. An error if a question leaves something
behind. -/
def matrix (caller : Caller := id) : MetaM (List (String × List (List String))) := do
  let before ← traces
  let rows ← transparencies.mapM fun (n, t) =>
    return (n, ← cases.mapM (row fun x => withTransparency t (caller x)))
  unless (← traces) == before do throwError "the questions leave something behind"
  return rows

/-- How many cases production accepts in a matrix. -/
def acceptedIn (m : List (String × List (List String))) : Nat :=
  ((m.flatMap (·.2)).filter (·.getLast? == some "accepted")).length

/-- `n` thousand heartbeats for each part that is run apart, as `set_option maxHeartbeats n` gives a command. -/
def heartbeats (n : Nat) : Caller := fun x => withTheReader Core.Context ({ · with maxHeartbeats := n * 1000 }) x

/-- `set_option maxRecDepth n`. Lean compares the depth for equality, so `n` is a limit only where the caller is less
deep than that. -/
def depth (n : Nat) : Caller := fun x => withOptions (maxRecDepth.set · n) x

/-- A question about every case that fails at once. -/
def failing : MetaM Unit := do
  unless acceptedIn (← matrix (heartbeats 1)) == 0 do throwError "the question doesn't fail"

/-- A matrix as text. -/
def shown (m : List (String × List (List String))) : String :=
  "\n".intercalate <| m.map fun (n, rows) =>
    s!"{n}\n" ++ "\n".intercalate (rows.map fun r => "  " ++ " | ".intercalate r)

/-! ## Whether a setting is one

The statement that production had before step V33 is elaborated where it is asked for, and an instance is searched for
there. So these two say whether a scope would have made a difference to such a read. -/

/-- Whether the unit's names mean something else here than from the root. -/
def shadowed : MetaM Bool := do
  match ← runApart (V33Before.oblType (subject `honest)).run' with
  | .ok e => return e != expected (subject `honest)
  | .error _ => return true

/-- Whether another instance for lists is found here than the one of the lists' own module. -/
def otherInstance : MetaM Bool :=
  withLocalDeclD `α (mkSort 1) fun α => do
    let found ← synthInstance (mkApp (mkConst ``KicsLean.NonDet) (mkApp (mkConst ``_root_.List.L) α))
    return found != mkApp (mkConst ``_root_.List.L.instNonDet) α

end Cleap.Bridge.V35Reads
