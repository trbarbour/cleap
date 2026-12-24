import Cleap.Bridge.V31Write

/-!
# Cleap.Bridge.V31Check: a validator with two repairs, each on or off (step V31, items 1 and 3)

doc/TASK-LEAN-AFTER-476.md, V31. Test-only. `validate` goes through the stages of `PairGen.g3Exception` with
production's own functions, and says at which stage a unit is refused. It has none of the class's own checks. The two
repairs of REPORT-V30 section 4 are options of it:

* **direct** (`directFault?`): the obligation is the class's statement about this unit's functions, its table and its
  term, each as a bare constant at the statement's own element type and instance. The whole statement is compared.
* **fixed**: the unit is written from the templates (`V31Write.write`), and not by `V29Write.write`.

`current` is production's answer, with all of the class's checks, and doesn't depend on either.
-/

namespace Cleap.Bridge.V31Check

open Lean Meta
open Cleap.Bridge.V24Decide (Subject)
open Cleap.Meta.PairGen (G3Checker G3Reading G3Site G3Exception asWritten evidenceFault? fuelOf g3Exception
  mentionsData runApart sitesOf writtenFault?)

/-! ## The first repair -/

/-- The arguments of `V23Rec.Obl`, in order. -/
def argumentNames : List String :=
  ["element type", "instance", "fuel function", "level", "matcher", "table of operations", "term"]

/-- The names of a unit's table and term. -/
def tableOf (u : Subject) : Name := u.unit ++ `occOps
def termOf (u : Subject) : Name := u.unit ++ `occTerm

/-- **The statement that a unit's obligation has to be**: the template `V31Templates.Statement` at five constants. -/
def expected (u : Subject) : MetaM Expr := do
  let N ← V31Write.namesOf u
  V31Write.fill ``V31Templates.Statement
    #[mkConst N.L, mkConst N.G, mkConst N.M, mkConst (tableOf u), mkConst (termOf u)]

/-- Where a statement parts from the expected one, for the message. It decides nothing. -/
def difference (want got : Expr) : MetaM String := do
  let .forallE _ _ (.forallE _ _ wantBody _) _ := want | throwError "internal: the statement's form"
  let .forallE _ (.sort (.succ .zero)) (.forallE _ inst body _) _ := got |
    return "it isn't about every element type of `Type` with an instance"
  unless inst == mkApp (mkConst ``KicsLean.NonDet) (.bvar 0) do return "it isn't about every instance of the class"
  unless body.isAppOf ``V23Rec.Obl do return "it is another statement"
  let (as, bs) := (wantBody.getAppArgs, body.getAppArgs)
  unless as.size == bs.size do return "it is another statement"
  for what in argumentNames, a in as, b in bs do
    -- with the two binders put back, so that it can be printed
    unless a == b do
      let text ← forallTelescope got fun xs _ => do
        let (a, b) := (a.instantiateRev xs, b.instantiateRev xs)
        let short := s!"{← ppExpr b}"
        -- with its implicit arguments, where only these differ
        if short != s!"{← ppExpr a}" then return short
        withOptions (·.setBool `pp.explicit true) do return s!"{← ppExpr b}"
      return s!"its {what} is `{text}`"
  return "it differs in universe arguments"

/-- **Whether an obligation is directly about unit `u`** (item 1); the reason when it isn't.

*What is harmless*: the names of the two bound variables, whether they are explicit, and metadata. *Everything else
is a difference*: a coercion, an eta-expansion, a redex, a `let`, a definition that unfolds to the function, another
instance or element type, a premise, and universe arguments. So a name that occurs somewhere inside an argument
counts for nothing. And the constants for the table and the term stand for what was handed over with the statement.

Together with a theorem of this type (`evidenceFault?`), the kernel has checked that the three functions have the
types that `V23Rec.Obl` wants. -/
def directFault? (u : Subject) (r : G3Reading) : MetaM (Option String) := do
  let (want, got) := (asWritten (← expected u), asWritten r.statement)
  unless want == got do return some (← difference want got)
  for (n, e) in [(termOf u, r.term), (tableOf u, r.table)] do
    let some (.defnInfo ci) := (← getEnv).find? n | return some s!"`{n}` is no definition"
    unless ci.levelParams.isEmpty && ci.value == e do return some s!"`{n}` is not what was handed over"
  return none

/-! ## The stages -/

/-- Which repairs are on. -/
structure Repairs where
  direct : Bool
  fixed : Bool
  deriving DecidableEq, Repr

/-- Where a unit can be refused, in the order in which it is looked at. -/
inductive Stage where
  /-- The class's own decision. Only `current` has it. -/
  | ownChecks
  /-- The obligation can't be stated. -/
  | statement
  /-- It doesn't mention the unit's level, fuel function, term and table. -/
  | mentions
  /-- It isn't directly about them. The first repair. -/
  | direct
  /-- The sites in the level aren't those handed over. -/
  | sites
  /-- The unit can't be written. -/
  | writer
  /-- The unit isn't what was written. -/
  | comparison
  /-- No theorem proves the obligation. -/
  | evidence
  deriving DecidableEq, Repr

def Stage.text : Stage → String
  | .ownChecks => "the class's own checks"
  | .statement => "the obligation's elaboration"
  | .mentions => "what the obligation mentions"
  | .direct => "the direct obligation"
  | .sites => "the sites"
  | .writer => "the writer"
  | .comparison => "the comparison"
  | .evidence => "the evidence"

/-- A validator's answer: the first stage that refuses, with its reason. -/
inductive Answer where
  | accepts (sites : List G3Site)
  | refuses (stage : Stage) (why : String)

def Answer.accepted : Answer → Bool
  | .accepts _ => true
  | .refuses .. => false

/-- The first line of a reason. -/
def firstLine (why : String) : String := (why.takeWhile (· != '\n')).toString

def Answer.text : Answer → String
  | .accepts sites => s!"accepted, sites {G3Site.line sites}"
  | .refuses stage why => s!"refused by {stage.text}: {firstLine why}"

/-- The writer that the repairs ask for. -/
def Repairs.write (r : Repairs) (u : Subject) : (term table : Expr) → MetaM Cleap.Meta.PairGen.G3Written :=
  if r.fixed then V31Write.write u else V29Write.write u

/-- **The validator without the class's own checks, and with the repairs that are on.** `stated` gives the obligation
with its data, and `thm` is the theorem that is to prove it. The stages are those of `PairGen.g3Exception`, in its
order, with the first repair between them. -/
def validate (repairs : Repairs) (u : Subject) (stated : MetaM G3Reading) (thm : Name) : MetaM Answer := do
  let r ← match ← runApart stated with
    | .error why => return .refuses .statement why
    | .ok r => pure r
  let used := r.statement.getUsedConstants
  for f in [u.G, ← fuelOf u.G] do
    unless used.contains f do return .refuses .mentions s!"nothing about `{f}`"
  for (what, e) in [("term", r.term), ("table", r.table)] do
    unless mentionsData (← getEnv) r.statement e do return .refuses .mentions s!"nothing about its {what}"
  if repairs.direct then
    match ← runApart (directFault? u r) with
    | .error why | .ok (some why) => return .refuses .direct why
    | .ok none => pure ()
  let sites ← match ← runApart (sitesOf u.G) with
    | .error why => return .refuses .sites why
    | .ok sites => pure sites
  unless sites == r.sites do
    return .refuses .sites s!"handed over are {G3Site.line r.sites}, and `{u.G}` has {G3Site.line sites}"
  let w ← match ← runApart (repairs.write u r.term r.table) with
    | .error why => return .refuses .writer why
    | .ok w => pure w
  match ← runApart (writtenFault? u.G w) with
  | .error why | .ok (some why) => return .refuses .comparison why
  | .ok none => pure ()
  match ← evidenceFault? thm r.statement with
  | some why => return .refuses .evidence why
  | none => return .accepts sites

/-- The same as a checker for production's own `PairGen.g3Exception`. The first repair is part of the obligation. -/
def asChecker (repairs : Repairs) (u : Subject) (stated : MetaM G3Reading) (thm : Name) : G3Checker where
  obligation _ := do
    let r ← stated
    if repairs.direct then
      if let some why ← directFault? u r then throwError "{why}"
    return r
  write _ := repairs.write u
  propose _ := return thm

/-- **`validate`, checked against production's own function**: an error where the two part. -/
def answer (repairs : Repairs) (u : Subject) (stated : MetaM G3Reading) (thm : Name) : MetaM Answer := do
  let a ← validate repairs u stated thm
  let accepted := (← g3Exception (return some (asChecker repairs u stated thm)) u.G) matches .proved _
  unless accepted == a.accepted do throwError "internal: `g3Exception` answers otherwise than `validate`"
  return a

/-- The class's obligation, as production states it: after its own decision on the unit. -/
def classStated (u : Subject) : MetaM G3Reading := do
  G3Reading.ofStated (← (V24Checker.dispatch V24Checker.classes u (·.obligation u)).run')

/-- **The current checks**: production's checker, for a unit that the lifter needn't have made. -/
def current (u : Subject) (thm : Name) : MetaM Answer := do
  match ← runApart (classStated u) with
  | .error why => return .refuses .ownChecks why
  | .ok _ => answer ⟨false, false⟩ u (classStated u) thm

end Cleap.Bridge.V31Check
