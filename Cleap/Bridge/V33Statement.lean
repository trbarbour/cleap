import Cleap.Bridge.V31Templates
import Cleap.Meta.PairTarget

/-!
# Cleap.Bridge.V33Statement: what has to be proved of a unit, and whether a statement is that (step V33)

doc/REVIEW-LEAN-DURING-478.md section 1. **Trusted**: the exception to refusal G3 for `List.filter`'s class rests on
the statement that is made here.

* `template` and `fill` read a definition of `Cleap.Bridge.V31Templates` and put constants in the places of its first
  parameters. Nothing is elaborated, so no notation, macro, instance or coercion in the asking module has a say.
* `statement` is the obligation of a unit: the template `V31Templates.Statement` at the unit's five constants.
* `directFault?` compares a statement with that, as a whole. The class's dispatcher asks it of whatever a class
  states (`V24Checker.UnitClass.obligation`).
-/

namespace Cleap.Bridge.V33Statement

open Lean Meta
open Cleap.Meta.PairGen (G3Reading asWritten)

/-! ## Templates -/

/-- The module whose definitions are the templates. -/
def home : Name := `Cleap.Bridge.V31Templates

/-- **The value of a template**: of a definition of that module and of no other, without universe parameters. -/
def template (n : Name) : MetaM Expr := do
  let env ← getEnv
  let some (.defnInfo ci) := env.find? n | throwError "there is no template `{n}`"
  unless (env.getModuleIdxFor? n).bind (env.header.moduleNames[·]?) == some home do
    throwError "`{n}` is not a definition of `{home}`"
  unless ci.levelParams.isEmpty do throwError "the template `{n}` has universe parameters"
  return ci.value

/-- A template at its first parameters. There are at least so many. -/
def fill (n : Name) (args : Array Expr) : MetaM Expr := do
  let e ← template n
  unless args.size ≤ e.getNumHeadLambdas do throwError "`{n}` has fewer parameters than {args.size}"
  return e.beta args

/-! ## The statement -/

/-- What an obligation is about: five constants. -/
structure Target where
  /-- The unit's fuel function. -/
  fuel : Name
  level : Name
  matcher : Name
  /-- The table of operations. -/
  table : Name
  term : Name

/-- The template's text at the five constants, whatever they are. -/
def text (t : Target) : MetaM Expr :=
  fill ``V31Templates.Statement #[mkConst t.fuel, mkConst t.level, mkConst t.matcher, mkConst t.table, mkConst t.term]

/-- **What has to be proved of a unit. Trusted.** It is a proposition: the five constants have the types that the class
wants, or this throws. -/
def statement (t : Target) : MetaM Expr := do
  let e ← text t
  check e
  unless ← isProp e do throwError "internal: the obligation is no proposition"
  return e

/-! ## Whether a statement is direct -/

/-- The arguments of `V23Rec.Obl`, in order. -/
def argumentNames : List String :=
  ["element type", "instance", "fuel function", "level", "matcher", "table of operations", "term"]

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

/-- **Whether a statement is directly about a unit**, and about the data that was handed over with it; the reason when
it isn't.

*What is harmless*: the names of the two bound variables, whether they are explicit, and metadata. *Everything else
is a difference*: a coercion, an eta-expansion, a redex, a `let`, a definition that unfolds to the function, another
instance or element type, a premise, and universe arguments. So a name that occurs somewhere inside an argument
counts for nothing. And the constants for the table and the term stand for what was handed over with the statement. -/
def directFault? (t : Target) (r : G3Reading) : MetaM (Option String) := do
  let (want, got) := (asWritten (← text t), asWritten r.statement)
  unless want == got do return some (← difference want got)
  for (n, e) in [(t.term, r.term), (t.table, r.table)] do
    let some (.defnInfo ci) := (← getEnv).find? n | return some s!"`{n}` is no definition"
    unless ci.levelParams.isEmpty && ci.value == e do return some s!"`{n}` is not what was handed over"
  return none

end Cleap.Bridge.V33Statement
