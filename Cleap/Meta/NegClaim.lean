import Cleap.Meta.Ext
import KicsLean.Complement
library_module generator

/-!
# Cleap.Meta.NegClaim: the claims of a negative request, registered (step NEG3, NEG3.3)

Metaprogram module. doc/TASK-NEG3.md D3, D4, D7.

A specification (`KicsLean.Complement.Spec`) is a named constant. Each of the three claims of D3 is
registered against it with `@[logic_neg_claim kind S]` on a theorem that states it:

* `negSound`: `KicsLean.Complement.NegSound r` for a negative run `r` of `S` (R⁻ → E⁻);
* `coversRules`: `KicsLean.Complement.NegCoversRules r` (E⁻ → R⁻);
* `refComplete`: `KicsLean.Complement.RefComplete S` (¬G → E⁻ on the observations);
* `complement`: `KicsLean.Complement.IsComplement r`, all three for one run (D7: a complement of
  `S` excludes every branch of `S`'s graph, so a complement of one branch, a theorem about another
  specification, is refused).

The registration checks the theorem's statement: its head is the claim's definition, and its
specification is `S` (by `isDefEq`). Anything else is refused with the reason, and so is a second
registration of one claim of `S` (N5 of doc/TASK-NEG4.md). The strong claim (¬G → R⁻, D4) is never
registered. Since step NEG4 (N5) `#logic_neg_claims S` prints the run of each run-specific row,
read off the registered theorem's statement, and offers the strong claim (by
`KicsLean.Complement.refutesAll_of`, E1) only for one run: when the soundness and coverage rows name
the same run and `refComplete`, a row of the specification, is registered, or when a complement is
registered. Two rows that name different runs are refused, naming both; so is a claim registered by
two conflicting imports. Nothing is generated: the registry records names only.
-/

open Lean Elab Command Meta Term

namespace Cleap.Meta

/-- The claims of a negative request (D3) and the complement (D7). -/
inductive NegClaim where
  | negSound
  | coversRules
  | refComplete
  | complement
  deriving BEq, Inhabited, Repr

namespace NegClaim

def all : List NegClaim := [.negSound, .coversRules, .refComplete, .complement]

def name : NegClaim → String
  | .negSound => "negSound"
  | .coversRules => "coversRules"
  | .refComplete => "refComplete"
  | .complement => "complement"

def ofName? (s : String) : Option NegClaim := all.find? (·.name == s)

/-- The definition that states the claim. -/
def head : NegClaim → Name
  | .negSound => ``KicsLean.Complement.NegSound
  | .coversRules => ``KicsLean.Complement.NegCoversRules
  | .refComplete => ``KicsLean.Complement.RefComplete
  | .complement => ``KicsLean.Complement.IsComplement

/-- What the claim says, for the listing. -/
def gloss : NegClaim → String
  | .negSound => "R⁻ → E⁻"
  | .coversRules => "E⁻ → R⁻"
  | .refComplete => "¬G → E⁻"
  | .complement => "all three, one run"

end NegClaim

/-- Registered claims: `S ++ kind ↦ theorem`. -/
initialize negClaimExt : MapExt Name ← registerMapExt `Cleap.Meta.negClaimExt

/-- The registry key of a claim of the specification `spec`. -/
def negClaimKey (spec : Name) (c : NegClaim) : Name := spec ++ Name.mkSimple c.name

/-- The specification argument of a claim's statement: for `RefComplete S` the second argument,
for the others the specification index of the run's type, which is the second argument too
(`NegSound (γ := γ) (S := S) r`). -/
def claimSpec? (ty : Expr) (c : NegClaim) : Option Expr :=
  let ty := ty.consumeMData
  if ty.isAppOf c.head && ty.getAppNumArgs ≥ 2 then some (ty.getArg! 1) else none

/-- The run a run-specific claim is about (N5 of doc/TASK-NEG4.md): the last argument of
`NegSound r`, `NegCoversRules r` or `IsComplement r`; `RefComplete` is about the specification and
has none. -/
def claimRun? (ty : Expr) (c : NegClaim) : Option Expr :=
  match c with
  | .refComplete => none
  | _ =>
    let ty := ty.consumeMData
    if ty.isAppOf c.head && ty.getAppNumArgs ≥ 3 then some ty.appArg! else none

/-- Every registration of the claim `c` of `spec`, from the imported modules and this one, with its
module, without repeats (N5, T5): Lean's merge of imported entries keeps one of two conflicting
registrations silently, so the conflict is read off every module's own entries. -/
def negClaimEntries (spec : Name) (c : NegClaim) : CoreM (Array (Name × Name)) := do
  let env ← getEnv
  let key := negClaimKey spec c
  let mut out : Array (Name × Name) := #[]
  for h : i in [:env.header.moduleNames.size] do
    for (k, t) in negClaimExt.getModuleEntries env i do
      if k == key && !(out.any (·.1 == t)) then out := out.push (t, env.header.moduleNames[i])
  for (k, t) in negClaimExt.getEntries env do
    if k == key && !(out.any (·.1 == t)) then out := out.push (t, env.mainModule)
  return out.qsort fun a b => a.1.toString < b.1.toString

/-- The one registration of a claim, or `none`; refused, naming every registration, when two
modules registered the claim with different theorems (T5). -/
def negClaimFind (spec : Name) (c : NegClaim) : CoreM (Option Name) := do
  let es ← negClaimEntries spec c
  if h : es.size = 1 then return some es[0].1
  if es.isEmpty then return none
  let items := ", ".intercalate (es.toList.map fun (t, m) => s!"`{t}` (module `{m}`)")
  throwError "logic: the claim {c.name} of `{spec}` is registered {es.size} times, by {items}; registrations from conflicting imports are refused (N5 of doc/TASK-NEG4.md)"

/-- Checks and records a registration (D3, D7). A claim already registered for the specification is
refused, naming the registration there (N5). -/
def registerNegClaim (decl spec : Name) (c : NegClaim) : MetaM Unit := do
  let info ← getConstInfo decl
  unless info matches .thmInfo _ do
    throwError "logic: `{decl}` is not a theorem"
  let ty ← whnfR info.type
  let some s := claimSpec? ty c
    | throwError "logic: `{decl}` does not state `{c.head}` (the claim {c.name}, {c.gloss}): {info.type}"
  let specC ← mkConstWithLevelParams spec
  unless ← isDefEq s specC do
    throwError "logic: `{decl}` states {c.name} of the specification {s}, not of `{spec}`"
  if let some old ← negClaimFind spec c then
    throwError "logic: the claim {c.name} of `{spec}` is already registered by `{old}`; `{decl}` is refused (N5 of doc/TASK-NEG4.md)"
  modifyEnv (negClaimExt.addEntry · (negClaimKey spec c, decl))

syntax (name := logic_neg_claim) "logic_neg_claim " ident ident : attr

initialize registerBuiltinAttribute {
  name := `logic_neg_claim
  descr := "registers a theorem as a claim of a negative request of a specification (TASK-NEG3, D3)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => Atomic.atomically do
    unless kind == .global do throwError "logic: `logic_neg_claim` must be global"
    let cId : Ident := ⟨stx[1]⟩
    let sId : Ident := ⟨stx[2]⟩
    let some c := NegClaim.ofName? cId.getId.toString
      | throwError "logic: unknown negative claim `{cId.getId}` (negSound, coversRules, refComplete or complement)"
    let spec ← realizeGlobalConstNoOverloadWithInfo sId
    discard <| (registerNegClaim decl spec c).run' }

/-- The run of a registered run-specific claim, read off its theorem's statement. -/
def registeredRun (decl : Name) (c : NegClaim) : MetaM (Option Expr) := do
  let ty ← whnfR (← getConstInfo decl).type
  return claimRun? ty c

/-- `#logic_neg_claims S`: one row per claim of the specification `S`, with the theorem that
registers it and, for a run-specific claim, its run (N5); and the strong claim's row (D4). The
strong claim is offered for a run only when the soundness and the coverage rows name that run (or a
complement of it is registered) and refutation completeness, a row of the specification, is
registered; when the soundness and coverage rows name two runs it is refused, naming both. A claim
registered from two conflicting imports is refused, naming both (T5). -/
elab "#logic_neg_claims " id:ident : command => liftTermElabM do
  let spec ← realizeGlobalConstNoOverloadWithInfo id
  let mut found : Array (NegClaim × Option (Name × Option Expr)) := #[]
  for c in NegClaim.all do
    match ← negClaimFind spec c with
    | some d => found := found.push (c, some (d, ← registeredRun d c))
    | none => found := found.push (c, none)
  let get (c : NegClaim) : Option (Name × Option Expr) :=
    (found.find? (·.1 == c)).bind (·.2)
  let pp (e : Expr) : MetaM String := return toString (← ppExpr e)
  let mut rows : Array String := #[]
  for (c, e) in found do
    match e with
    | some (d, some r) => rows := rows.push s!"  {c.name} ({c.gloss}): registered {d}\n    run: {← pp r}"
    | some (d, none) => rows := rows.push s!"  {c.name} ({c.gloss}): registered {d}"
    | none => rows := rows.push s!"  {c.name} ({c.gloss}): not registered"
  let strong : String ← do
    let hasK := (get .refComplete).isSome
    match get .complement with
    | some (_, some r) =>
      pure s!"  refutesAll (¬G → R⁻): offered by KicsLean.Complement.IsComplement.refutesAll, for the registered complement\n    run: {← pp r}"
    | _ =>
      match get .negSound, get .coversRules with
      | some (_, some rs), some (_, some rc) =>
        if ← isDefEq rs rc then
          if hasK then
            pure s!"  refutesAll (¬G → R⁻): offered by KicsLean.Complement.refutesAll_of, for the one run of negSound and coversRules\n    run: {← pp rc}"
          else pure "  refutesAll (¬G → R⁻): not offered (needs refComplete)"
        else
          pure s!"  refutesAll (¬G → R⁻): refused: negSound and coversRules are about two runs\n    negSound run: {← pp rs}\n    coversRules run: {← pp rc}"
      | _, _ =>
        pure "  refutesAll (¬G → R⁻): not offered (needs negSound and coversRules of one run, and refComplete)"
  logInfo m!"negative claims of {spec}:\n{"\n".intercalate rows.toList}\n{strong}"

end Cleap.Meta
