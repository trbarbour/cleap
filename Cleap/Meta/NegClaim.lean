import Cleap.Meta.Ext
import KicsLean.Complement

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
specification is `S` (by `isDefEq`). Anything else is refused with the reason. The strong claim
(¬G → R⁻, D4) is never registered: `#logic_neg_claims S` shows it as derived (by
`KicsLean.Complement.refutesAll_of`, E1) when `coversRules` and `refComplete` are both registered,
and as not derived otherwise. Nothing is generated: the registry records names only.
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

/-- Checks and records a registration (D3, D7). -/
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

/-- `#logic_neg_claims S`: one row per claim of the specification `S`, with the theorem that
registers it, and the strong claim's row (derived or not, D4). -/
elab "#logic_neg_claims " id:ident : command => liftTermElabM do
  let spec ← realizeGlobalConstNoOverloadWithInfo id
  let m := negClaimExt.getState (← getEnv)
  let row (c : NegClaim) : String :=
    match m.find? (negClaimKey spec c) with
    | some d => s!"  {c.name} ({c.gloss}): registered {d}"
    | none => s!"  {c.name} ({c.gloss}): not registered"
  let has (c : NegClaim) : Bool := (m.find? (negClaimKey spec c)).isSome
  let strong :=
    if (has .coversRules && has .refComplete) || has .complement then
      "  refutesAll (¬G → R⁻): derived by KicsLean.Complement.refutesAll_of"
    else "  refutesAll (¬G → R⁻): not derived (needs coversRules and refComplete)"
  logInfo m!"negative claims of {spec}:\n{"\n".intercalate (NegClaim.all.map row)}\n{strong}"

end Cleap.Meta
