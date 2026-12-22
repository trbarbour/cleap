import Cleap.Bridge.V20G3Class
import Cleap.Bridge.V21Matcher
import Cleap.Bridge.V22Read

/-!
# Cleap.Bridge.V22Class: `#logic_nested_class`, the obligation of a nested selection generated (V22.2)

doc/TASK-V22.md W2, W7, H1. `#logic_nested_class u` proves for the unit `u` what refusal G3
protects, by the theorems of `Cleap.Bridge.V22Zip`, or refuses and emits nothing. It asks:

1. the validator accepts `u.G` against the lifter's record of `u`;
2. the occurrences of its step are read (`readStep`), with its other arms, its matcher and its fuel
   level the class's term for term, and are the validator's own occurrences (`agrees`);
3. the data passes the check of the obligation, and its `nil` arm makes no call;
4. `#logic_matcher_class` has given its matcher's evidence, a registered proof of `ListCase`.

It emits, recorded for the audit: `u.nestedStep`, `u.nestedOpsNil`, `u.nestedOpsCons` (the
occurrences and the operations of the two arms) and the theorem `u.nestedObl : ZipObl …`, from the
equations and the erasure by `rfl`, and the check by `decide`. The command runs under
`Cleap.Meta.Atomic.atomically`.

`#nested_compare G` is the comparison (W7): the validator's verdict, production's, and the
obligation when it is proved for this unit's own occurrences. Production's verdict stands. What the
comparison can and can't find is written in `doc/BOUNDARY-G3.md`.
-/

namespace Cleap.Bridge.V22Class

open Lean Meta Elab Command Term
open Cleap.Bridge.V22Zip
open Cleap.Bridge.V22Read (readStep agrees fuelFault)
open Cleap.Bridge.V20G3Class (productionRefusal)
open Cleap.Bridge.V24Evidence (reflectRepr addGenData notEvidence?)

/-- A refusal of `#logic_nested_class`. -/
def refuseN {α : Type} (u : Name) (msg : MessageData) : MetaM α :=
  throwError m!"#logic_nested_class: `{u}` is not in the class of step V22.2: {msg}"

/-- The names of a unit's evidence. -/
def stepName (u : Name) : Name := u ++ `nestedStep
/-- The operations of the arm where the second list is empty. -/
def opsNilName (u : Name) : Name := u ++ `nestedOpsNil
/-- The operations of the arm where it is not. -/
def opsConsName (u : Name) : Name := u ++ `nestedOpsCons
/-- The obligation. -/
def oblName (u : Name) : Name := u ++ `nestedObl

/-- The evidence of the unit's matcher, applied to its types: a registered proof of `ListCase`, of
this matcher. -/
def matcherEvidence (M : Expr) : MetaM (Except String Expr) := do
  let .const (.str m "L") _ := M.getAppFn | return .error s!"its matcher `{M}` is not a lifted one"
  let thm := m ++ `listCase
  let ty ← forallTelescope (← inferType (mkConst (m ++ `L))) fun xs _ => do
    let lead ← xs.filterM fun x => return !(← x.fvarId!.getBinderInfo).isExplicit
    mkForallFVars lead (← mkAppM ``V21ListCase.ListCase #[mkAppN (mkConst (m ++ `L)) lead])
  if let some why ← notEvidence? thm ty then
    return .error s!"its matcher has no evidence (`#logic_matcher_class {m}`): {why}"
  return .ok (mkAppN (mkConst thm) M.getAppArgs)

/-- Runs `k` on the unit's types and instances, and on the statement of the obligation at them, for
the data under the unit's names. -/
def withObl {γ : Type} (u : Name) (rd : V22Read.Reading) (k : Array Expr → Expr → TermElabM γ) :
    TermElabM γ := do
  forallTelescope (← inferType (mkConst (u ++ `L))) fun xs _ => do
    let lead ← xs.filterM fun x => return !(← x.fvarId!.getBinderInfo).isExplicit
    let at_ (n : Name) := mkAppN (mkConst n) lead
    k lead (← mkAppM ``ZipObl #[at_ (u ++ `L), at_ (u ++ `G), rd.matcher.beta lead,
      at_ (opsNilName u), at_ (opsConsName u), mkConst (stepName u)])

/-- The reading of a unit that is in the class, or the reason it isn't. Shared by the command and the
comparison. -/
def readUnit (u : Name) : MetaM (Except MessageData V22Read.Reading) := do
  let G := u ++ `G
  unless (← getEnv).contains G do return .error m!"it has no level `{G}`"
  let rd ← try readStep G catch e => return .error e.toMessageData
  if let some why ← fuelFault u then
    return .error m!"its fuel level may make another call than its one: {why}"
  let other ← try agrees G rd.step catch e => pure (some e.toMessageData)
  if let some why := other then return .error why
  unless rd.step.linear do
    return .error m!"its occurrences before inlining give one supply to two calls on one path: \
      {repr rd.step}"
  unless (rd.step.nil.calls []).isEmpty do
    return .error m!"it makes a call where its second list is empty: {repr rd.step}"
  return .ok rd

/-- Emits the data of a reading and the obligation proved from it. The kernel checks that the data
means the unit's equation, whatever reading it is given. -/
def emitObl (u : Name) (rd : V22Read.Reading) : TermElabM Unit := do
  addGenData (stepName u) (mkConst ``Step) (← reflectRepr rd.step (mkConst ``Step))
  addGenData (opsNilName u) (← inferType rd.opsNil) rd.opsNil
  addGenData (opsConsName u) (← inferType rd.opsCons) rd.opsCons
  let (ty, val) ← withObl u rd fun lead stmt => do
    let hM ← match ← matcherEvidence (rd.matcher.beta lead) with
      | .ok p => exprToSyntax p
      | .error why => refuseN u why
    let val ← try V21Matcher.elabAt (← `(Cleap.Bridge.V22Zip.zipObl_of
        ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
        ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
          fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
        (fun _ _ _ _ _ _ _ => rfl) $hM (by decide) (by decide))) stmt
      catch e => refuseN u m!"an equation does not hold by `rfl`: {e.toMessageData}"
    return (← mkForallFVars lead stmt, ← mkLambdaFVars lead val)
  Cleap.Meta.PairGen.addGenTheorem (oblName u) ty val

/-- **`#logic_nested_class u`** (step V22.2): see the module's documentation. -/
def nestedClass (u : Name) : TermElabM Unit := do
  match ← Cleap.Meta.PairGen.validateDecl (u ++ `G) with
  | .accept => pure ()
  | .refuse why => refuseN u m!"the validator refuses it: {why}"
  | .noRecord c => refuseN u m!"no record ({c.text})"
  match ← readUnit u with
  | .ok rd => emitObl u rd
  | .error why => refuseN u why
  logInfo m!"#logic_nested_class {u}: in the class of step V22.2; {oblName u} (the obligation \
    before inlining, H1 and H2), from {stepName u}, {opsNilName u} and {opsConsName u}"

/-- `#logic_nested_class u` (step V22.2). -/
syntax (name := logicNestedClass) "#logic_nested_class " ident : command

/-- The entry point of `#logic_nested_class`, under the shared rollback wrapper. -/
@[command_elab logicNestedClass] def elabLogicNestedClass : CommandElab := fun stx => do
  let u := stx[1].getId
  Cleap.Meta.Atomic.atomically <| liftTermElabM <| nestedClass u

/-! ## The comparison (W7) -/

/-- Whether a constant's value is `v`. -/
def valueIs (n : Name) (v : Expr) : MetaM Bool := do
  let some (.defnInfo ci) := (← getEnv).find? n | return false
  return ci.value == v

/-- What the obligation `obl` lacks as evidence for unit `u`, if anything, and whether the unit's
tables of operations are the ones read now. The tables are compared for information only: the
obligation is about the occurrences, and the kernel checked the erasure with the tables it names. -/
def evidence (u obl : Name) : TermElabM (Option String × Bool) := do
  let rd ← match ← readUnit u with
    | .ok rd => pure rd
    | .error _ => return (some "its occurrences are not the class's", false)
  unless ← valueIs (stepName u) (← reflectRepr rd.step (mkConst ``Step)) do
    return (some s!"`{stepName u}` is not the occurrences of `{u ++ `G}`", false)
  let ty ← try withObl u rd fun lead stmt => mkForallFVars lead stmt
    catch _ => return (some s!"there is no statement for `{u}`", false)
  let ops := (← valueIs (opsNilName u) rd.opsNil) && (← valueIs (opsConsName u) rd.opsCons)
  return (← notEvidence? obl ty, ops)

/-- **The comparison** on level `G`, given the validator's verdict and the theorem to consult. The
refusal is said to be unneeded only when the validator accepts, production's refusal is G3, and the
obligation is proved for this unit's own occurrences. -/
def compareWith (G : Name) (v : Cleap.Meta.PairGen.Verdict) (obl : Name) : TermElabM String := do
  let p ← productionRefusal G
  let vt := match v with
    | .accept => "accepts"
    | .refuse _ => "refuses"
    | .noRecord c => s!"has no record ({c.text})"
  let pt := match p with
    | none => "accepts"
    | some r => if r.isG3 then "refuses (G3)" else "refuses (another reason than G3)"
  let raw := s!"{G}: the validator {vt}; production {pt}"
  unless v == .accept && p.any (·.isG3) do return raw
  let (o, ops) ← evidence G.getPrefix obl
  let o := match o with
    | none => s!"; the obligation of G3 proved on its occurrences before inlining (H1 of step V22: \
        `{obl}`), so this refusal isn't needed for this unit" ++
        (if ops then "" else "; its operations are not the ones read now")
    | some why => s!"; no obligation: {why}"
  return s!"{raw}{o}; production's verdict stands"

/-- `#nested_compare G`: the comparison, with the unit's own record and theorem. Emits nothing. -/
elab "#nested_compare " g:ident : command => liftTermElabM do
  let G := g.getId
  logInfo (← compareWith G (← Cleap.Meta.PairGen.validateDecl G) (oblName G.getPrefix))

end Cleap.Bridge.V22Class
