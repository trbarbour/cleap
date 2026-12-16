import Cleap.Meta.Goodness
import Cleap.Meta.Audit
import KicsLean.Capability

/-!
# Cleap.Meta.Capability: what is proved about a query (step E1, E1.0; K1–K3, K10)

Metaprogram module. doc/TASK-E1.md; doc/DESIGN.md L20, L22, D32.

`#logic_capabilities q` prints, for the logic definition `q`, one row per capability with its
**outcome** (K3), then the functions `q` calls rigidly and its axioms:

* `iterates` (`KicsLean.Capability.Iterates`): proved by the bundle `q.R` when the generator
  proved monotonicity; otherwise the reason it recorded;
* `good` (`KicsLean.Capability.GoodAtEveryFuel`): a registered proof, else the generated
  `q.good` (E1.3, `Cleap.Meta.Goodness`) once checked against the statement, else the reason
  the generator recorded;
* `exact`: derived by `KicsLean.Capability.exact_of` when `iterates` and `good` are proved and
  the lifted type has a lawful probe;
* `source` (`Cleap.Bridge.SourceLevel`, the bridge's statement): a registered paired theorem,
  else unsupported.

A definition with parameters `q a₁ …` has no single program. Its capabilities hold **for every
argument**: `iterates` by the generated bundle `q.R a₁ …` (E1.4), `good` by `q.R.good`, both
checked against the fixed statements for each run `(q.R a₁ …).run`.

The statements are fixed (K1). A proof written by hand is registered with
`@[logic_capability q cap]`, which checks with `isDefEq` that the theorem states exactly the
capability for `q`, and rejects anything else (K2). An outcome is `proved`, `unsupported`,
`resources` (a heartbeat limit) or `internal error` (a proof that should have worked and
didn't): tests pin the kind (K3).
-/

open Lean Elab Command Meta Term

namespace Cleap.Meta

/-- The capabilities (doc/TASK-E1.md, K1). -/
inductive Capability where
  | iterates
  | good
  | exact
  | source
  deriving BEq, Inhabited, Repr

namespace Capability

def all : List Capability := [.iterates, .good, .exact, .source]

def name : Capability → String
  | .iterates => "iterates"
  | .good => "good"
  | .exact => "exact"
  | .source => "source"

def ofName? (s : String) : Option Capability := all.find? (·.name == s)

/-- The key of a registration: `q ++ cap`. -/
def key (q : Name) (c : Capability) : Name := q ++ Name.mkSimple c.name

end Capability

/-- The outcome of a capability for a query (K3). -/
inductive Outcome where
  /-- Proved; `evidence` lists the declarations the proof consists of, whose axioms the
  inventory reports (Codex on PR 45). -/
  | proved (thm : String) (evidence : Array Name)
  | unsupported (why : String)
  | resources (what : String)
  | internalError (msg : String)
  deriving Inhabited

def Outcome.render : Outcome → String
  | .proved t _ => s!"proved by {t}"
  | .unsupported w => s!"unsupported: {w}"
  | .resources w => s!"resources: {w}"
  | .internalError m => s!"internal error: {m}"

/-- The kind of an outcome, without its text: what tests pin where the text can vary (K3). -/
def Outcome.kind : Outcome → String
  | .proved _ _ => "proved"
  | .unsupported _ => "unsupported"
  | .resources _ => "resources"
  | .internalError _ => "internal error"

def Outcome.evidence : Outcome → Array Name
  | .proved _ ev => ev
  | _ => #[]

def Outcome.isProved : Outcome → Bool
  | .proved _ _ => true
  | _ => false

/-- Registered proofs of capabilities: `q ++ cap ↦ theorem` (K2). -/
initialize capabilityExt : MapExt Name ← registerMapExt `Cleap.Meta.capabilityExt

/-- The lift `q.L` of a logic definition `q`. -/
def liftOf (q : Name) : MetaM Name := do
  let l := q ++ `L
  unless (← getEnv).contains l do
    throwError "logic: `{q}` is not a logic definition (no `{l}`)"
  return l

/-- The program of a query: `q.L` when it takes fuel and a supply, `fun n _ => q.L n` when it
takes only fuel. Definitions with parameters have no program (E1.4). -/
def programOf (q : Name) : MetaM (Option Expr) := do
  let l ← liftOf q
  let ty ← inferType (mkConst l)
  forallTelescopeReducing ty fun xs _ => do
    let tys ← xs.mapM inferType
    if tys.size == 2 && tys[0]!.isConstOf ``Nat && tys[1]!.isConstOf ``KicsLean.Supply then
      return some (mkConst l)
    if tys.size == 1 && tys[0]!.isConstOf ``Nat then
      return some (← mkLambdaFVars #[] (.lam `n (mkConst ``Nat)
        (.lam `s (mkConst ``KicsLean.Supply) (mkApp (mkConst l) (.bvar 1)) .default) .default))
    return none

/-- The fixed statement of a capability for the program `P` (K1). `exact` is derived, never
registered. -/
def statementOf (c : Capability) (P : Expr) : MetaM Expr := do
  match c with
  | .iterates => mkAppM ``KicsLean.Capability.Iterates #[P]
  | .good => mkAppM ``KicsLean.Capability.GoodAtEveryFuel #[P]
  | .source =>
    unless (← getEnv).contains `Cleap.Bridge.SourceLevel do
      throwError "logic: the capability `source` needs `Cleap.Bridge.SourceLevel` (import the bridge)"
    -- The source term and its decoding are read off the registered theorem: metavariables
    -- that `isDefEq` assigns; only the program is fixed.
    let c := Lean.mkConst `Cleap.Bridge.SourceLevel
    let (xs, _, _) ← forallMetaTelescope (← inferType c)
    unless ← isDefEq xs.back! P do
      throwError "logic: the program{indentExpr P}\nis not a program of a type with a semantics"
    return mkAppN c xs
  | .exact => throwError "logic: `exact` is derived from `iterates` and `good`; register those"

/-- Checks that `thm` proves the capability `c` of `q`, and registers it (K2). -/
def registerCapability (thm q : Name) (c : Capability) : MetaM Unit := do
  let some P ← programOf q
    | throwError "logic: `{q}` has parameters, so it has no program to state `{c.name}` of"
  let stmt ← statementOf c P
  let ty ← inferType (mkConst thm ((← getConstInfo thm).levelParams.map Level.param))
  unless ← isDefEq ty stmt do
    throwError "logic: `{thm}` does not state the capability `{c.name}` of `{q}`; expected{indentExpr stmt}"
  modifyEnv fun env => capabilityExt.addEntry env (c.key q, thm)

syntax (name := logic_capability) "logic_capability " ident ident : attr

initialize registerBuiltinAttribute {
  name := `logic_capability
  descr := "registers a theorem as a proof of a fixed capability of a logic definition (TASK-E1, K2)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "logic: `logic_capability` must be global"
    let qId : Ident := ⟨stx[1]⟩
    let cId : Ident := ⟨stx[2]⟩
    let some c := Capability.ofName? cId.getId.toString
      | throwError "logic: unknown capability `{cId.getId}` (iterates, good or source)"
    let l ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom qId (qId.getId ++ `L))
    discard <| (registerCapability decl l.getPrefix c).run' }

/-- Classifies a reason that the generator recorded for missing evidence (K3). -/
def classifyReason (why : String) : Outcome :=
  if (why.splitOn "maxHeartbeats").length > 1 || (why.splitOn "heartbeats").length > 1 then
    .resources why
  else if (why.splitOn "did not elaborate").length > 1 || (why.splitOn "failed").length > 1 then
    .internalError why
  else .unsupported why

/-- For a definition with parameters `q a₁ …` (TASK-E1, E1.4): whether `q.R` is its bundle
(each run `(q.R a₁ …).run` is `fun n s => q.L n s (embed a₁) …`, checked by `isDefEq`), and
whether `q.R.good` states `GoodAtEveryFuel` of every run. The parameters must range over `q`'s
source types. A user declaration that merely has the name is no evidence. -/
def paramBundle (q l : Name) : MetaM (Bool × Bool) := do
  let env ← getEnv
  unless env.contains (q ++ `R) do return (false, false)
  try
    -- The parameter domains must be `q`'s own source types, in order (Codex on PR 50): a
    -- bundle over a narrower domain (a subtype, `Empty`) would prove nothing about `q`.
    let some srcs ← paramSources env (← inferType (mkConst l)) | return (false, false)
    forallTelescopeReducing (← inferType (mkConst (q ++ `R))) fun xs _ => do
      if xs.isEmpty || xs.size != srcs.size then return (false, false)
      for (x, src) in xs.zip srcs do
        unless ← isDefEq (← inferType x) (mkConst src) do return (false, false)
      let run ← mkAppM ``KicsLean.Refining.run #[mkAppN (mkConst (q ++ `R)) xs]
      let embs ← xs.mapM fun x => mkAppM ``KicsLean.Embed.embed #[x]
      let P ← withLocalDeclD `n (mkConst ``Nat) fun n =>
        withLocalDeclD `s (mkConst ``KicsLean.Supply) fun s =>
          mkLambdaFVars #[n, s] (mkAppN (mkConst l) (#[n, s] ++ embs))
      unless ← isDefEq run P do return (false, false)
      let goodOk ← if env.contains (q ++ `R ++ `good) then
          try
            let stmt ← mkForallFVars xs (← mkAppM ``KicsLean.Capability.GoodAtEveryFuel #[run])
            isDefEq (← inferType (mkConst (q ++ `R ++ `good))) stmt
          catch _ => pure false
        else pure false
      return (true, goodOk)
  catch _ => return (false, false)

/-- The outcome of each capability of `q`. -/
def capabilities (q : Name) : MetaM (List (Capability × Outcome)) := do
  let env ← getEnv
  let l ← liftOf q
  let prog ← programOf q
  let (paramOk, paramGood) ← if prog.isNone then paramBundle q l else pure (false, false)
  let registered (c : Capability) : Option Outcome :=
    (findIn capabilityExt env (c.key q)).map fun t => .proved s!"{t} (registered)" #[t]
  -- A bundle counts only if it is a `Refining` program whose run is this query's program: a
  -- user declaration that merely has the name `q.R` is no evidence (Codex on PR 45).
  let bundleOk ← match prog with
    | some P =>
      if env.contains (q ++ `R) then
        try
          let run ← mkAppM ``KicsLean.Refining.run #[mkConst (q ++ `R)]
          isDefEq run P
        catch _ => pure false
      else pure false
    | none => pure false
  let iter : Outcome := match registered .iterates with
    | some o => o
    | none =>
      if bundleOk then .proved s!"{q ++ `R} (Refining.refines)" #[q ++ `R]
      else if paramOk then .proved s!"{q ++ `R} (Refining.refines, for every argument)" #[q ++ `R]
      else if env.contains (q ++ `R) then
        .internalError s!"`{q ++ `R}` is not a `Refining` bundle of `{l}`"
      else match findIn noEvidenceExt env l with
        | some why => classifyReason why
        | none =>
          if prog.isNone then .unsupported "a definition with parameters has no bundle `R`"
          else if (findIn monoExt env l).isSome then
            .unsupported "monotone, but takes no supply, so no bundle"
          else .unsupported "no evidence recorded"
  -- A generated `q.good` counts only if it states the fixed capability (as for bundles).
  let generatedGood ← match prog with
    | some P =>
      if env.contains (q ++ `good) then
        try
          let stmt ← statementOf .good P
          isDefEq (← inferType (mkConst (q ++ `good))) stmt
        catch _ => pure false
      else pure false
    | none => pure false
  let good : Outcome := match registered .good with
    | some o => o
    | none =>
      if generatedGood then .proved s!"{q ++ `good} (generated)" #[q ++ `good]
      else if paramGood then
        .proved s!"{q ++ `R ++ `good} (generated, for every argument)" #[q ++ `R ++ `good]
      -- The bundle's own reason first, else the lifted function's (Codex on PR 50).
      else match (if paramOk then findIn noGoodExt env (q ++ `R) else none) <|>
          findIn noGoodExt env l with
        | some why => classifyReason why
        | none =>
          if prog.isNone then .unsupported "a definition with parameters has no goodness of its bundle"
          else .unsupported "no goodness recorded"
  -- The lifted result type: the type of each run, with or without parameters.
  let resTy? ← match prog with
    | some P => some <$> (whnf =<< inferType (mkApp2 P (mkConst ``Nat.zero) (mkConst ``KicsLean.Supply.root)))
    | none =>
      if paramOk then forallTelescopeReducing (← inferType (mkConst l)) fun _ r => some <$> whnf r
      else pure none
  let lawful ← match resTy? with
    | some ty => do
      -- A type without an approximation order has no lawful probe either; building the
      -- class application would fail on the missing instance (Codex on PR 45).
      try pure (← synthInstance? (← mkAppOptM ``KicsLean.LawfulProbe #[some ty, none, none])).isSome
      catch _ => pure false
    | none => pure false
  let exact : Outcome :=
    if iter.isProved && good.isProved then
      if lawful then
        .proved s!"KicsLean.Capability.exact_of (iterates, good){if paramOk then ", for every argument" else ""}"
        (iter.evidence ++ good.evidence ++ #[``KicsLean.Capability.exact_of])
      else .unsupported "the lifted type has no lawful probe"
    else .unsupported "needs `iterates` and `good`"
  let source : Outcome := match registered .source with
    | some o => o
    | none => .unsupported "no paired source theorem (step S2's bridge)"
  return [(.iterates, iter), (.good, good), (.exact, exact), (.source, source)]

/-- `#logic_capabilities q`: what is proved about the logic definition `q`, what is not and why,
the functions it calls rigidly and its axioms (TASK-E1, E1.0). -/
elab "#logic_capabilities " id:ident : command => do
  let l ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))
  let q := l.getPrefix
  let rows ← liftTermElabM <| capabilities q
  let env ← getEnv
  let target := if env.contains (q ++ `R) then q ++ `R else l
  let tail ← runAudit do
    let comp ← runComp l
    let axs ← runAxioms (axiomsOf env target)
    let rigid := if comp.rigid.isEmpty then "none" else ", ".intercalate (comp.rigid.toList.map toString)
    let compAx := if comp.axioms.isEmpty then "none"
      else ", ".intercalate (comp.axioms.toList.map (toString ·.1))
    return s!"\n  rigid callees: {rigid}\n  axioms of {target}: {(Profile.ofAxioms axs).name}; computational: {compAx}"
  -- Each proved capability with the axioms of the declarations its proof consists of.
  let lines ← runAudit <| rows.mapM fun (c, o) => do
    if o.isProved then
      let mut axs : Array Name := #[]
      for ev in o.evidence do axs := unionNames axs (← runAxioms (axiomsOf env ev))
      return s!"\n  {c.name}: {o.render}; axioms: {(Profile.ofAxioms axs).name}"
    else return s!"\n  {c.name}: {o.render}"
  logInfo m!"{q}:{String.join lines}{tail}"

/-- `#logic_outcomes q`: the kind of each capability's outcome, on one line, for pinning where
the message can vary between runs, such as the point at which a heartbeat limit stops (K3). -/
elab "#logic_outcomes " id:ident : command => do
  let l ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))
  let q := l.getPrefix
  let rows ← liftTermElabM <| capabilities q
  logInfo m!"{q}: {", ".intercalate (rows.map fun (c, o) => s!"{c.name} {o.kind}")}"

end Cleap.Meta
