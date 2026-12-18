import Cleap.Meta.Goodness
import Cleap.Meta.Typing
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
  else unsupported. Since step S3 (doc/TASK-S3.md, G1) the statement is fixed in full; since
  step N2 it is about answers over valuations well-typed in `q.ctx`, the generated typing context (a
  query without one cannot state it). The
  source term is `source% q`, the term the reader extracts from `q`'s declaration, and the
  encoding is `Faithful.enc` of the registered faithful encoding of `q`'s result type, whose
  constructors are checked (`checkFaithfulCtors`, G2). A theorem about another term or
  encoding registers as `paired` instead (G3), which is not a capability row: it is printed
  under the `source` row with its term and encoding.
* `sourceRaw` (`Cleap.Bridge.SourceLevelRaw`, step N2): the same fixed term and encoding over
  raw answers (all coherent valuations), for a query without a generated typing context. A row
  only when registered.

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
  /-- The raw claim (step N2, Tim's decision): the fixed statement of `source` over raw
  answers (`Cleap.Bridge.SourceLevelRaw`), for a query without a generated typing context. A row
  of its own, shown only when registered. -/
  | sourceRaw
  /-- A pairing with a supplied specification: `SourceLevelRaw e enc P` for any `e` and `enc`
  (step S3, G3), over raw answers. Not a capability of `q`'s source; registered and printed apart. -/
  | paired
  deriving BEq, Inhabited, Repr

namespace Capability

def all : List Capability := [.iterates, .good, .exact, .source, .sourceRaw, .paired]

def name : Capability → String
  | .iterates => "iterates"
  | .good => "good"
  | .exact => "exact"
  | .source => "source"
  | .sourceRaw => "sourceRaw"
  | .paired => "paired"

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

/-- The declared constructors of the inductive type `β`, in declaration order. -/
def declaredCtors (β : Expr) : MetaM (List Name) := do
  let β ← whnf β
  let .const n _ := β.getAppFn | throwError "logic: {β} is not an inductive type"
  let some (.inductInfo info) := (← getEnv).find? n | throwError "logic: {β} is not an inductive type"
  return info.ctors

/-- **G2, the constructor check.** The faithful encoding `inst : Faithful β a` lists `β`'s
constructors as the reader `source%` reads them: for `bit`, the two constants in declaration
order (the reader reads constructor 0 as `zero`); for `nat`, the constructor without fields,
then the one with a field. Law 4 (`Preserves`, kernel-checked in the instance) is stated
relative to that list, so together they say that `enc` preserves `β`'s own constructors. -/
def checkFaithfulCtors (β a inst : Expr) : MetaM Unit := do
  let cs ← whnf (mkApp3 (mkConst `Cleap.Bridge.Faithful.ctors) β a inst)
  unless cs.isAppOfArity ``Prod.mk 4 do
    throwError "logic: the faithful encoding{indentExpr inst}\nhas no constructor list of a connected source type"
  let listed := #[cs.appFn!.appArg!, cs.appArg!]
  let decl ← declaredCtors β
  let ta ← whnf a
  let expected : Array Name ← match decl with
    | [c₀, c₁] =>
      let n₀ := (← getConstInfoCtor c₀).numFields
      let n₁ := (← getConstInfoCtor c₁).numFields
      if ta.isConstOf `Cleap.Source.Ty.bit && n₀ == 0 && n₁ == 0 then pure #[c₀, c₁]
      else if ta.isConstOf `Cleap.Source.Ty.nat && n₀ == 0 && n₁ == 1 then pure #[c₀, c₁]
      else if ta.isConstOf `Cleap.Source.Ty.nat && n₁ == 0 && n₀ == 1 then pure #[c₁, c₀]
      else throwError "logic: {β} does not have the constructors of the source type{indentExpr a}"
    | _ => throwError "logic: {β} does not have the constructors of the source type{indentExpr a}"
  for (e, c) in listed.zip expected do
    unless ← isDefEq e (mkConst c ((← getConstInfo c).levelParams.map fun _ => levelZero)) do
      throwError "logic: the faithful encoding{indentExpr inst}\nlists{indentExpr e}\nwhere the reader reads `{c}`: its constructors must be {", ".intercalate (expected.toList.map toString)} in this order (doc/TASK-S3.md, G2)"

/-- The registered faithful encoding of `β`: the instance of `Cleap.Bridge.Faithful β a`, its
source type `a`, and its constructors checked (G2). -/
def faithfulOf (β : Expr) : MetaM (Expr × Expr) := do
  unless (← getEnv).contains `Cleap.Bridge.Faithful do
    throwError "logic: the capability `source` needs `Cleap.Bridge.Faithful` (import the bridge)"
  let a ← mkFreshExprMVar (mkConst `Cleap.Source.Ty)
  let cls := mkApp2 (mkConst `Cleap.Bridge.Faithful) β a
  let some inst ← synthInstance? cls
    | throwError "logic: the result type{indentExpr β}\nhas no faithful encoding (`Cleap.Bridge.Faithful`, doc/TASK-S3.md G2)"
  let a ← instantiateMVars a
  checkFaithfulCtors β a inst
  return (inst, a)

/-- The constants of an instantiated instance term, arguments included, without repeats (R4 of
doc/TASK-B1.md): the declaration of an instance function can't tell which arguments a use
supplied. An instance with an unassigned variable is refused: its dependencies are not known. -/
def instanceConsts (what : String) (i : Expr) : MetaM (Array Name) := do
  let i ← instantiateMVars i
  if i.hasMVar then
    throwError "logic: the {what} is not fully determined:{indentExpr i}\nso its dependencies are not known"
  let mut acc : Array Name := #[]
  for c in i.getUsedConstants do
    unless acc.contains c do acc := acc.push c
  return acc

/-- One read of the source term of `q`, with the constants of the instances the reader chose
(`sourceReaderHook`). Refused when no reader is loaded, and when the read fails, with its
cause. -/
def readSourceOf (q : Name) : MetaM (Expr × Array Name) := do
  let some read ← sourceReaderHook.get
    | throwError "logic: no source reader is loaded (import `Cleap.Bridge.Extract`), so the source term of `{q}` and the instances it uses can't be read"
  read q

/-- Why a joint reading is joint, as a message may say it (M2 of doc/TASK-B2.md). The reading is a
conservative classification of the generated group (`Cleap.Meta.readingOf`): `via` mentions
`KicsLean.linAtom`, which the atom may never reach, or is a callee whose reading is joint or was
never recorded. So a message says that the query *may* post an atom through `via`, never that it
does, and names a callee without a record as such. -/
def viaText (env : Environment) (via : Name) : String :=
  let direct := match (env.find? via).bind (·.value?) with
    | some v => v.getUsedConstants.contains `KicsLean.linAtom
    | none => false
  if direct then s!"`{via}` may post an atom"
  else match findIn readingExt env via.getPrefix with
    | some (.joint _) => s!"`{via}` may post an atom: its reading is joint"
    | some .binding => s!"`{via}` may post an atom"
    | none => s!"`{via}` may post an atom: it is a callee with no recorded reading"

/-- The end of a message that refuses `source` for want of evidence (M1 of doc/TASK-B2.md): the
raw claim `sourceRaw` is a fallback only for a binding query. For a joint query the binding
reading cuts at atoms, and a cut is not a failure, so there is no raw fallback. -/
def fallbackText (env : Environment) : Option Name → String
  | none => "; the raw claim is `sourceRaw`"
  | some via => s!"; the reading is joint ({viaText env via}), and the binding reading cuts at atoms, so there is no raw fallback: `source` is stated jointly (`Cleap.Bridge.SourceLevelA`) once the evidence exists"

/-- The refusal of a claim stated as the query's own reading when no reading is recorded (M3 of
doc/TASK-B2.md). -/
def noReadingMsg (q : Name) (c : String) : MessageData :=
  m!"logic: `{q}` has no recorded reading (the lifter records one for every query it lifts), so `{c}`, a claim stated as the query's own reading, cannot be stated for it (M3 of doc/TASK-B2.md); a pairing with a supplied specification registers as `paired`"

/-- The fixed statement of a capability for the program `P` of the query `q` (K1), with the
evidence collected while building it (R4 of doc/TASK-B1.md): for `source` and `sourceRaw`, the
constants of the whole `Faithful` instance and of the instances the reader chose, from the same
read that gives the statement its term. `exact` is derived, never registered. -/
def statementOf (c : Capability) (q : Name) (P : Expr) : MetaM (Expr × Array Name) := do
  match c with
  | .iterates => return (← mkAppM ``KicsLean.Capability.Iterates #[P], #[])
  | .good => return (← mkAppM ``KicsLean.Capability.GoodAtEveryFuel #[P], #[])
  | .source | .sourceRaw | .paired =>
    let mut ev : Array Name := #[]
    -- R5 of doc/TASK-B1.md: the reading is the query's. A query whose program can post an atom
    -- is stated jointly; the binding statements (`source` binding, `sourceRaw`) cut at the atom,
    -- and a cut is not a failure.
    -- B2.2 (M3 of doc/TASK-B2.md): a claim stated as the query's own reading needs a recorded
    -- reading. A missing one is never taken for binding. `paired`, whose statement is read off
    -- the theorem, needs none.
    let reading? := findIn readingExt (← getEnv) q
    if c != .paired && reading?.isNone then throwError (noReadingMsg q c.name)
    let joint? := match reading? with
      | some (.joint via) => some via
      | _ => none
    let fallback := fallbackText (← getEnv) joint?
    if c == .sourceRaw then
      if let some via := joint? then
        throwError "logic: `{q}`'s reading is joint ({viaText (← getEnv) via}); the raw binding claim `sourceRaw` cuts at atoms, and a cut is not a failure; state `source` jointly (`Cleap.Bridge.SourceLevelA`)"
    let kn := if c == .source then
        (if joint?.isSome then `Cleap.Bridge.SourceLevelA else `Cleap.Bridge.SourceLevel)
      else `Cleap.Bridge.SourceLevelRaw
    unless (← getEnv).contains kn do
      throwError "logic: the capability `{c.name}` needs `{kn}` (import the bridge)"
    let k := Lean.mkConst kn
    -- source: xs = [α, β, Semantics α β, a, S, e, enc, P]; the others: the same without S.
    let (xs, _, _) ← forallMetaTelescope (← inferType k)
    unless ← isDefEq xs.back! P do
      throwError "logic: the program{indentExpr P}\nis not a program of a type with a semantics"
    -- The position of the term: after the context for `source`.
    let o := if c == .source then 1 else 0
    if c == .source then
      -- Step N2: the context is the generated one.
      -- R2 of doc/TASK-B1.md: the lifter's record says the context is generated; a declaration
      -- that only has the name `q.ctx` is not taken for it.
      let ctx := q ++ `ctx
      match (ctxOriginExt.getState (← getEnv)).find? q with
      | some .generated => pure ()
      | some (.declined why) =>
        throwError "logic: `{q}` has no generated typing context: the lifter declined to emit one ({why}), so `source` (answers over well-typed valuations, step N2) cannot be stated for it{fallback}"
      | none =>
        throwError "logic: `{q}` has no generated typing context: the lifter recorded none for it, so `source` (answers over well-typed valuations, step N2) cannot be stated for it{fallback}"
      unless (← getEnv).contains ctx do
        throwError "logic: internal error, the lifter recorded a typing context for `{q}` but `{ctx}` is missing"
      unless ← isDefEq xs[4]! (mkConst ctx) do
        throwError "logic: internal error, cannot fix the typing context"
      -- D39 (step N2d; Tim's decision of 17 December): the program needs typedness evidence,
      -- `q.typed` with the fixed statement, whoever proved it.
      let typed := q ++ `typed
      let why ← match ← typingSource (q ++ `L) with
        | .absent why => pure why
        | .wrongStatement t => pure s!"`{t}` is not the fixed statement"
        | _ => pure "no typing proof"
      let refuse : MetaM Unit := throwError "logic: `{q}` has no typing evidence `{typed}` (D39: `source` needs evidence that the program uses its typing context; `#logic_typing {q}`: {why}){fallback}"
      match (← getEnv).find? typed with
      | none => refuse
      | some ci =>
        let want ← withLocalDeclD `n (mkConst ``Nat) fun n => do
          mkForallFVars #[n] (← mkAppOptM ``KicsLean.TermTyping.Typed
            #[none, none, none, none, none, none, mkConst ctx,
              (mkApp2 P n (mkConst ``KicsLean.Supply.root)).headBeta])
        unless ← isDefEq ci.type want do refuse
    if c != .paired then
      -- G1: nothing is read off the theorem. The term is the reader's, the encoding the
      -- registered one.
      -- The answer type `β` is the semantics' output (an `outParam`): synthesize it.
      let some sem ← synthInstance? (← instantiateMVars (← inferType xs[2]!))
        | throwError "logic: the program{indentExpr P}\nhas no {if kn == `Cleap.Bridge.SourceLevelA then "joint semantics" else "semantics"}"
      unless ← isDefEq xs[2]! sem do throwError "logic: internal error, cannot fix the semantics"
      let β ← instantiateMVars xs[1]!
      let (inst, a) ← faithfulOf β
      unless ← isDefEq xs[3]! a do
        throwError "logic: the faithful encoding of{indentExpr β}\nis not at the source type of the query"
      unless ← isDefEq xs[5 + o]! (mkApp3 (mkConst `Cleap.Bridge.Faithful.enc) β a inst) do
        throwError "logic: internal error, cannot fix the encoding"
      -- R4: the whole instance, arguments included: registration attests its laws.
      ev := ev ++ (← instanceConsts "faithful encoding's instance" inst)
      -- The term and the reader's instances come from one read; a failed read refuses.
      let (e, choices) ← readSourceOf q
      unless ← isDefEq xs[4 + o]! e do
        throwError "logic: the source term of `{q}` is not at the source type of its encoding"
      for n in choices do
        unless ev.contains n do ev := ev.push n
    -- `paired`: the term and the encoding are read off the theorem (G3), over raw answers.
    return (← instantiateMVars (mkAppN k xs), ev)
  | .exact => throwError "logic: `exact` is derived from `iterates` and `good`; register those"

/-- The constants a conservation proof `hS` is built from: its head and the heads of its explicit
proof arguments that are constants (`answers_iff_raw_of_noData e1b_noData _` gives both). -/
def conservationOf (hS : Expr) : MetaM (Array Name) := do
  let some h := hS.getAppFn.consumeMData.constName? | return #[]
  let mut out : Array Name := #[h]
  let mut ty ← inferType (mkConst h ((← getConstInfo h).levelParams.map Level.param))
  for x in hS.getAppArgs do
    let ty' ← whnf ty
    let .forallE _ _ b bi := ty' | break
    if bi.isExplicit && (← isProof x) then
      if let some c := x.getAppFn.consumeMData.constName? then
        unless out.contains c do out := out.push c
    ty := b.instantiate1 x
  return out

/-- **The evidence of a registration** (R4 of doc/TASK-B1.md): the theorem, then what building
the statement collected (`fromStatement`: the `Faithful` instance and the reader's instances),
then for `source` the typing proof `q.typed` and, when the proof is `SourceLevel.of_raw hS h`,
the conservation theorem. -/
def evidenceOf (thm q : Name) (c : Capability) (fromStatement : Array Name) :
    MetaM (Array Name) := do
  let mut ev : Array Name := #[thm]
  let push (ev : Array Name) (n : Name) : Array Name := if ev.contains n then ev else ev.push n
  for n in fromStatement do ev := push ev n
  if c == .source then
    ev := push ev (q ++ `typed)
    if let some v := ((← getEnv).find? thm).bind (·.value?) then
      let v := v.consumeMData
      if v.isAppOfArity `Cleap.Bridge.SourceLevel.of_raw 10 then
        for n in ← conservationOf v.getAppArgs[8]! do ev := push ev n
  return ev

/-- Checks that `thm` proves the capability `c` of `q`, and registers it (K2). -/
def registerCapability (thm q : Name) (c : Capability) : MetaM Unit := do
  let some P ← programOf q
    | throwError "logic: `{q}` has parameters, so it has no program to state `{c.name}` of"
  let (stmt, fromStatement) ← statementOf c q P
  let ty ← inferType (mkConst thm ((← getConstInfo thm).levelParams.map Level.param))
  if c == .source then
    if let some (.joint via) := findIn readingExt (← getEnv) q then
      if (← whnfR ty).consumeMData.isAppOf `Cleap.Bridge.SourceLevel || ty.consumeMData.isAppOf `Cleap.Bridge.SourceLevel then
        throwError "logic: `{q}`'s reading is joint ({viaText (← getEnv) via}); `{thm}` is a binding statement, which cuts at the atom, and a cut is not a failure; state `Cleap.Bridge.SourceLevelA` (R5 of doc/TASK-B1.md)"
  unless ← isDefEq ty stmt do
    if c == .sourceRaw then
      throwError "logic: `{thm}` does not state the capability `sourceRaw` of `{q}`: the statement is fixed, with the term `source% {q}` and the registered encoding, over raw answers (step N2); expected{indentExpr stmt}"
    if c == .source then
      throwError "logic: `{thm}` does not state the capability `source` of `{q}`: the statement is fixed, with the context `{q}.ctx`, the term `source% {q}` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected{indentExpr stmt}\nA theorem about another term or encoding registers as `paired`; an equivalence with `source% {q}` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`)."
    throwError "logic: `{thm}` does not state the capability `{c.name}` of `{q}`; expected{indentExpr stmt}"
  let ev ← evidenceOf thm q c fromStatement
  modifyEnv fun env => capabilityExt.addEntry env (c.key q, thm)
  modifyEnv fun env => registrationExt.addEntry env (c.key q, { statement := stmt, evidence := ev })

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
      | throwError "logic: unknown capability `{cId.getId}` (iterates, good, source or paired)"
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
  -- A registration without its stored record is an internal error, never the theorem alone.
  let registered (c : Capability) : Option Outcome :=
    (findIn capabilityExt env (c.key q)).map fun t =>
      match findIn registrationExt env (c.key q) with
      | some r => .proved s!"{t} (registered)" r.evidence
      | none => .internalError s!"{t} is registered, but its evidence record is missing"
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
          let (stmt, _) ← statementOf .good q P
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
    | none =>
      if (findIn readingExt env q).isNone then
        .unsupported "no recorded reading, so no claim stated as the query's own (M3 of doc/TASK-B2.md)"
      else .unsupported "no paired source theorem (step S2's bridge)"
  -- The raw claim is a row only when registered (step N2).
  let raw := match registered .sourceRaw with
    | some o => [(Capability.sourceRaw, o)]
    | none => []
  return [(.iterates, iter), (.good, good), (.exact, exact), (.source, source)] ++ raw

/-- The pairing of `q` with a supplied specification (step S3, G3), if one is registered: the
theorem, and the term and encoding it is about. -/
def pairedOf (q : Name) : MetaM (Option (Name × Expr × Expr)) := do
  let some thm := findIn capabilityExt (← getEnv) (Capability.paired.key q) | return none
  let ty ← whnfR (← instantiateMVars (← inferType (mkConst thm)))
  let ty := ty.consumeMData
  unless ty.isAppOfArity `Cleap.Bridge.SourceLevelRaw 7 do return some (thm, ty, ty)
  let args := ty.getAppArgs
  return some (thm, args[4]!, args[5]!)

/-- The reading of `q` as the reports print it (R5 of doc/TASK-B1.md). -/
def readingText (env : Environment) (q : Name) : String :=
  match findIn readingExt env q with
  | some .binding => "binding"
  | some (.joint via) => s!"joint ({viaText env via})"
  | none => "none recorded"

/-- `#logic_capabilities q`: what is proved about the logic definition `q`, what is not and why,
the functions it calls rigidly and its axioms (TASK-E1, E1.0). A pairing with a supplied
specification (step S3, G3) is printed under the `source` row, with its term and encoding. -/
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
    return s!"\n  reading: {readingText env q}\n  rigid callees: {rigid}\n  axioms of {target}: {(Profile.ofAxioms axs).name}; computational: {compAx}"
  -- Each proved capability with the axioms of the declarations its proof consists of.
  let lines ← runAudit <| rows.mapM fun (c, o) => do
    if o.isProved then
      let mut axs : Array Name := #[]
      for ev in o.evidence do axs := unionNames axs (← runAxioms (axiomsOf env ev))
      return s!"\n  {c.name}: {o.render}; axioms: {(Profile.ofAxioms axs).name}"
    else return s!"\n  {c.name}: {o.render}"
  let paired ← liftTermElabM do
    match ← pairedOf q with
    | none => return m!""
    | some (thm, e, enc) =>
      return m!"\n  paired with a supplied specification: {thm} (registered), not `source`; term: {e}; encoding: {enc}"
  logInfo m!"{q}:{String.join lines}{paired}{tail}"

/-- `#logic_encoding β`: the registered faithful encoding of the result type `β`, after the
constructor check (step S3, G2); an error if there is none or the check fails. -/
elab "#logic_encoding " t:term : command => liftTermElabM do
  let β ← Term.elabType t
  let (inst, a) ← faithfulOf β
  let cs ← declaredCtors β
  logInfo m!"{β}: faithful encoding {inst} as {a}; constructors {", ".intercalate (cs.map toString)} read by the reader as the source constructors"

/-- `#logic_outcomes q`: the kind of each capability's outcome, on one line, for pinning where
the message can vary between runs, such as the point at which a heartbeat limit stops (K3). -/
elab "#logic_outcomes " id:ident : command => do
  let l ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))
  let q := l.getPrefix
  let rows ← liftTermElabM <| capabilities q
  logInfo m!"{q}: {", ".intercalate (rows.map fun (c, o) => s!"{c.name} {o.kind}")}"

/-- `#logic_record q`: the record of the query `q` (R1 of doc/TASK-B1.md): its program, the origin
of its typing context, and for each registered capability its theorem, its evidence and the
axiom profile of the evidence taken together (R4). The statement each theorem was checked against
is stored with its evidence (`registrationExt`); a registration without that record is shown as
incomplete, with no profile. -/
elab "#logic_record " id:ident : command => do
  let l ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))
  let q := l.getPrefix
  let env ← getEnv
  let origin := match findIn ctxOriginExt env q with
    | some .generated => s!"generated ({q ++ `ctx})"
    | some (.declined why) => s!"none: the lifter declined ({why})"
    | none => "none recorded"
  let caps := [Capability.iterates, .good, .source, .sourceRaw, .paired]
  let lines ← runAudit <| caps.filterMapM fun c => do
    let some thm := findIn capabilityExt env (c.key q) | return none
    let some r := findIn registrationExt env (c.key q)
      | return some s!"\n  {c.name}: {thm}; evidence: missing (incomplete record); no profile"
    let ev := r.evidence
    let mut axs : Array Name := #[]
    for e in ev do axs := unionNames axs (← runAxioms (axiomsOf env e))
    -- A pairing with a supplied specification is labelled as such (M3 of doc/TASK-B2.md).
    let label := if c == .paired then "paired (a supplied specification, not the query's reading)" else c.name
    return some s!"\n  {label}: {thm}; evidence: {ev.toList}; axioms: {(Profile.ofAxioms axs).name}"
  logInfo m!"{q}: program {l}; typing context: {origin}; reading: {readingText env q}{String.join lines}"

end Cleap.Meta
