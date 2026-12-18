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
  /-- **Certification** (step B3, D41, N1): `Cleap.Bridge.Certified q.ctx P`, every displayed
  witness sound at every schedule. -/
  | certified
  /-- **Coverage** (step B3, D41, N2–N4): `Cleap.Bridge.Covered` or `CoveredOn` at the stated
  schedule, of the reader's specification or of a supplied one of several values. Its statement is
  partly read off the theorem (`registerSpecClaim`). -/
  | covered
  /-- **Source soundness** (step B4, Z1, Z2): `Cleap.Bridge.SourceSound`, every candidate of every
  round of every schedule represents only observations of the specification. Its specification is
  read off the theorem as coverage's is (`registerSpecClaim`). -/
  | sound
  deriving BEq, Inhabited, Repr

namespace Capability

def all : List Capability :=
  [.iterates, .good, .exact, .source, .sourceRaw, .paired, .certified, .covered, .sound]

def name : Capability → String
  | .iterates => "iterates"
  | .good => "good"
  | .exact => "exact"
  | .source => "source"
  | .sourceRaw => "sourceRaw"
  | .paired => "paired"
  | .certified => "certified"
  | .covered => "covered"
  | .sound => "sound"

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

/-! ### Claim slots (step B5, Y6)

Each key of `capabilityExt` is a **slot**: one capability of one query, or one fact of its supplied
view. Until several slots per capability exist (a reader claim beside joint claims, each indexed by
a named specification and view), the single default slot follows the rules of Y6: a second
registration is refused unless it says which theorem it replaces, and two imported modules that
fill one slot, neither replacing the other, are diagnosed at the first command that reads the slot
(Lean merges imported entries without a hook that could report, so the diagnosis can't be at the
import itself). The diagnostic lists the registrations sorted by name, so it doesn't depend on the
order of the imports. -/

/-- Theorems replaced in their slot (Y6): `key ++ old ↦ new`, keyed by the slot and the theorem
together (Codex on PR 158), so that a theorem replaced in one slot still counts in every other slot
it fills. -/
initialize replacedExt : MapExt Name ← registerMapExt `Cleap.Meta.replacedExt

/-- The key of a replacement: the slot and the replaced theorem. -/
def replacedKey (key old : Name) : Name := key ++ old

/-- The key of a registration's records (its statement and evidence, its claim record): the slot
and the theorem, so that the record read is the one of the registration that survives. -/
def recordKey (key thm : Name) : Name := key ++ thm

/-- **The registration in the slot `key`** (Y6; Codex on PR 158): the one no other replaced, read
off every module's own entries. Lean's merge of imported entries keeps the last one in import
order, which can be a replaced theorem; this can't. With more than one survivor the slot is in
conflict, which every reader refuses first (`checkSlots`); the merged entry is returned then. -/
def slotFind (env : Environment) (key : Name) : Option Name := Id.run do
  let mut live : Array Name := #[]
  for h : i in [:env.header.moduleNames.size] do
    for (k, t) in capabilityExt.getModuleEntries env i do
      if k == key && !(live.contains t) && (findIn replacedExt env (replacedKey key t)).isNone then
        live := live.push t
  for (k, t) in capabilityExt.getEntries env do
    if k == key && !(live.contains t) && (findIn replacedExt env (replacedKey key t)).isNone then
      live := live.push t
  if h : live.size = 1 then some live[0] else findIn capabilityExt env key

/-- The record of the registration in the slot `key`. -/
def recordIn {α : Type} [Inhabited α] (ext : MapExt α) (env : Environment) (key : Name) :
    Option α :=
  (slotFind env key).bind fun t => findIn ext env (recordKey key t)

/-- Every registration in the slot `key`, from the imported modules and this one, with its module,
without repeats, sorted by the theorem's name. -/
def slotEntries (key : Name) : MetaM (Array (Name × Name)) := do
  let env ← getEnv
  let mut out : Array (Name × Name) := #[]
  for h : i in [:env.header.moduleNames.size] do
    for (k, t) in capabilityExt.getModuleEntries env i do
      if k == key && !(out.any (·.1 == t)) then out := out.push (t, env.header.moduleNames[i])
  for (k, t) in capabilityExt.getEntries env do
    if k == key && !(out.any (·.1 == t)) then out := out.push (t, env.mainModule)
  return out.qsort fun a b => a.1.toString < b.1.toString

/-- The slots of a query: its capabilities, and the laws and facts of its supplied view. -/
def slotKeys (q : Name) : List (String × Name) :=
  (Capability.all.map fun c => (c.name, c.key q)) ++
    [("view laws", q ++ `viewLaws), ("converse", q ++ `viewLossless),
     ("view domain", q ++ `viewDomain), ("specification fact", q ++ `specFact),
     ("strict loss", q ++ `viewLoss)]

/-- **The conflict in a slot** (Y6): more than one registration that no other replaced. -/
def slotConflict? (q : Name) (slot : String) (key : Name) : MetaM (Option MessageData) := do
  let env ← getEnv
  let entries ← slotEntries key
  let live := entries.filter fun (t, _) => (findIn replacedExt env (replacedKey key t)).isNone
  -- Every registration replaced: a cycle, which only independent imports can form (Codex on
  -- PR 158), since a module can't bring back a theorem it replaced.
  if live.isEmpty && !entries.isEmpty then
    let items := ", ".intercalate (entries.toList.map fun (t, m) => s!"`{t}` (module `{m}`)")
    return some m!"logic: every registration in the slot `{slot}` of `{q}` was replaced by another, so none is current: {items}; imported modules replaced each other's registrations (Y6 of doc/TASK-B5.md)"
  if live.size ≤ 1 then return none
  let items := ", ".intercalate (live.toList.map fun (t, m) => s!"`{t}` (module `{m}`)")
  return some m!"logic: the slot `{slot}` of `{q}` is filled by {live.size} registrations, none of which replaces the others: {items}; imported modules that fill one slot are diagnosed at the first command that reads it (Y6 of doc/TASK-B5.md)"

/-- Refuses to read the slots of `q` while any of them is in conflict (Y6). -/
def checkSlots (q : Name) : MetaM Unit := do
  for (slot, key) in slotKeys q do
    if let some msg ← slotConflict? q slot key then throwError msg

/-- **Claims the slot `key` for `thm`** (Y6): refused if the slot is in conflict, if it is filled
and `thm` doesn't say what it replaces, or if it names another theorem than the one there. -/
def claimSlot (q : Name) (slot : String) (key thm : Name) (replaces? : Option Name) :
    MetaM Unit := do
  if let some msg ← slotConflict? q slot key then throwError msg
  match slotFind (← getEnv) key, replaces? with
  | none, none => pure ()
  | none, some r =>
    throwError "logic: `{thm}` says it replaces `{r}`, but the slot `{slot}` of `{q}` is empty"
  | some old, none =>
    throwError "logic: the slot `{slot}` of `{q}` is already filled by `{old}`; a second registration must say which it replaces (`replaces {old}`, Y6 of doc/TASK-B5.md)"
  | some old, some r =>
    unless old == r do
      throwError "logic: `{thm}` says it replaces `{r}`, but the slot `{slot}` of `{q}` is filled by `{old}`"
    if thm == old then
      throwError "logic: `{thm}` is already the registration in the slot `{slot}` of `{q}`; it can't replace itself"
    -- A replaced theorem doesn't return (Codex on PR 158): with replacement entries for both, the
    -- active registration would be hidden from the conflict check.
    if (findIn replacedExt (← getEnv) (replacedKey key thm)).isSome then
      throwError "logic: `{thm}` was replaced in the slot `{slot}` of `{q}`, so it can't return to it; register an equal theorem under another name (Y6 of doc/TASK-B5.md)"
    modifyEnv fun env => replacedExt.addEntry env (replacedKey key old, thm)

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

/-- The program-based construction of the expected typing statement,
`∀ n, TermTyping.Typed ctx (P n Supply.root)`: the **independent** check that the fixed statement
(`fixedTypedStmt`, read off the lift) is about the registered program (N8 of doc/TASK-B3.md). -/
def typedStmtOfProgram (ctx : Expr) (P : Expr) : MetaM Expr :=
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    mkForallFVars #[n] (← mkAppOptM ``KicsLean.TermTyping.Typed
      #[none, none, none, none, none, none, ctx,
        (mkApp2 P n (mkConst ``KicsLean.Supply.root)).headBeta])

/-- The generated typing context of `q`, required by a claim stated in it (`certified`, `covered`,
`sound`): the lifter's record says it is generated (R2 of doc/TASK-B1.md). -/
def requireCtx (stated : String) (q : Name) : MetaM Name := do
  let ctx := q ++ `ctx
  match (ctxOriginExt.getState (← getEnv)).find? q with
  | some .generated => pure ()
  | some (.declined why) =>
    throwError "logic: `{q}` has no generated typing context: the lifter declined to emit one ({why}), so {stated} cannot be stated for it"
  | none =>
    throwError "logic: `{q}` has no generated typing context: the lifter recorded none for it, so {stated} cannot be stated for it"
  unless (← getEnv).contains ctx do
    throwError "logic: internal error, the lifter recorded a typing context for `{q}` but `{ctx}` is missing"
  return ctx

/-- The generated typing context of `q` and its typing evidence, required by a claim stated in
that context (`source`, step N2 and D39; `certified`, step B3). `claim` names the claim and
`stated` says what it is about, for the messages; `fallback` ends a refusal. Registration accepts
exactly when the diagnostic (`typingSource`, `#logic_typing`) reports a generated proof or a hand
proof of the fixed statement (W7 of doc/TASK-B3.md), and checks independently that the statement
is about the program `P`. Returns the context's name. -/
def requireTypedCtx (claim stated : String) (q : Name) (P : Expr) (fallback : String) :
    MetaM (Name × Name) := do
  -- R2 of doc/TASK-B1.md: the lifter's record says the context is generated; a declaration
  -- that only has the name `q.ctx` is not taken for it.
  let ctx := q ++ `ctx
  match (ctxOriginExt.getState (← getEnv)).find? q with
  | some .generated => pure ()
  | some (.declined why) =>
    throwError "logic: `{q}` has no generated typing context: the lifter declined to emit one ({why}), so {stated} cannot be stated for it{fallback}"
  | none =>
    throwError "logic: `{q}` has no generated typing context: the lifter recorded none for it, so {stated} cannot be stated for it{fallback}"
  unless (← getEnv).contains ctx do
    throwError "logic: internal error, the lifter recorded a typing context for `{q}` but `{ctx}` is missing"
  -- D39 (step N2d; Tim's decision of 17 December): the program needs typedness evidence,
  -- `q.typed` with the fixed statement, whoever proved it.
  let typed := q ++ `typed
  let src ← typingSource (q ++ `L)
  let why := match src with
    | .absent why => why
    | .wrongStatement t => s!"`{t}` is not the fixed statement"
    | _ => "no typing proof"
  let refuse {γ : Type} : MetaM γ := throwError "logic: `{q}` has no typing evidence `{typed}` (D39: {claim} needs evidence that the program uses its typing context; `#logic_typing {q}`: {why}){fallback}"
  match src with
  | .generated t | .byHand t =>
    match (← getEnv).find? t with
    | none => refuse
    | some ci =>
      -- The one constructor (N8): the diagnostic's statement.
      unless ← isDefEq ci.type (← fixedTypedStmt (q ++ `L) ctx) do refuse
      -- The independent check against the registered program.
      unless ← isDefEq ci.type (← typedStmtOfProgram (mkConst ctx) P) do
        throwError "logic: internal error, the fixed typing statement of `{q}` is not about its program{indentExpr P}"
      return (ctx, t)
  | _ => refuse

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
      let (ctx, _) ← requireTypedCtx "`source`" "`source` (answers over well-typed valuations, step N2)" q P fallback
      unless ← isDefEq xs[4]! (mkConst ctx) do
        throwError "logic: internal error, cannot fix the typing context"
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
  | .certified =>
    unless (← getEnv).contains `Cleap.Bridge.Certified do
      throwError "logic: the capability `certified` needs `Cleap.Bridge.Certified` (import the bridge)"
    -- Step B4, Z10: stated in the generated context. Typing is not required: a proof of the bare
    -- statement registers as evidence of that statement, and the typed capability (the
    -- conjunction with typing) is shown apart, present or absent with the typing source's reason.
    let ctx ← requireCtx "`certified` (every witness sound under one valuation well-typed in the context, D41)" q
    let stmt ← try mkAppM `Cleap.Bridge.Certified #[mkConst ctx, P]
      catch _ => throwError "logic: `certified` cannot be stated for `{q}`: its program{indentExpr P}\nhas no search instances for its result type (a semantics, goodness, typing and branch probes)"
    return (stmt, #[])
  | .covered | .sound => throwError "logic: internal error, `{c.name}` is stated by `registerSpecClaim`"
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

/-! ## Certification and coverage (step B3, D41)

doc/TASK-B3.md B3.2. Both claims register with `@[logic_capability q certified]` and
`@[logic_capability q covered]`. Certification's statement is fixed in full (`statementOf`).
Coverage's is fixed but for what N2–N4 leave open: the specification (the reader's term with the
registered encoding, or, for an observation of several values, a supplied term and view), and the
scope (every observation, or a named finite list). Those are read off the theorem and recorded, so
the record says which. The schedule is the query's **stated schedule**: the default
`Cleap.Bridge.defaultSchedule`, or one declared with `@[logic_schedule q]`.

The evidence of each claim (N5) is the set of declarations its proof uses, walked from the
theorem: generated ones (recorded by a generator) and hand ones (theorems and instances outside
the library) apart. The walk descends through hand theorems of the theorem's own module and the
query's, and stops at the library and at generated declarations; the axiom profile covers the
whole proof either way. -/

/-- A query's stated schedule (step B3, W1): `q ↦` an `ISchedule` declaration. -/
initialize scheduleExt : MapExt Name ← registerMapExt `Cleap.Meta.scheduleExt

/-- What the record shows of a claim beyond its statement and evidence (step B3). -/
structure ClaimInfo where
  /-- Evidence a generator recorded. -/
  generated : Array Name
  /-- Evidence written by hand. -/
  byHand : Array Name
  /-- The kind of evidence (N7): an instance of a universal theorem, or a theorem about this query. -/
  kind : String
  /-- For coverage: the specification, as the record prints it. -/
  spec : String := ""
  /-- For coverage: the scope, every observation or a named list (N3). -/
  scope : String := ""
  /-- For coverage: the stated schedule. -/
  schedule : Name := .anonymous
  /-- For coverage: whether the specification was supplied (N4). -/
  supplied : Bool := false
  /-- For coverage: every observation (`Covered`), not a named list (`CoveredOn`). -/
  universal : Bool := true
  /-- For coverage (step B4, Z4): named positives (`CoveredNamed`), each entry shown to be an
  observation. -/
  positives : Bool := false
  /-- For a supplied specification (step B4, Z7): the registered laws of its view. -/
  viewLaws : Name := .anonymous
  /-- For a supplied specification: the registered converse, or none (restricting). -/
  lossless : Name := .anonymous
  deriving Inhabited

/-- The record of each registered claim (`q ++ cap ↦ info`). -/
initialize claimExt : MapExt ClaimInfo ← registerMapExt `Cleap.Meta.claimExt

/-- The stated schedule of `q`: its declaration, or the default. -/
def statedSchedule (q : Name) : MetaM Name := do
  return (findIn scheduleExt (← getEnv) q).getD `Cleap.Bridge.defaultSchedule

/-- Library modules: their declarations are neither listed nor walked as evidence. -/
def libraryRoots : List Name :=
  [`Init, `Std, `Lean, `KicsLean, `Cleap.Source, `Cleap.Prelude, `Cleap.PreludeProofs,
   `Cleap.Std, `Cleap.Meta, `Cleap.Bridge.Statement, `Cleap.Bridge.Faithful]

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

def isLibrary (env : Environment) (n : Name) : Bool :=
  let m := moduleOf env n
  libraryRoots.any (·.isPrefixOf m)

def isGeneratedDecl (env : Environment) (n : Name) : Bool :=
  (generatedProofExt.getState env).contains n || (generatedExt.getState env).contains n

/-- Generated evidence as the record lists it: generated theorems, and the query's bundle `q.R`.
The generated program, context and instances are what the statement is about, not evidence. -/
def isGeneratedEvidence (env : Environment) (q n : Name) : Bool :=
  n == q ++ `R || ((generatedProofExt.getState env).contains n && (env.find? n matches some (.thmInfo _)))

/-- **The evidence of a claim** (N5): `(by hand, generated)`. -/
def claimEvidence (thm q : Name) : MetaM (Array Name × Array Name) := do
  let env ← getEnv
  let home := #[moduleOf env thm, moduleOf env (q ++ `L)]
  let mut hand : Array Name := #[thm]
  let mut gen : Array Name := #[]
  let mut seen : NameSet := NameSet.empty.insert thm
  let mut todo : Array Name := #[thm]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    let some ci := env.find? n | continue
    let some v := ci.value? (allowOpaque := true) | continue
    for c in v.getUsedConstants ++ ci.type.getUsedConstants do
      if seen.contains c then continue
      seen := seen.insert c
      if isGeneratedDecl env c then
        if isGeneratedEvidence env q c then gen := gen.push c
        continue
      if isLibrary env c then continue
      let some cc := env.find? c | continue
      -- Auxiliary proofs and matchers of a walked declaration are part of it.
      if c.isInternal then todo := todo.push c; continue
      let isThm := cc matches .thmInfo _
      if isThm || isInstanceCore env c then hand := hand.push c
      if isThm && home.contains (moduleOf env c) then todo := todo.push c
  return (hand, gen)

/-- The kind of a claim's evidence (N7). A finite table of rounds never registers (W3). -/
def evidenceKind (thm : Name) : MetaM String := do
  let env ← getEnv
  let some v := (env.find? thm).bind (·.value?) | return "a theorem about this query"
  let v := v.consumeMData
  let some h := v.getAppFn.consumeMData.constName? | return "a theorem about this query"
  if isLibrary env h && !v.getAppArgs.isEmpty then
    -- Z9: a recognised specialisation is identified by its theorem and its explicit arguments
    -- that are constants (the evidence it is applied to).
    let ty ← inferType (mkConst h ((← getConstInfo h).levelParams.map fun _ => levelZero))
    let bis ← forallTelescopeReducing ty fun xs _ => xs.mapM fun x => return (← x.fvarId!.getDecl).binderInfo
    let mut named : Array String := #[]
    for (x, bi) in v.getAppArgs.zip bis do
      if bi.isExplicit then
        if let some c := x.getAppFn.consumeMData.constName? then
          named := named.push s!"`{c}`"
    let at_ := if named.isEmpty then "" else s!" at {", ".intercalate named.toList}"
    return s!"an instance of the universal theorem `{h}`{at_}"
  return "a theorem about this query"

/-- The reader's term of `q`, or why there is none. -/
def readerTerm? (q : Name) : MetaM (Except String (Expr × Array Name)) := do
  try return .ok (← readSourceOf q)
  catch e => return .error ((← e.toMessageData.toString).replace "\n" " ")

/-- Whether `a : Cleap.Source.Ty` is an observation of several values (a pair, N4). -/
def isSeveral (a : Expr) : MetaM Bool := do
  return (← whnf a).isAppOf `Cleap.Source.Ty.pair

/-- The messages of coverage. -/
def notCoverageMsg (thm q : Name) : MessageData :=
  m!"logic: `{thm}` does not state coverage of `{q}`: coverage is universal over late stages, for every observation of a specification (`Cleap.Bridge.Covered`), for a named finite list of observations (`Cleap.Bridge.CoveredOn`), or for named positives (`Cleap.Bridge.CoveredNamed`), at the query's stated schedule (N2, N3 of doc/TASK-B3.md; Z4 of doc/TASK-B4.md); a finite table of rounds is not coverage"

/-- `mkAppM` for the claim theorems, whose goodness hypothesis (`Simulates.Good []`, step P6)
matches a query's `good` (`GoodAtEveryFuel`, stated with `Completes.Good`) only once the instances
are known: the two goodness predicates agree by unfolding the instances. Explicit arguments that
don't unify at once are retried after the instance arguments are synthesized. -/
def mkAppLate (f : Name) (args : Array Expr) : MetaM Expr := do
  let c ← mkConstWithFreshMVarLevels f
  let (xs, bis, _) ← forallMetaTelescope (← inferType c)
  let explicit := (xs.zip bis).filter (·.2.isExplicit) |>.map (·.1)
  unless explicit.size == args.size do
    throwError "logic: internal error, `{f}` takes {explicit.size} explicit arguments, not {args.size}"
  let mut pending : Array (Expr × Expr) := #[]
  for (x, a) in explicit.zip args do
    if ← isDefEq (← inferType x) (← inferType a) then x.mvarId!.assign a
    else pending := pending.push (x, a)
  for (x, bi) in xs.zip bis do
    if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
      let some inst ← synthInstance? (← instantiateMVars (← inferType x))
        | throwError "logic: internal error, no instance{indentExpr (← inferType x)}"
      x.mvarId!.assign inst
  for (x, a) in pending do
    unless ← isDefEq (← inferType x) (← inferType a) do
      throwError "logic: `{f}` doesn't apply: the argument{indentExpr a}\nhas type{indentExpr (← inferType a)}\nbut is expected to have type{indentExpr (← instantiateMVars (← inferType x))}"
    x.mvarId!.assign a
  instantiateMVars (mkAppN c xs)

/-- The number of instance arguments of the claim statements of `Cleap.Bridge` (section
`Claims`: `NonDet`, `Normalize`, `Semantics`, `Simulates`, `TermTyping`, `BranchTerm`), after the
two types `α β`. Seven until step P6, which replaced `Agrees` and `Completes` by `Simulates`
(doc/TASK-P6.md J1). -/
def claimInsts : Nat := 6

/-- The position of the `k`-th explicit argument of a claim statement (after `α β` and the
instances). -/
def claimArg (k : Nat) : Nat := 2 + claimInsts + k

/-- The key of the registered laws of a supplied view of `q` (step B4, Z7). -/
def viewKey (q : Name) : Name := q ++ `viewLaws

/-- The key of the registered converse of a supplied view of `q` (step B4, Z7). -/
def losslessKey (q : Name) : Name := q ++ `viewLossless

/-- The arguments `(S, P, view, eSup, eRd, out)` of a `Cleap.Bridge.ViewLaws` statement. -/
def viewLawsArgs? (ty : Expr) : Option (Expr × Expr × Expr × Expr × Expr × Expr) :=
  let ty := ty.consumeMData
  -- α β [instances] a c [Faithful β a] S P view eSup eRd out
  if ty.isAppOfArity `Cleap.Bridge.ViewLaws (claimArg 9) then
    let a := ty.getAppArgs
    some (a[claimArg 3]!, a[claimArg 4]!, a[claimArg 5]!, a[claimArg 6]!, a[claimArg 7]!,
      a[claimArg 8]!)
  else none

/-- The arguments `(eSup, eRd, out)` of a `Cleap.Bridge.Lossless` statement. -/
def losslessArgs? (ty : Expr) : Option (Expr × Expr × Expr) :=
  let ty := ty.consumeMData
  if ty.isAppOfArity `Cleap.Bridge.Lossless 5 then
    let a := ty.getAppArgs
    some (a[2]!, a[3]!, a[4]!)
  else none

/-- Whether a list expression is empty, as far as `whnf` can tell. -/
def isEmptyListE (L : Expr) : MetaM Bool := do
  return (← whnfR L).isAppOf ``List.nil || (← whnf L).isAppOf ``List.nil

/-- The type of a theorem, its universe parameters as parameters. -/
def thmType (thm : Name) : MetaM Expr := do
  return (← instantiateMVars (← inferType (mkConst thm ((← getConstInfo thm).levelParams.map Level.param)))).consumeMData

/-- The keys of the facts of a supplied view (step B5, Y2, Y4). -/
def domainKey (q : Name) : Name := q ++ `viewDomain
def specFactKey (q : Name) : Name := q ++ `specFact
def lossKey (q : Name) : Name := q ++ `viewLoss

/-- **The statement of a fact of a supplied view** (Y2, Y4): for a theorem whose type is one of
`ViewDefined`, `ViewPartialAt`, `SpecInhabited`, `SpecPositives`, `SpecEmpty` or `LossAt`, its slot
and the statement rebuilt from the registered laws of `q`'s view (the context, the program, the view,
the supplied specification, the reader's term and the projection), so that only an example or a
list comes from the theorem. `none` for any other type. -/
def viewFactStatement? (thm q : Name) (P ty : Expr) : MetaM (Option (Name × String × Expr)) := do
  let ty := ty.consumeMData
  let heads := [`Cleap.Bridge.ViewDefined, `Cleap.Bridge.ViewPartialAt, `Cleap.Bridge.SpecInhabited,
    `Cleap.Bridge.SpecPositives, `Cleap.Bridge.SpecEmpty, `Cleap.Bridge.LossAt]
  let some h := heads.find? ty.isAppOf | return none
  let some laws := slotFind (← getEnv) (viewKey q)
    | throwError "logic: `{thm}` is a fact of a supplied view, but `{q}` has no registered laws of a supplied view (register `ViewLaws` first, `@[logic_view {q}]`)"
  let some (_, _, view, eSup, eRd, out) := viewLawsArgs? (← thmType laws)
    | throwError "logic: internal error, `{laws}` does not state `ViewLaws`"
  let ctx := Lean.mkConst (q ++ `ctx)
  let args := ty.getAppArgs
  let mk (n : Name) (xs : Array Expr) : MetaM Expr := do
    try mkAppM n xs catch e =>
      throwError "logic: the fact `{thm}` cannot be stated for `{q}` with its own instances: {e.toMessageData}"
  match h with
  | `Cleap.Bridge.ViewDefined =>
    return some (domainKey q, "view domain", ← mk h #[ctx, P, view])
  | `Cleap.Bridge.ViewPartialAt =>
    return some (domainKey q, "view domain", ← mk h #[ctx, P, view, args.back!])
  | `Cleap.Bridge.SpecInhabited | `Cleap.Bridge.SpecEmpty =>
    return some (specFactKey q, "specification fact", ← mk h #[eSup])
  | `Cleap.Bridge.SpecPositives =>
    if ← isEmptyListE args.back! then
      throwError "logic: `{thm}` names no observation: an empty list is no evidence that the specification is inhabited"
    return some (specFactKey q, "specification fact", ← mk h #[eSup, args.back!])
  | _ =>
    return some (lossKey q, "strict loss", ← mk h #[eSup, eRd, out, args.back!])

/-- **A replacement of the laws of a supplied view** (Y6; Codex on PR 158): the converse, the facts
of the view and the claims of the supplied specification were checked against the laws they were
registered with, so a replacement that changes the view, the supplied specification or the
projection is refused while any of them is registered. -/
def checkLawsReplacement (thm q : Name) (view eSup out : Expr) : MetaM Unit := do
  let env ← getEnv
  let some old := slotFind env (viewKey q) | return
  let some (_, _, view', eSup', _, out') := viewLawsArgs? (← thmType old)
    | throwError "logic: internal error, `{old}` does not state `ViewLaws`"
  if (← isDefEq view view') && (← isDefEq eSup eSup') && (← isDefEq out out') then return
  let mut deps : Array Name := #[]
  for key in [losslessKey q, domainKey q, specFactKey q, lossKey q] do
    if let some t := slotFind env key then deps := deps.push t
  for c in [Capability.covered, .sound] do
    if let some t := slotFind env (c.key q) then
      let args := (← thmType t).getAppArgs
      let e := if c == .covered then args[claimArg 3]! else args[claimArg 2]!
      if ← isDefEq e eSup' then deps := deps.push t
  unless deps.isEmpty do
    throwError "logic: `{thm}` replaces the laws `{old}` with another view, supplied specification or projection, but {", ".intercalate (deps.toList.map fun t => s!"`{t}`")} were checked against `{old}` and would no longer be about the registered laws; a replacement keeps the view, the supplied specification and the projection while these are registered (Y6 of doc/TASK-B5.md)"

/-- **Registers the laws of a supplied view** (step B4, Z6, Z7; `@[logic_view q]`): a theorem
`ViewLaws q.ctx P view eSup (source% q) out` about `q`'s program and its reader's term, or, once
those are registered, the converse `Lossless eSup (source% q) out` for the same specification and
projection. -/
def registerView (thm q : Name) (replaces? : Option Name := none) : MetaM Unit := do
  let ty ← thmType thm
  let some P ← programOf q
    | throwError "logic: `{q}` has parameters, so it has no program to state the laws of a view of"
  if let some (S, P', _, _, eRd, _) := viewLawsArgs? ty then
    let ctx ← requireCtx "the laws of a view" q
    unless ← isDefEq S (mkConst ctx) do
      throwError "logic: `{thm}` states the laws of a view in another typing context than `{ctx}`"
    unless ← isDefEq P' P do
      throwError "logic: `{thm}` states the laws of a view of another program than `{q}`'s{indentExpr P}"
    let (er, _) ← readSourceOf q
    unless ← isDefEq eRd er do
      throwError "logic: `{thm}` relates the supplied specification to another term than the reader's `source% {q}`{indentExpr er}"
    -- The whole statement, rebuilt with the query's own instances and its checked encoding
    -- (Codex on PR 146): only the view, the supplied specification and the projection come from
    -- the theorem, so projection is about the registered encoding.
    let some (_, _, view, eSup, _, out) := viewLawsArgs? ty | unreachable!
    let β ← instantiateMVars (ty.getAppArgs[1]!)
    let (inst, a) ← faithfulOf β
    let args : Array (Option Expr) :=
      Array.replicate (claimArg 0) none ++ #[some a, none, some inst,
        some (mkConst ctx), some P, some view, some eSup, some er, some out]
    let expected ← try mkAppOptM `Cleap.Bridge.ViewLaws args catch e =>
      throwError "logic: the laws of a view cannot be stated for `{q}` with its own instances: {e.toMessageData}"
    unless ← isDefEq ty expected do
      throwError "logic: `{thm}` states the laws of a view with other instances or another encoding than `{q}`'s program and its registered encoding; expected{indentExpr expected}"
    if replaces?.isSome then checkLawsReplacement thm q view eSup out
    claimSlot q "view laws" (viewKey q) thm replaces?
    modifyEnv fun env => capabilityExt.addEntry env (viewKey q, thm)
    return
  if let some (eSup, eRd, out) := losslessArgs? ty then
    let some laws := slotFind (← getEnv) (viewKey q)
      | throwError "logic: `{thm}` is a converse, but `{q}` has no registered laws of a supplied view to be the converse of (register `ViewLaws` first)"
    let some (_, _, _, eSup', eRd', out') := viewLawsArgs? (← thmType laws)
      | throwError "logic: internal error, `{laws}` does not state `ViewLaws`"
    unless (← isDefEq eSup eSup') && (← isDefEq eRd eRd') && (← isDefEq out out') do
      throwError "logic: `{thm}` is the converse for another specification, reader's term or projection than `{laws}`'s"
    -- The claims record the converse they were registered with (Codex on PR 146): a converse
    -- added later would leave them saying restricting, so it is refused.
    for c in [Capability.covered, .sound] do
      if (slotFind (← getEnv) (c.key q)).isSome then
        throwError "logic: `{q}` already has `{c.name}` registered of its supplied specification; register the converse `{thm}` before the claims, which record it"
    claimSlot q "converse" (losslessKey q) thm replaces?
    modifyEnv fun env => capabilityExt.addEntry env (losslessKey q, thm)
    return
  -- Step B5 (Y2, Y4): the facts of a supplied view, each checked against the registered laws and
  -- rebuilt with the query's own instances.
  if let some (key, slot, expected) ← viewFactStatement? thm q P ty then
    unless ← isDefEq ty expected do
      throwError "logic: `{thm}` states the {slot} with other instances than `{q}`'s program uses; expected{indentExpr expected}"
    claimSlot q slot key thm replaces?
    modifyEnv fun env => capabilityExt.addEntry env (key, thm)
    return
  throwError "logic: `{thm}` states neither the laws of a view (`Cleap.Bridge.ViewLaws`) nor a converse (`Cleap.Bridge.Lossless`) (Z6, Z7 of doc/TASK-B4.md), nor a fact of a supplied view (`Cleap.Bridge.ViewDefined`, `ViewPartialAt`, `SpecInhabited`, `SpecPositives`, `SpecEmpty`, `LossAt`; Y2, Y4 of doc/TASK-B5.md)"

/-- **Registers coverage or source soundness** (N2–N4 of doc/TASK-B3.md; Z2, Z4, Z7 of
doc/TASK-B4.md): checks `thm` against the statement of `q`, reads its specification and scope, and
records them with the evidence. A supplied specification needs the registered laws of its view,
whose evidence joins the claim's. -/
def registerSpecClaim (thm q : Name) (c : Capability) (replaces? : Option Name := none) :
    MetaM Unit := do
  let env ← getEnv
  let some P ← programOf q
    | throwError "logic: `{q}` has parameters, so it has no program to state `{c.name}` of"
  let needed := if c == .covered then `Cleap.Bridge.Covered else `Cleap.Bridge.SourceSound
  unless env.contains needed do
    throwError "logic: the capability `{c.name}` needs `{needed}` (import the bridge)"
  -- The context is the generated one; neither claim needs a typing proof of its own.
  let ctx ← requireCtx s!"`{c.name}`" q
  let ty ← thmType thm
  -- form: 0 every observation, 1 a named list, 2 named positives; sound: 0.
  let (form, scopeList?, args) ← if c == .covered then
      if ty.isAppOfArity `Cleap.Bridge.Covered (claimArg 6) then pure (0, none, ty.getAppArgs)
      else if ty.isAppOfArity `Cleap.Bridge.CoveredOn (claimArg 7) then
        pure (1, some ty.getAppArgs[claimArg 6]!, ty.getAppArgs.pop)
      else if ty.isAppOfArity `Cleap.Bridge.CoveredNamed (claimArg 7) then
        pure (2, some ty.getAppArgs[claimArg 6]!, ty.getAppArgs.pop)
      else throwError (notCoverageMsg thm q)
    else if ty.isAppOfArity `Cleap.Bridge.SourceSound (claimArg 5) then pure (0, none, ty.getAppArgs)
    else throwError "logic: `{thm}` does not state source soundness of `{q}` (`Cleap.Bridge.SourceSound`: every candidate of every round of every schedule represents only observations of the specification, Z2 of doc/TASK-B4.md)"
  -- covered args: α β [instances] a S sch e view P; sound: α β [instances] a S e view P.
  let a := args[claimArg 0]!
  let o := if c == .covered then 1 else 0
  let (S, e, view, P') :=
    (args[claimArg 1]!, args[claimArg 2 + o]!, args[claimArg 3 + o]!, args[claimArg 4 + o]!)
  unless ← isDefEq S (mkConst ctx) do
    throwError "logic: `{thm}` states `{c.name}` in another typing context than `{ctx}`"
  unless ← isDefEq P' P do
    throwError "logic: `{thm}` states `{c.name}` of another program than `{q}`'s{indentExpr P}"
  let sched ← statedSchedule q
  if c == .covered then
    unless ← isDefEq args[claimArg 2]! (mkConst sched) do
      throwError "logic: `{thm}` states coverage at the schedule{indentExpr args[claimArg 2]!}\nbut `{q}`'s stated schedule is `{sched}` (N2: the default `Cleap.Bridge.defaultSchedule`, or one declared with `@[logic_schedule {q}]`)"
  -- Z4: an empty list promises nothing, and is refused.
  if let some L := scopeList? then
    if ← isEmptyListE L then
      throwError "logic: `{thm}` names no observation: an empty list promises nothing, so it is refused (Z4 of doc/TASK-B4.md)"
  -- The whole statement, rebuilt with the query's own instances (Codex on PR 134): only the
  -- specification, its view and the list of observations come from the theorem.
  let expected ← match c, form, scopeList? with
    | .covered, 0, _ => mkAppM `Cleap.Bridge.Covered #[mkConst ctx, mkConst sched, e, view, P]
    | .covered, 1, some L => mkAppM `Cleap.Bridge.CoveredOn #[mkConst ctx, mkConst sched, e, view, P, L]
    | .covered, _, some L => mkAppM `Cleap.Bridge.CoveredNamed #[mkConst ctx, mkConst sched, e, view, P, L]
    | _, _, _ => mkAppM `Cleap.Bridge.SourceSound #[mkConst ctx, e, view, P]
  unless ← isDefEq ty expected do
    throwError "logic: `{thm}` states `{c.name}` with other instances than `{q}`'s program uses; expected{indentExpr expected}"
  -- The specification (N4): the reader's term and the registered encoding, else supplied for an
  -- observation of several values.
  let reader ← readerTerm? q
  -- The checked encoding's instance and the reader's instances are evidence too (R4 of
  -- doc/TASK-B1.md; Codex on PR 134): the view may unfold to the encoding without naming them.
  let scalar? : Option (Array Name) ← match reader with
    | .ok (er, choices) =>
      (do
        let β := args[1]!
        let (inst, a') ← faithfulOf β
        if (← isDefEq a a') && (← isDefEq e er) &&
            (← isDefEq view (← mkAppOptM `Cleap.Bridge.scalarView #[β, a', inst])) then
          let mut ev ← instanceConsts "faithful encoding's instance" inst
          for n in choices do
            unless ev.contains n do ev := ev.push n
          pure (some ev)
        else pure none)
      <|> pure none
    | .error _ => pure none
  let scalarOk := scalar?.isSome
  let several ← isSeveral a
  let readerText : String ← match reader with
    | .ok (er, _) => pure ((← ppExpr er).pretty 100000)
    | .error why => pure s!"none: {why}"
  let (spec, supplied) ← if scalarOk then
      pure (s!"the reader's term `source% {q}` with the registered encoding", false)
    else if several then
      pure (s!"supplied: {(← ppExpr e).pretty 100000}, viewed by {(← ppExpr view).pretty 100000}; the reader's term beside it: {readerText}", true)
    else match reader with
      | .error why => throwError "logic: `{c.name}` is refused for `{q}` for want of a specification: the reader cannot read `{q}` ({why}), and a supplied specification is allowed only for an observation of several values (N4 of doc/TASK-B3.md)"
      | .ok _ => throwError "logic: `{thm}` does not state `{c.name}` of `{q}`'s specification: for a scalar query it is `source% {q}` viewed by the registered encoding (`Cleap.Bridge.scalarView`); a supplied specification is allowed only for an observation of several values (N4 of doc/TASK-B3.md)"
  -- Z7: a supplied specification comes with the registered laws of its view, for this
  -- specification and view.
  let mut laws := Name.anonymous
  let mut lossless := Name.anonymous
  let mut lawsEv : Array Name := #[]
  if supplied then
    let some l := slotFind env (viewKey q)
      | throwError "logic: `{thm}` states `{c.name}` of a supplied specification, and `{q}` has no registered laws of its view (`@[logic_view {q}]` on a `Cleap.Bridge.ViewLaws` theorem: projection, anchoring and correspondence, Z6 and Z7 of doc/TASK-B4.md)"
    let some (_, _, view', eSup', _, _) := viewLawsArgs? (← thmType l)
      | throwError "logic: internal error, `{l}` does not state `ViewLaws`"
    unless (← isDefEq view view') && (← isDefEq e eSup') do
      throwError "logic: `{thm}` states `{c.name}` of another specification or view than the registered laws `{l}` are about"
    laws := l
    lossless := (slotFind env (losslessKey q)).getD .anonymous
    -- The checked encoding the laws' projection is about is evidence too (R4; Codex on PR 146).
    let (inst, _) ← faithfulOf args[1]!
    for n in ← instanceConsts "faithful encoding's instance" inst do
      unless lawsEv.contains n do lawsEv := lawsEv.push n
  let scope ← match form, scopeList? with
    | 1, some L => pure s!"the named observations {(← ppExpr L).pretty 100000}, conditional: an entry that isn't an observation is promised nothing (no proof that each is one), and the list is never positive evidence or universal coverage (Y8 of doc/TASK-B5.md)"
    | 2, some L => pure s!"the listed observations {(← ppExpr L).pretty 100000}, each shown to be one"
    | _, _ => pure "every observation of the specification (a universal statement)"
  let (hand, gen) ← claimEvidence thm q
  let mut hand := hand
  let mut gen := gen
  for n in scalar?.getD #[] ++ lawsEv do
    unless hand.contains n || gen.contains n do hand := hand.push n
  -- The laws and their dependencies are evidence of the claim (Z7).
  for l in #[laws, lossless] do
    unless l.isAnonymous do
      let (h', g') ← claimEvidence l q
      for n in h' do unless hand.contains n || gen.contains n do hand := hand.push n
      for n in g' do unless hand.contains n || gen.contains n do gen := gen.push n
  let kind ← evidenceKind thm
  let key := c.key q
  claimSlot q c.name key thm replaces?
  modifyEnv fun env => capabilityExt.addEntry env (key, thm)
  modifyEnv fun env => registrationExt.addEntry env (recordKey key thm, { statement := ty, evidence := hand ++ gen })
  modifyEnv fun env => claimExt.addEntry env (recordKey key thm,
    { generated := gen, byHand := hand, kind, spec, scope,
      schedule := if c == .covered then sched else .anonymous, supplied,
      universal := form == 0, positives := form == 2, viewLaws := laws, lossless })

/-- A registration checked against other laws of a supplied view than the ones the query has. -/
def staleFact {γ : Type} (t laws q : Name) : MetaM γ :=
  throwError "logic: `{t}` was checked against other laws of a supplied view than `{laws}`, the registered laws of `{q}` (imported modules disagree; Y6 of doc/TASK-B5.md); register it again against `{laws}`, or keep the laws it was checked against"

/-- **The registrations that depend on a view's laws agree with them** (Y6; Codex on PR 158): the
converse, the facts of the view and the claims of the supplied specification, read in the merged
environment, so a replacement of the laws in one imported module and a fact registered against the
old laws in another can't be shown together. -/
def checkViewDeps (q : Name) : MetaM Unit := do
  let env ← getEnv
  let some laws := slotFind env (viewKey q) | return
  let some P ← programOf q | return
  let some (_, _, view, eSup, eRd, out) := viewLawsArgs? (← thmType laws)
    | throwError "logic: internal error, `{laws}` does not state `ViewLaws`"
  if let some t := slotFind env (losslessKey q) then
    let some (e1, e2, o) := losslessArgs? (← thmType t) | staleFact t laws q
    unless (← isDefEq e1 eSup) && (← isDefEq e2 eRd) && (← isDefEq o out) do staleFact t laws q
  for key in [domainKey q, specFactKey q, lossKey q] do
    if let some t := slotFind env key then
      let ty ← thmType t
      let some (_, _, expected) ← viewFactStatement? t q P ty | staleFact t laws q
      unless ← isDefEq ty expected do staleFact t laws q
  for c in [Capability.covered, .sound] do
    if let some t := slotFind env (c.key q) then
      let args := (← thmType t).getAppArgs
      unless args.size < claimArg 5 do
        let (e, v) := if c == .covered then (args[claimArg 3]!, args[claimArg 4]!)
          else (args[claimArg 2]!, args[claimArg 3]!)
        -- A claim of the reader's term doesn't depend on the laws.
        unless ← isDefEq e eRd do
          unless (← isDefEq e eSup) && (← isDefEq v view) do staleFact t laws q

/-- What every reader of `q`'s registrations checks first (Y6): no slot in conflict, and the
registrations that depend on the view's laws agree with them. -/
def checkReadable (q : Name) : MetaM Unit := do
  checkSlots q
  checkViewDeps q

/-- Checks that `thm` proves the capability `c` of `q`, and registers it (K2). -/
def registerCapability (thm q : Name) (c : Capability) (replaces? : Option Name := none) :
    MetaM Unit := do
  if c == .covered || c == .sound then return ← registerSpecClaim thm q c replaces?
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
  if c == .certified then
    let (hand, gen) ← claimEvidence thm q
    let mut hand := hand
    let mut gen := gen
    for n in fromStatement do
      unless hand.contains n || gen.contains n do
        if isGeneratedDecl (← getEnv) n then gen := gen.push n else hand := hand.push n
    let kind ← evidenceKind thm
    claimSlot q c.name (c.key q) thm replaces?
    modifyEnv fun env => capabilityExt.addEntry env (c.key q, thm)
    modifyEnv fun env => registrationExt.addEntry env (recordKey (c.key q) thm, { statement := stmt, evidence := hand ++ gen })
    -- Z9: the scope is read off the checked statement, which registration fixed in full; a
    -- wrapper of the universal theorem gets the same scope as a direct proof.
    let scope := "every witnessed entry, at every schedule, stopping mode, list of indices and fee slice"
    modifyEnv fun env => claimExt.addEntry env (recordKey (c.key q) thm, { generated := gen, byHand := hand, kind, scope })
    return
  let ev ← evidenceOf thm q c fromStatement
  claimSlot q c.name (c.key q) thm replaces?
  modifyEnv fun env => capabilityExt.addEntry env (c.key q, thm)
  modifyEnv fun env => registrationExt.addEntry env (recordKey (c.key q) thm, { statement := stmt, evidence := ev })

/-- The theorem an optional ` replaces t` clause names, resolved (Y6). -/
def replacesOf (stx : Syntax) : AttrM (Option Name) := do
  if stx.isNone then return none
  let tId : Ident := ⟨stx[1]⟩
  return some (← realizeGlobalConstNoOverloadWithInfo tId)

syntax (name := logic_schedule) "logic_schedule " ident : attr

initialize registerBuiltinAttribute {
  name := `logic_schedule
  descr := "declares the stated schedule of a logic definition, at which its coverage is stated (TASK-B3, W1)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "logic: `logic_schedule` must be global"
    let qId : Ident := ⟨stx[1]⟩
    let l ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom qId (qId.getId ++ `L))
    let q := l.getPrefix
    discard <| (do
      unless ← isDefEq (← inferType (mkConst decl)) (mkConst `KicsLean.ISchedule) do
        throwError "logic: `{decl}` is not an `ISchedule`"
      if (slotFind (← getEnv) (Capability.covered.key q)).isSome then
        throwError "logic: `{q}` already has coverage registered at its stated schedule"
      modifyEnv fun env => scheduleExt.addEntry env (q, decl)).run' }

syntax (name := logic_view) "logic_view " ident (" replaces " ident)? : attr

initialize registerBuiltinAttribute {
  name := `logic_view
  descr := "registers the laws of a supplied view of a logic definition, or their converse (TASK-B4, Z6, Z7)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "logic: `logic_view` must be global"
    let qId : Ident := ⟨stx[1]⟩
    let l ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom qId (qId.getId ++ `L))
    let replaces? ← replacesOf stx[2]
    discard <| (registerView decl l.getPrefix replaces?).run' }

syntax (name := logic_capability) "logic_capability " ident ident (" replaces " ident)? : attr

initialize registerBuiltinAttribute {
  name := `logic_capability
  descr := "registers a theorem as a proof of a fixed capability of a logic definition (TASK-E1, K2)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => do
    unless kind == .global do throwError "logic: `logic_capability` must be global"
    let qId : Ident := ⟨stx[1]⟩
    let cId : Ident := ⟨stx[2]⟩
    let some c := Capability.ofName? cId.getId.toString
      | throwError "logic: unknown capability `{cId.getId}` (iterates, good, source, sourceRaw, paired, certified, covered or sound)"
    let l ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom qId (qId.getId ++ `L))
    let replaces? ← replacesOf stx[3]
    discard <| (registerCapability decl l.getPrefix c replaces?).run' }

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
  -- Every report reads the slots through here, so each enforces the slot rule (Y6; Codex on PR 158).
  checkReadable q
  let env ← getEnv
  let l ← liftOf q
  let prog ← programOf q
  let (paramOk, paramGood) ← if prog.isNone then paramBundle q l else pure (false, false)
  -- A registration without its stored record is an internal error, never the theorem alone.
  let registered (c : Capability) : Option Outcome :=
    (slotFind env (c.key q)).map fun t =>
      match recordIn registrationExt env (c.key q) with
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
  let some thm := slotFind (← getEnv) (Capability.paired.key q) | return none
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

/-- The typed certification capability of `q` (step B4, Z10): the conjunction of typing and
`Certified`, present when the typing source reports a generated or hand proof of the fixed
statement, absent with its reason otherwise. -/
def typedCertText (q : Name) : MetaM String := do
  match ← typingSource (q ++ `L) with
  | .generated t => return s!"the conjunction with typing (`{t}`, generated)"
  | .byHand t => return s!"the conjunction with typing (`{t}`, by hand)"
  | .wrongStatement t => return s!"absent: `{t}` is not the fixed typing statement, so the registered claim is the bare statement (not typed)"
  | .absent why => return s!"absent: {why}; the registered claim is the bare statement (not typed)"

/-- The typing proof of `q`'s typed certification (Z10), when the typing source reports one. -/
def typedCertThm? (q : Name) : MetaM (Option Name) := do
  match ← typingSource (q ++ `L) with
  | .generated t | .byHand t => return some t
  | _ => return none

/-- The view laws of a supplied specification, as the record prints them (step B4, Z7). The converse
and the other facts of the view are shown once, on their own line (`factsText`, step B5, Y4). -/
def viewLawsText (ci : ClaimInfo) : String :=
  if !ci.supplied then "" else
  s!"; view laws: {ci.viewLaws} (projection, anchoring, correspondence)"

/-- The badge of `q` (N6 of doc/TASK-B3.md; Z1 of doc/TASK-B4.md): the literal conjunction of
certification and coverage, derived and never registered. Correctness is assembled apart
(`assembleCorrect`, step B5, Y7). -/
def derivedText (q : Name) (certOk : Bool) (registered : String) : MetaM String := do
  let env ← getEnv
  let has (c : Capability) := (slotFind env (c.key q)).isSome
  let stated := (findIn scheduleExt env q).getD `Cleap.Bridge.defaultSchedule
  let some ci := recordIn claimExt env (Capability.covered.key q) | return ""
  -- Certification registered or derived (Codex on PR 146): the corollary and its scope come
  -- from the coverage claim either way.
  if !(certOk && has .covered) || ci.schedule != stated then return ""
  let thm := if ci.universal then "certified_covered" else if ci.positives then "certified_coveredNamed" else "certified_coveredOn"
  let scope := if ci.universal then "for every observation" else s!"only for {ci.scope}"
  return s!"\n  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.{thm}`), {scope}{registered}"

/-- The outcome of certification for `q` (step B3): registered, else derived from goodness and
typing (`Cleap.Bridge.Certified.of_good_typed`, elaborated and checked against the statement), else
why not. -/
def certifiedOutcome (q : Name) : MetaM Outcome := do
  let env ← getEnv
  if let some thm := slotFind env (Capability.certified.key q) then
    return .proved s!"{thm} (registered)" #[thm]
  let some P ← programOf q | return .unsupported "a definition with parameters has no program"
  try
    let (stmt, _) ← statementOf .certified q P
    let goodThm := (slotFind env (Capability.good.key q)).getD (q ++ `good)
    unless env.contains goodThm do
      return .unsupported s!"no goodness evidence (`{q ++ `good}`)"
    -- Typing is optional since step B4 (Z10): its absence is a reason, not an internal error
    -- (Codex on PR 146).
    let t ← match ← typingSource (q ++ `L) with
      | .generated t | .byHand t => pure t
      | .wrongStatement t => return .unsupported s!"no derivation: `{t}` is not the fixed typing statement (register a proof of `Certified` by hand)"
      | .absent why => return .unsupported s!"no derivation: no typing evidence ({why}); register a proof of `Certified` by hand"
    let pf ← mkAppLate `Cleap.Bridge.Certified.of_good_typed #[mkConst goodThm, mkConst t]
    unless ← isDefEq (← inferType pf) stmt do
      return .unsupported "goodness and typing do not give the statement"
    return .proved s!"Cleap.Bridge.Certified.of_good_typed ({goodThm}, {t}), derived" #[goodThm, t]
  catch e => return .unsupported (← e.toMessageData.toString)

/-- The outcome of coverage for `q` (step B3): registered, else why not (W1, W2). -/
def coveredOutcome (q : Name) : MetaM Outcome := do
  let env ← getEnv
  let sched ← statedSchedule q
  if let some thm := slotFind env (Capability.covered.key q) then
    -- Records merged at an import are checked again (Codex on PR 134).
    if let some ci := recordIn claimExt env (Capability.covered.key q) then
      if ci.schedule != sched then
        return .internalError s!"{thm} is registered at the schedule `{ci.schedule}`, but `{q}`'s stated schedule is `{sched}`"
    return .proved s!"{thm} (registered)" #[thm]
  if sched != `Cleap.Bridge.defaultSchedule then
    let pr := sched ++ `progress
    let ok ← match env.find? pr with
      | some ci => (do isDefEq ci.type (← mkAppM `Cleap.Bridge.SchedProgress #[mkConst sched])) <|> pure false
      | none => pure false
    unless ok do
      return .unsupported s!"the stated schedule `{sched}` has no progress evidence (`{pr} : Cleap.Bridge.SchedProgress {sched}`): its solver may never witness a satisfiable log, so no observation is shown to be covered; certification does not need it"
  match ← readerTerm? q with
  | .error why => return .unsupported s!"no specification: the reader cannot read `{q}` ({why}), and a supplied specification is allowed only for an observation of several values"
  | .ok _ => return .unsupported "no coverage theorem registered (a derivation for each observation gives one, `Cleap.Bridge.coversObs_of_derivation`)"

/-- The outcome of source soundness for `q` (step B4): registered, else why not. -/
def soundOutcome (q : Name) : MetaM Outcome := do
  let env ← getEnv
  if let some thm := slotFind env (Capability.sound.key q) then
    return .proved s!"{thm} (registered)" #[thm]
  match ← readerTerm? q with
  | .error why => return .unsupported s!"no specification: the reader cannot read `{q}` ({why}), and a supplied specification is allowed only for an observation of several values"
  | .ok _ => return .unsupported "no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)"

/-! ## Correctness, assembled (step B5, Y1, Y7)

One elaborator builds the proof of correctness from the three checked claims: the registered (or
derived) certification, the registered source soundness and the registered coverage, applied to
`Cleap.Bridge.Correct.of_claims`. It fails with the mismatch named: a missing claim, coverage of a
named list, another schedule, another specification or another view. For a supplied view it then
tries the two transfers of Y3 (`Cleap.Bridge.Correct.toReader`): with the converse, definedness,
goodness and typing registered, the proof is of the reader's relation; otherwise it stays correct for
this view, and says what the reader's relation lacks. `#logic_record`, `#logic_claims` and the
client's `logic_correct% q` use this one result. -/

/-- An assembled proof of correctness. -/
structure Assembled where
  /-- The proof, of `Cleap.Bridge.Correct ctx sch e view P`. -/
  proof : Expr
  /-- Its statement, checked. -/
  type : Expr
  /-- At the reader's term with the registered encoding (Y1). -/
  reader : Bool
  /-- What the transfer to the reader's relation lacks; empty when `reader`. -/
  lacks : Array String
  /-- The schedule of the coverage it uses. -/
  schedule : Name
  /-- The declarations the proof applies, and the typing proof when typed certification is
  advertised: the axiom report covers all of them (Y7). -/
  consts : Array Name

/-- The goodness proof of `q`: registered, else the generated `q.good`. -/
def goodThm? (q : Name) : MetaM (Option Name) := do
  let env ← getEnv
  let g := (slotFind env (Capability.good.key q)).getD (q ++ `good)
  return if env.contains g then some g else none

/-- **Assembles correctness** of `q` at its stated schedule, or at `sch?` (Y7). -/
def assembleCorrect (q : Name) (sch? : Option Name := none) : MetaM Assembled := do
  checkReadable q
  let env ← getEnv
  let fail {γ : Type} (why : MessageData) : MetaM γ :=
    throwError m!"logic: correctness of `{q}` is not assembled: {why}"
  let some P ← programOf q | fail "it has parameters, so it has no program"
  let ctx ← requireCtx "correctness" q
  let hc ← match slotFind env (Capability.certified.key q), ← certifiedOutcome q with
    | some thm, _ => pure (Lean.mkConst thm)
    | none, .proved _ #[g, t] => mkAppLate `Cleap.Bridge.Certified.of_good_typed #[Lean.mkConst g, Lean.mkConst t]
    | none, o => fail m!"certification is {o.render}"
  let some sThm := slotFind env (Capability.sound.key q) | fail "no source soundness is registered"
  let some cThm := slotFind env (Capability.covered.key q) | fail "no coverage is registered"
  let some ci := recordIn claimExt env (Capability.covered.key q) | fail m!"internal error, `{cThm}` has no record"
  unless ci.universal do
    if ci.positives then
      fail m!"the coverage `{cThm}` is of named positives, {ci.scope}, not of every observation"
    else fail m!"the coverage `{cThm}` is of {ci.scope}, not of every observation"
  let sched ← match sch? with
    | some s => pure s
    | none => statedSchedule q
  unless ci.schedule == sched do
    fail m!"the coverage `{cThm}` is at the schedule `{ci.schedule}`, not at `{sched}`"
  let some sr := recordIn registrationExt env (Capability.sound.key q) | fail m!"internal error, `{sThm}` has no record"
  let some cr := recordIn registrationExt env (Capability.covered.key q) | fail m!"internal error, `{cThm}` has no record"
  let sa := sr.statement.consumeMData.getAppArgs
  let ca := cr.statement.consumeMData.getAppArgs
  unless sa.size == claimArg 5 && ca.size == claimArg 6 do fail "internal error, the stored statements are not `SourceSound` and `Covered`"
  unless (← isDefEq sa[claimArg 0]! ca[claimArg 0]!) && (← isDefEq sa[claimArg 2]! ca[claimArg 3]!) do
    fail m!"the soundness `{sThm}` is of the specification{indentExpr sa[claimArg 2]!}\nand the coverage `{cThm}` of{indentExpr ca[claimArg 3]!}"
  unless ← isDefEq sa[claimArg 3]! ca[claimArg 4]! do
    fail m!"the soundness `{sThm}` reads by the view{indentExpr sa[claimArg 3]!}\nand the coverage `{cThm}` by{indentExpr ca[claimArg 4]!}"
  let pf ← try mkAppM `Cleap.Bridge.Correct.of_claims #[hc, Lean.mkConst sThm, Lean.mkConst cThm]
    catch e => fail m!"internal error, the three claims don't apply: {e.toMessageData}"
  let expected ← mkAppM `Cleap.Bridge.Correct #[Lean.mkConst ctx, Lean.mkConst sched, ca[claimArg 3]!,
    ca[claimArg 4]!, P]
  unless ← isDefEq (← inferType pf) expected do
    fail m!"internal error, the assembled proof doesn't state{indentExpr expected}"
  let typed? ← typedCertThm? q
  let consts (pf : Expr) : Array Name :=
    let cs := pf.getUsedConstants
    match typed? with
    | some t => if cs.contains t then cs else cs.push t
    | none => cs
  if !ci.supplied then
    return { proof := pf, type := expected, reader := true, lacks := #[], schedule := sched,
             consts := consts pf }
  -- The two transfers (Y3), each with its own evidence.
  let mut lacks : Array String := #[]
  let laws := ci.viewLaws
  let lossless? := slotFind env (losslessKey q)
  if lossless?.isNone then
    match slotFind env (lossKey q) with
    | some l => lacks := lacks.push s!"the converse, and a strict loss is proved (`{l}`), so there is none"
    | none => lacks := lacks.push "the converse (`Cleap.Bridge.Lossless`, for reader coverage)"
  let mut defined? : Option Name := none
  match slotFind env (domainKey q) with
  | some d =>
    if (← thmType d).isAppOf `Cleap.Bridge.ViewDefined then defined? := some d
    else lacks := lacks.push s!"definedness, and the view is proved undefined at an example (`{d}`)"
  | none => lacks := lacks.push "definedness (`Cleap.Bridge.ViewDefined`, for reader soundness)"
  let good? ← goodThm? q
  if good?.isNone then lacks := lacks.push "goodness at every fuel"
  if typed?.isNone then lacks := lacks.push "typing"
  match lossless?, defined?, good?, typed? with
  | some hL, some hd, some g, some t =>
    let args := #[pf, Lean.mkConst laws, Lean.mkConst hL, Lean.mkConst hd, Lean.mkConst g,
      Lean.mkConst t]
    let pfR ← try mkAppLate `Cleap.Bridge.Correct.toReader args
      catch e => fail m!"internal error, the transfers don't apply: {e.toMessageData}"
    let (er, _) ← readSourceOf q
    let β := ca[1]!
    let (inst, a) ← faithfulOf β
    let expectedR ← mkAppM `Cleap.Bridge.Correct #[Lean.mkConst ctx, Lean.mkConst sched, er,
      ← mkAppOptM `Cleap.Bridge.scalarView #[β, a, inst], P]
    unless ← isDefEq (← inferType pfR) expectedR do
      fail m!"internal error, the transferred proof doesn't state{indentExpr expectedR}"
    return { proof := pfR, type := expectedR, reader := true, lacks := #[], schedule := sched,
             consts := consts pfR }
  | _, _, _, _ =>
    return { proof := pf, type := expected, reader := false, lacks, schedule := sched,
             consts := consts pf }

/-- **The client's proof of correctness** (Y7, O6): `logic_correct% q` is the assembled proof, of
`Cleap.Bridge.Correct …` at the reader's relation when the transfers are registered, else for the
supplied view; `logic_correct% q at sch` asks for the schedule `sch`. -/
syntax (name := logicCorrect) "logic_correct% " ident (" at " ident)? : term

@[term_elab logicCorrect] def elabLogicCorrect : TermElab := fun stx _ => do
  let qId : Ident := ⟨stx[1]⟩
  let l ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom qId (qId.getId ++ `L))
  let sch? ← if stx[2].isNone then pure none
    else some <$> realizeGlobalConstNoOverloadWithInfo (TSyntax.mk (ks := `ident) stx[2][1])
  return (← assembleCorrect l.getPrefix sch?).proof

/-- A value or term as the record prints it. -/
def ppText (e : Expr) : MetaM String := return (← ppExpr e).pretty 100000

/-- **The three facts of a supplied specification** (Y4), as the record prints them, beside the
output projection; empty for a query without a supplied view. -/
def factsText (q : Name) : MetaM String := do
  let env ← getEnv
  let some laws := slotFind env (viewKey q) | return ""
  let some (_, _, view, eSup, _, out) := viewLawsArgs? (← thmType laws) | return ""
  let spec ← match slotFind env (specFactKey q) with
    | none => pure "unknown"
    | some t => do
      let ty ← thmType t
      if ty.isAppOf `Cleap.Bridge.SpecEmpty then pure s!"proved empty (`{t}`)"
      else if ty.isAppOf `Cleap.Bridge.SpecPositives then
        pure s!"inhabited: the observations {← ppText ty.getAppArgs.back!} (`{t}`)"
      else pure s!"inhabited (`{t}`)"
  let proj ← match slotFind env (losslessKey q), slotFind env (lossKey q) with
    | some t, _ => pure s!"lossless: the converse (`{t}`)"
    | none, some t => pure s!"a strict loss at {← ppText (← thmType t).getAppArgs.back!}: a reader observation that no supplied observation projects to (`{t}`)"
    | none, none => pure "unknown (no converse proved, which is not a loss)"
  let dom ← match slotFind env (domainKey q) with
    | none => pure "unknown"
    | some t => do
      let ty ← thmType t
      if ty.isAppOf `Cleap.Bridge.ViewDefined then pure s!"total on represented instances (`{t}`)"
      else pure s!"not total: undefined at the example {← ppText ty.getAppArgs.back!} (`{t}`)"
  return s!"\n  supplied specification: {← ppText eSup}, viewed by {← ppText view}; output projection: {← ppText out}; specification: {spec}; projection: {proj}; domain: {dom}"

/-- **The correctness line** (Y1, Y7): from the assembled proof, when all three claims exist;
nothing otherwise. With `full`, the proof term and its axioms. -/
def correctText (q : Name) (full : Bool) : CommandElabM String := do
  let env ← getEnv
  let certOk ← liftTermElabM do return (← certifiedOutcome q).isProved
  let has (c : Capability) := (slotFind env (c.key q)).isSome
  unless certOk && has .sound && has .covered do return ""
  let r ← liftTermElabM do
    try
      let a ← assembleCorrect q
      pure (Except.ok (a, (← withOptions (pp.fullNames.set · true) (ppExpr a.proof)).pretty 100000))
    catch e => pure (Except.error ((← e.toMessageData.toString).replace "\n" " "))
  match r with
  | .error why => return s!"\n  correct: not assembled ({why})"
  | .ok (a, pf) =>
    let what := if a.reader then
        s!"correct for the reader's relation (`source% {q}` with the registered encoding)"
      else s!"correct for this view (the supplied specification read by its view); the reader's relation needs {"; ".intercalate a.lacks.toList}"
    if !full then return s!"\n  correct: {what}; schedule: {a.schedule}"
    let mut axs : Array Name := #[]
    for c in a.consts do axs := unionNames axs (← runAudit (runAxioms (axiomsOf env c)))
    return s!"\n  correct: {what}; schedule: {a.schedule}; assembled: {pf}; axioms: {(Profile.ofAxioms axs).name}"

/-- **The closer of a schedule** (step B5, O7; REPORT-K4 F6): a record names the schedule and what
closes its leaves, so that a change of default is visible. Read off the definition, through
definitions that are another schedule's name, down to `KicsLean.refSchedule c`. -/
def closerText (sched : Name) : MetaM String :=
  go 8 sched
where
  /-- At most `fuel` names unfolded. -/
  go : Nat → Name → MetaM String
  | 0, n => return s!"not stated: `{n}` is too many names away from a reference schedule"
  | fuel + 1, n => do
    let some ci := (← getEnv).find? n | return "unknown (no definition)"
    let some v := ci.value? | return "unknown (no definition)"
    let v := v.consumeMData
    if v.isAppOfArity ``KicsLean.refSchedule 1 then
      let c := v.appArg!.consumeMData
      match c with
      | .lam _ _ b _ => if b.consumeMData.isAppOf ``Option.none then return "none" else pure ()
      | _ => pure ()
      return (← ppExpr c).pretty 100000
    if let some m := v.constName? then return ← go fuel m
    return s!"not stated: `{n}` is not a reference schedule `KicsLean.refSchedule c`"

/-- **The four counts of a claim's evidence** (step B5, O8; REVIEW-B4-V4 P3): generated premises,
reusable proved dependencies, hand lemmas for the query, and hand registration. The registered
theorem is the registration. Another hand item is **for the query** when its statement mentions a
declaration of the query (`q.…`) or a hand definition of data (a definition that is neither
generated nor in the library nor a predicate, such as a supplied specification or view), or when it
is declared in the query's own module and has no parameter for a program or a source term; otherwise it is **reusable** (a universal lemma, an encoding's instance). A heuristic, stated
so that the counts can be checked by hand. -/
def countsText (q thm : Name) (ci : ClaimInfo) : MetaM String := do
  let env ← getEnv
  -- A hand definition of data (not a predicate, which is reusable vocabulary such as `NatOnly`).
  let liftedTypes := (liftedTypeExt.getState env).toList.map (·.1 ++ `L)
  let handDef (c : Name) : Bool :=
    !c.isInternal && !isLibrary env c && !isGeneratedDecl env c && !isInstanceCore env c &&
      -- The support of a lifted type (`N.L.ofVal`) comes with the type, not with a query.
      !liftedTypes.contains c.getPrefix &&
      match env.find? c with
      | some (.defnInfo d) => !d.type.getForallBody.isProp
      | _ => false
  let home := moduleOf env (q ++ `L)
  -- A lemma with a parameter for the program or the source term is universal, wherever it is.
  let rec universal : Expr → Bool
    | .forallE _ d b _ =>
      (d.getUsedConstants.any fun c => c == ``KicsLean.Refining || c == ``KicsLean.Program ||
        c == `Cleap.Source.Tm) || universal b
    | _ => false
  let forQuery (n : Name) : Bool := match env.find? n with
    | some cinfo =>
      cinfo.type.getUsedConstants.any (fun c => q.isPrefixOf c || handDef c) ||
        (moduleOf env n == home && !universal cinfo.type)
    | none => false
  let others := ci.byHand.filter (· != thm)
  let reg := ci.byHand.size - others.size
  let hq := others.filter forQuery
  return s!"; counts: generated {ci.generated.size}, reusable {others.size - hq.size}, by hand for the query {hq.size}, registration by hand {reg}"

/-- The short summary of a specification claim (Z8): the schedule, the kind of specification and
the scope's qualification. -/
def claimSummary (ci : ClaimInfo) (cov : Bool) : String :=
  let kind := if ci.supplied then "supplied" else "the reader's"
  let scope := if ci.universal then "every observation"
    else if ci.positives then "the listed observations, each shown to be one"
    else "conditional: a named list; an entry that isn't an observation is promised nothing"
  if cov then s!"; schedule: {ci.schedule}; specification: {kind}; {scope}; threshold: per observation and fee slice"
  else s!"; every schedule; specification: {kind}"

/-- `#logic_claims q`: the three directions of a run (step B4, Z1: certification, coverage and
source soundness, reported apart), the typed capability (Z10), and the derived badge and
correctness (N6, Z3). -/
elab "#logic_claims " id:ident : command => do
  let l ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))
  let q := l.getPrefix
  liftTermElabM <| checkReadable q
  let (cert, cov, snd, typed) ← liftTermElabM do
    pure (← certifiedOutcome q, ← coveredOutcome q, ← soundOutcome q, ← typedCertText q)
  let env ← getEnv
  let covSum := match cov.isProved, recordIn claimExt env (Capability.covered.key q) with
    | true, some ci => claimSummary ci true
    | _, _ => ""
  let sndSum := match snd.isProved, recordIn claimExt env (Capability.sound.key q) with
    | true, some ci => claimSummary ci false
    | _, _ => ""
  let typedLine := if cert.isProved then s!"; typed certification: {typed}" else ""
  let derived ← liftTermElabM <| derivedText q cert.isProved ""
  let comb := if cert.isProved && cov.isProved then
      (if derived.isEmpty then "\n  certified and covered: derived from both (`Cleap.Bridge.certified_covered`)" else derived)
    else "\n  certified and covered: not derived: needs both claims"
  let facts ← liftTermElabM <| factsText q
  let correct ← correctText q false
  logInfo m!"{q}:\n  certified: {cert.render}{typedLine}\n  covered: {cov.render}{covSum}\n  sound: {snd.render}{sndSum}{facts}{comb}{correct}"

/-- `#logic_record q`: the record of the query `q` (R1 of doc/TASK-B1.md): its program, the origin
of its typing context, and for each registered capability its theorem, its evidence and the
axiom profile of the evidence taken together (R4). The statement each theorem was checked against
is stored with its evidence (`registrationExt`); a registration without that record is shown as
incomplete, with no profile. The three directions of a run (step B4, Z1) are shown apart: once any
of them is registered, an absent one is shown as not registered. -/
elab "#logic_record " id:ident : command => do
  let l ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))
  let q := l.getPrefix
  liftTermElabM <| checkReadable q
  let env ← getEnv
  let origin := match findIn ctxOriginExt env q with
    | some .generated => s!"generated ({q ++ `ctx})"
    | some (.declined why) => s!"none: the lifter declined ({why})"
    | none => "none recorded"
  let directions := [Capability.certified, .covered, .sound]
  let anyDirection := directions.any fun c => (slotFind env (c.key q)).isSome
  let typed ← liftTermElabM <| typedCertText q
  let typedThm ← liftTermElabM <| typedCertThm? q
  let caps := [Capability.iterates, .good, .source, .sourceRaw, .paired, .certified, .covered, .sound]
  let lines ← runAudit <| caps.filterMapM fun c => do
    let some thm := slotFind env (c.key q)
      | return if anyDirection && directions.contains c then some s!"\n  {c.name}: not registered" else none
    let some r := recordIn registrationExt env (c.key q)
      | return some s!"\n  {c.name}: {thm}; evidence: missing (incomplete record); no profile"
    let ev := r.evidence
    let mut axs : Array Name := #[]
    for e in ev do axs := unionNames axs (← runAxioms (axiomsOf env e))
    -- The claims of steps B3 and B4: evidence by hand and generated apart (N5), its kind (N7),
    -- the scope read off the checked statement (Z9), and for coverage and source soundness the
    -- specification, its view laws, the scope and the schedule (N2–N4, Z4, Z7, Z8).
    if let some ci := recordIn claimExt env (c.key q) then
      if c == .covered && ci.schedule != (findIn scheduleExt env q).getD `Cleap.Bridge.defaultSchedule then
        return some s!"\n  {c.name}: {thm}; registered at the schedule {ci.schedule}, not the stated one (incomplete record); no profile"
      let closer ← closerText ci.schedule
      let counts ← countsText q thm ci
      let detail := match c with
        | .covered => s!"; specification: {ci.spec}{viewLawsText ci}; observations: {ci.scope}; schedule: {ci.schedule} (closer: {closer}); threshold: per observation and fee slice; reading: {readingText env q}"
        | .sound => s!"; specification: {ci.spec}{viewLawsText ci}; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents; reading: {readingText env q}"
        | .certified => s!"; scope: {ci.scope}; typed certification: {typed}"
        | _ => ""
      -- The typed conjunction has its own profile (Codex on PR 146): the certification's
      -- evidence and the typing proof, which the bare claim need not use.
      let typedProfile ← if c == .certified then
          match typedThm with
          | some t => do
            let axsT := unionNames axs (← runAxioms (axiomsOf env t))
            pure s!"; typed certification axioms (with `{t}`): {(Profile.ofAxioms axsT).name}"
          | none => pure ""
        else pure ""
      return some s!"\n  {c.name}: {thm}{detail}; evidence by hand: {ci.byHand.toList}; generated: {ci.generated.toList}; kind: {ci.kind}{counts}; axioms: {(Profile.ofAxioms axs).name}{typedProfile}"
    -- A pairing with a supplied specification is labelled as such (M3 of doc/TASK-B2.md).
    let label := if c == .paired then "paired (a supplied specification, not the query's reading)" else c.name
    return some s!"\n  {label}: {thm}; evidence: {ev.toList}; axioms: {(Profile.ofAxioms axs).name}"
  let certOk ← liftTermElabM do return (← certifiedOutcome q).isProved
  let derived ← liftTermElabM <| derivedText q certOk ", not registered"
  let facts ← liftTermElabM <| factsText q
  let correct ← correctText q true
  logInfo m!"{q}: program {l}; typing context: {origin}; reading: {readingText env q}{String.join lines}{facts}{derived}{correct}"

end Cleap.Meta
