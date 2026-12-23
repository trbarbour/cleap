import Cleap.Meta.Goodness
import Cleap.Meta.Typing
import Cleap.Meta.Audit
import KicsLean.Capability
library_module generator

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

/-! ### Keys of the specification claims (step B6, Y7)

Coverage and source soundness each have one slot per specification: the reader's term with the
registered encoding, or the supplied specification read by its view (one per query, the one its
registered laws are about). Coverage also has one per scope (every observation, a named list, named
positives) and per schedule, so that two legitimate schedules coexist. Certification has one slot,
shared across views. Facts of a view are read at use, not copied into the claims. -/

/-- The specification of a claim, as its key names it. -/
def specTag (supplied : Bool) : Name := if supplied then `supplied else `reader

/-- The scope of a coverage claim, as its key names it: every observation, a named list, named
positives. -/
def scopeTag : Nat → Name
  | 0 => `all
  | 1 => `on
  | _ => `named

/-- The slot of source soundness of one specification. -/
def soundKey (q : Name) (supplied : Bool) : Name := q ++ `sound ++ specTag supplied

/-- The slot of coverage of one specification, in one scope, at one schedule. -/
def coveredKey (q : Name) (supplied : Bool) (form : Nat) (sched : Name) : Name :=
  q ++ `covered ++ specTag supplied ++ scopeTag form ++ sched

/-- Every key registered under `pre`, from the imported modules and this one, without repeats,
sorted by name. -/
def keysUnder (env : Environment) (pre : Name) : Array Name := Id.run do
  let mut out : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    for (k, _) in capabilityExt.getModuleEntries env i do
      if pre.isPrefixOf k && k != pre && !out.contains k then out := out.push k
  for (k, _) in capabilityExt.getEntries env do
    if pre.isPrefixOf k && k != pre && !out.contains k then out := out.push k
  return out.qsort fun a b => a.toString < b.toString

/-- The keys of `q`'s coverage claims. -/
def coveredKeys (env : Environment) (q : Name) : Array Name := keysUnder env (q ++ `covered)

/-- The keys of `q`'s source soundness claims. -/
def soundKeys (env : Environment) (q : Name) : Array Name := keysUnder env (q ++ `sound)

/-- Whether a claim's key is of the supplied specification. -/
def keySupplied (q k : Name) : Bool :=
  (q ++ `covered ++ `supplied).isPrefixOf k || (q ++ `sound ++ `supplied).isPrefixOf k

/-- The schedule of a coverage key. -/
def keySchedule (q k : Name) : Name :=
  (k.components.drop (q.components.length + 3)).foldl (· ++ ·) .anonymous

/-- A slot as messages name it: `certified`, or `covered (reader, all, at sch)`. -/
def slotLabel (q k : Name) : String :=
  match k.components.drop q.components.length with
  | [c] => c.toString
  | [c, t] => s!"{c} ({t})"
  | c :: t :: sc :: rest => s!"{c} ({t}, {sc}, at {rest.foldl (· ++ ·) Name.anonymous})"
  | _ => k.toString

/-! ### Origins (step B6, Y8)

Recorded when each is made, apart: the origin of a declaration (the command that generated it; none
recorded means by hand, or by a generator that records no command) and the origin of a registration
(the command that registered it; none recorded means an attribute written by hand). -/

/-- `declaration ↦ the command that generated it`. -/
initialize declOriginExt : MapExt Name ← registerMapExt `Cleap.Meta.declOriginExt

/-- `recordKey slot theorem ↦ the command that registered it`. -/
initialize regOriginExt : MapExt Name ← registerMapExt `Cleap.Meta.regOriginExt

/-- Records that the command `cmd` generated `decl`. -/
def recordDeclOrigin (decl cmd : Name) : CoreM Unit :=
  modifyEnv fun env => declOriginExt.addEntry env (decl, cmd)

/-- Records that the command `cmd` registered `thm` in the slot `key`. -/
def recordRegOrigin (key thm cmd : Name) : CoreM Unit :=
  modifyEnv fun env => regOriginExt.addEntry env (recordKey key thm, cmd)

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
def slotKeys (env : Environment) (q : Name) : List (String × Name) :=
  ((Capability.all.filter fun c => c != .covered && c != .sound).map fun c => (c.name, c.key q)) ++
    [("view laws", q ++ `viewLaws), ("converse", q ++ `viewLossless),
     ("view domain", q ++ `viewDomain), ("specification fact", q ++ `specFact),
     ("strict loss", q ++ `viewLoss)] ++
    ((coveredKeys env q ++ soundKeys env q).toList.map fun k => (slotLabel q k, k))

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
  for (slot, key) in slotKeys (← getEnv) q do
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

/-- The depth the constructor check walks (fuel: the check is structurally recursive): an implementation
limit, not a restriction on products (step B7, Y9). -/
def faithfulCheckDepth : Nat := 64

/-- **G2, the constructor check.** The faithful encoding `inst : Faithful β a` lists `β`'s
constructors as the reader `source%` reads them: for `bit`, the two constants in declaration
order (the reader reads constructor 0 as `zero`); for `nat`, the constructor without fields,
then the one with a field. Law 4 (`Preserves`, kernel-checked in the instance) is stated
relative to that list, so together they say that `enc` preserves `β`'s own constructors.

For a pair (F5 of doc/reports/REPORT-P7.md) the list is the two field reads, and law 4 says the
encoding is the source pair of the reads. `β` must be a product `β₁ × β₂`; the reads must be, by
`isDefEq`, the fields' **registered** encodings after the projections, `(enc ∘ Prod.fst,
enc ∘ Prod.snd)`; and the fields' encodings are checked in turn (a nested pair, `bit`, `nat`).
No conservation theorem is needed: registration of `source` asks for one only on the raw route. -/
def checkFaithfulCtorsAt : Nat → Expr → Expr → Expr → MetaM Unit
  | 0, β, _, _ => throwError "logic: implementation limit: the constructor check walks at most {faithfulCheckDepth} levels of nested source types, and the source type of {β} is deeper (a limit of this check, not a restriction on products)"
  | fuel + 1, β, a, inst => do
      let ta ← whnf a
      if ta.isAppOfArity `Cleap.Source.Ty.pair 2 then
        let a₁ := ta.appFn!.appArg!
        let a₂ := ta.appArg!
        let tβ ← whnf β
        unless tβ.isAppOfArity ``Prod 2 do
          throwError "logic: {β} is read as the source pair{indentExpr ta}\nbut is not a product `β₁ × β₂`: its encoding has no field reads to check"
        let β₁ := tβ.appFn!.appArg!
        let β₂ := tβ.appArg!
        let field (βi ai : Expr) : MetaM Expr := do
          let some i ← synthInstance? (mkApp2 (mkConst `Cleap.Bridge.Faithful) βi ai)
            | throwError "logic: the field type{indentExpr βi}\nof {β} has no faithful encoding as{indentExpr ai}\n(`Cleap.Bridge.Faithful`, doc/TASK-S3.md G2)"
          checkFaithfulCtorsAt fuel βi ai i
          return i
        let i₁ ← field β₁ a₁
        let i₂ ← field β₂ a₂
        let cs ← whnf (mkApp3 (mkConst `Cleap.Bridge.Faithful.ctors) β ta inst)
        unless cs.isAppOfArity ``Prod.mk 4 do
          throwError "logic: the faithful encoding{indentExpr inst}\nhas no list of field reads"
        let read (i βi ai : Expr) (proj : Name) : MetaM Expr :=
          withLocalDeclD `p β fun p => do
            mkLambdaFVars #[p] (mkApp4 (mkConst `Cleap.Bridge.Faithful.enc) βi ai i
              (mkApp3 (mkConst proj [Level.zero, Level.zero]) β₁ β₂ p))
        let expected := #[← read i₁ β₁ a₁ ``Prod.fst, ← read i₂ β₂ a₂ ``Prod.snd]
        let listed := #[cs.appFn!.appArg!, cs.appArg!]
        for (e, x, what) in listed.zip (expected.zip #["first", "second"]) do
          unless ← isDefEq e x do
            throwError "logic: the faithful encoding{indentExpr inst}\nlists the {what} field read{indentExpr e}\nwhere registration expects the field's registered encoding after the projection{indentExpr x}\n(F5 of doc/reports/REPORT-P7.md)"
        return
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
        unless ← isDefEq e (mkConst c ((← getConstInfo c).levelParams.map fun _ => Level.zero)) do
          throwError "logic: the faithful encoding{indentExpr inst}\nlists{indentExpr e}\nwhere the reader reads `{c}`: its constructors must be {", ".intercalate (expected.toList.map toString)} in this order (doc/TASK-S3.md, G2)"

/-- The constructor check at a source type, any depth (`checkFaithfulCtorsAt` with ample fuel: a
source type's nesting is far below it). -/
def checkFaithfulCtors (β a inst : Expr) : MetaM Unit :=
  checkFaithfulCtorsAt faithfulCheckDepth β a inst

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
  match usesOf env via with
  | .error why => s!"`{via}` may post an atom: {why}"
  | .ok used =>
    if used.contains `KicsLean.linAtom then s!"`{via}` may post an atom"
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
  deriving Inhabited

/-- The record of each registered claim (`q ++ cap ↦ info`). -/
initialize claimExt : MapExt ClaimInfo ← registerMapExt `Cleap.Meta.claimExt

/-- The stated schedule of `q`: its declaration, or the default. -/
def statedSchedule (q : Name) : MetaM Name := do
  return (findIn scheduleExt (← getEnv) q).getD `Cleap.Bridge.defaultSchedule

/-- Library modules by prefix: since step E4 (H9, E4.4) only Lean's toolchain. The project's library
modules are those that state a library category (since step I9 each module's own fact,
`Cleap.Meta.Inventory.librarySetOf`, checked against the inventory's list by `lake exe audit`), not a
path prefix: before, moving a lemma to `Cleap/Std/` dropped it from a record while a lemma of the same kind
in a bridge module was listed (REPORT-E4, C7). Their declarations are neither listed nor walked as
evidence. -/
def libraryRoots : List Name := Cleap.Meta.Inventory.toolchainRoots

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

/-- Whether `n` is declared in a library module (E4.4, the evidence policy): its module states a
library category (step I9), or it is Lean's toolchain's. A module with no fact (an example, a
fixture, or a client's own module, including the current one) is not library, so its declarations are
evidence. -/
def isLibrary (env : Environment) (n : Name) : Bool :=
  let m := moduleOf env n
  (Cleap.Meta.Inventory.librarySetOf env).contains m || libraryRoots.any (·.isPrefixOf m)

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
    let body ← if bodilessKind env n then pure #[] else bodyUses n
    for c in body ++ ci.type.getUsedConstants do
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
  let some v := (env.find? thm).bind Cleap.Meta.valueOrProof? | return "a theorem about this query"
  let v := v.consumeMData
  let some h := v.getAppFn.consumeMData.constName? | return "a theorem about this query"
  if isLibrary env h && !v.getAppArgs.isEmpty then
    -- Z9: a recognised specialisation is identified by its theorem and its explicit arguments
    -- that are constants (the evidence it is applied to).
    let ty ← inferType (mkConst h ((← getConstInfo h).levelParams.map fun _ => Level.zero))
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
  m!"logic: `{thm}` does not state coverage of `{q}`: coverage is universal over late stages, for every observation of a specification (`Cleap.Bridge.Covered`), for a named finite list of observations (`Cleap.Bridge.CoveredOn`), or for named positives (`Cleap.Bridge.CoveredNamed`), at a named schedule (N2, N3 of doc/TASK-B3.md; Z4 of doc/TASK-B4.md; Y7 of doc/TASK-B6.md); a finite table of rounds is not coverage"


/-! ## Statements read by binder name (step B7, B7.5, Y6)

A registered statement is read through **one checked decoder per family of statements**, by the
binder names of the family's head, not by position. The expected names are a small versioned
interface (`StatementFamily`, version `statementInterfaceVersion`): for each family its head and its
roles, each role with the head constant of its expected type. The decoder checks the head (a family
of the table, else refused: a name alone authorises no registration), finds each role among the
head's binders by name (an inserted implicit argument moves positions and is harmless; a missing or
renamed role is refused, naming it), checks each role's type, and returns the roles by name. A
statement is then **rebuilt** from its roles (`rebuildStatement`) with the query's own instances and
compared definitionally with the registered one. -/

/-- The version of the interface of role names below. A change of a role's name or meaning bumps
it, and the families' heads and the table change together. -/
def statementInterfaceVersion : Nat := 1

/-- A role of a statement: the binder name, and the head constant of its expected type (`none`:
any type, e.g. a function). -/
structure StatementRole where
  name : Name
  typeHead? : Option Name := none
  deriving Inhabited

/-- **A family of statements** (Y6): its head and the roles read from it, by binder name, at a version
of the family's interface (step E5.4, J10: a renamed binder in the head is a new version, with a
table of its own). -/
structure StatementFamily where
  head : Name
  roles : Array StatementRole
  version : Nat := 1
  deriving Inhabited

/-- The claim families of `Cleap.Bridge` and their roles (interface version 1). -/
def claimFamilies : List StatementFamily :=
  let enc : StatementRole := ⟨`a, some `Cleap.Source.Ty⟩
  let ctx : StatementRole := ⟨`S, some `KicsLean.TypingCtx⟩
  let sch : StatementRole := ⟨`sch, some `KicsLean.ISchedule⟩
  let e : StatementRole := ⟨`e, some `Cleap.Source.Tm⟩
  let view : StatementRole := ⟨`view, none⟩
  let prog : StatementRole := ⟨`P, none⟩
  let list : StatementRole := ⟨`L, some `List⟩
  -- The result type of the program, read for its registered encoding.
  let res : StatementRole := ⟨`β, none⟩
  [ ⟨`Cleap.Bridge.Covered, #[res, enc, ctx, sch, e, view, prog], 1⟩,
    ⟨`Cleap.Bridge.CoveredOn, #[res, enc, ctx, sch, e, view, prog, list], 1⟩,
    ⟨`Cleap.Bridge.CoveredNamed, #[res, enc, ctx, sch, e, view, prog, list], 1⟩,
    ⟨`Cleap.Bridge.SourceSound, #[res, enc, ctx, e, view, prog], 1⟩,
    ⟨`Cleap.Bridge.Correct, #[res, enc, ctx, sch, e, view, prog], 1⟩,
    ⟨`Cleap.Bridge.ViewLaws, #[res, enc, ⟨`c, some `Cleap.Source.Ty⟩, ctx, prog, view,
      ⟨`eSup, some `Cleap.Source.Tm⟩, ⟨`eRd, some `Cleap.Source.Tm⟩, ⟨`out, none⟩], 1⟩,
    ⟨`Cleap.Bridge.Lossless, #[enc, ⟨`c, some `Cleap.Source.Ty⟩, ⟨`eSup, some `Cleap.Source.Tm⟩,
      ⟨`eRd, some `Cleap.Source.Tm⟩, ⟨`out, none⟩], 1⟩,
    ⟨`Cleap.Bridge.SourceLevelRaw, #[res, enc, e, ⟨`enc, none⟩, prog], 1⟩ ]

/-- The family of a head, if it is one of the table's (its newest version). -/
def familyOf? (fams : List StatementFamily) (head : Name) : Option StatementFamily :=
  (fams.filter (·.head == head)).foldl (init := none) fun acc f =>
    match acc with
    | some g => if g.version ≥ f.version then some g else some f
    | none => some f

/-- **The family of a head at a version** (step E5.4, J10): an unknown version is refused, naming the
family and the versions the table has; a reader never falls back to another version. -/
def familyAt (fams : List StatementFamily) (head : Name) (version : Nat) : MetaM StatementFamily := do
  let vs := (fams.filter (·.head == head)).map (·.version)
  if vs.isEmpty then
    throwError "logic: `{head}` is not a family of the statement interface"
  let some f := fams.find? fun f => f.head == head && f.version == version
    | throwError "logic: the family `{head}` has no version {version} of its roles (known: {vs}); a statement of an unknown version is not read (J10 of doc/TASK-E5.md)"
  return f

/-- **The facts of a supplied view** (step B5, Y2, Y4), read by binder name since step E5.4 (J10):
version 1 of each family. Only the example (`b`, `w`) or the list (`L`) comes from the theorem; the
rest is rebuilt from the registered laws and compared definitionally. -/
def viewFactFamilies : List StatementFamily :=
  let ctx : StatementRole := ⟨`S, some `KicsLean.TypingCtx⟩
  let prog : StatementRole := ⟨`P, none⟩
  let view : StatementRole := ⟨`view, none⟩
  let e : StatementRole := ⟨`e, some `Cleap.Source.Tm⟩
  [ ⟨`Cleap.Bridge.ViewDefined, #[ctx, prog, view], 1⟩,
    ⟨`Cleap.Bridge.ViewPartialAt, #[ctx, prog, view, ⟨`b, none⟩], 1⟩,
    ⟨`Cleap.Bridge.SpecInhabited, #[e], 1⟩,
    ⟨`Cleap.Bridge.SpecPositives, #[e, ⟨`L, some `List⟩], 1⟩,
    ⟨`Cleap.Bridge.SpecEmpty, #[e], 1⟩,
    ⟨`Cleap.Bridge.LossAt, #[⟨`eSup, some `Cleap.Source.Tm⟩, ⟨`eRd, some `Cleap.Source.Tm⟩,
      ⟨`out, none⟩, ⟨`w, some `Cleap.Source.Val⟩], 1⟩ ]

/-- **The raw route** (step E5.4, J10): a source theorem proved as `SourceLevel.of_raw hS h` lists the
conservation theorem its typing argument `hS` uses (R4 of doc/TASK-B1.md). Read by binder name,
version 1. -/
def rawRouteFamily : StatementFamily :=
  ⟨`Cleap.Bridge.SourceLevel.of_raw, #[⟨`hS, none⟩, ⟨`h, none⟩], 1⟩

/-- The roles of a decoded statement, by name. -/
abbrev Roles := Std.HashMap Name Expr

/-- The role `r` of a decoded statement. -/
def Roles.get! (rs : Roles) (r : Name) : Expr := (Std.HashMap.get? rs r).getD default

/-- The binder names (macro scopes erased) and infos of a head's declared type. The type is not
reduced: a theorem whose conclusion unfolds to a `∀` (`SourceLevel.of_raw`) has only its written
binders. -/
def headBinders (head : Name) : MetaM (Array (Name × BinderInfo)) := do
  let ci ← getConstInfo head
  forallTelescope ci.type fun xs _ => xs.mapM fun x => do
    return ((← x.fvarId!.getUserName).eraseMacroScopes, ← x.fvarId!.getBinderInfo)

/-- **The decoder** (Y6): reads `ty` as a statement of the family `fam`. Refuses another head, an
application with missing arguments, a role that is not a binder of the head (renamed or removed:
named in the message), and a role of an unexpected type. -/
def decodeStatement (fam : StatementFamily) (ty : Expr) : MetaM Roles := do
  let ty := ty.consumeMData
  unless ty.getAppFn.isConstOf fam.head do
    throwError "logic: the statement{indentExpr ty}
is not of the family `{fam.head}` (statement interface version {fam.version}); a statement is read only by its head, never by its binder names alone (Y6 of doc/TASK-B7.md)"
  let bs ← headBinders fam.head
  let args := ty.getAppArgs
  unless args.size == bs.size do
    throwError "logic: the statement{indentExpr ty}
applies `{fam.head}` to {args.size} arguments, not {bs.size}"
  let headTy ← inferType ty.getAppFn
  let mut out : Roles := {}
  for r in fam.roles do
    let some i := bs.findIdx? (·.1 == r.name)
      | throwError "logic: `{fam.head}` has no binder named `{r.name}`, a role of the statement interface (version {fam.version}, roles {", ".intercalate (fam.roles.toList.map (·.name.toString))}): the role was renamed or removed, so the statement is not read (Y6 of doc/TASK-B7.md)"
    if let some h := r.typeHead? then
      let bty ← instantiateForall headTy (args.extract 0 i) >>= fun t => do
        match (← whnf t) with
        | .forallE _ d _ _ => pure d
        | _ => throwError "logic: internal error, `{fam.head}`'s binder `{r.name}` is not a binder"
      unless bty.getAppFn.isConstOf h || (← whnfR bty).getAppFn.isConstOf h do
        throwError "logic: the role `{r.name}` of `{fam.head}` has type{indentExpr bty}
not a `{h}` (statement interface version {fam.version})"
    out := out.insert r.name args[i]!
  return out

/-- Decodes `ty` by whichever family of `fams` its head names, or `none` if it names none. -/
def decodeAny? (fams : List StatementFamily) (ty : Expr) : MetaM (Option (StatementFamily × Roles)) := do
  let ty := ty.consumeMData
  let some h := ty.getAppFn.constName? | return none
  let some fam := familyOf? fams h | return none
  return some (fam, ← decodeStatement fam ty)

/-- **Rebuilds a statement** of the family `fam` from its roles, by binder name (Y6): every role is
placed at its binder; implicit arguments are determined by unification, instance arguments by
`insts` (checked instances, matched by type) or synthesis. -/
def rebuildStatement (fam : StatementFamily) (roles : List (Name × Expr))
    (insts : Array Expr := #[]) : MetaM Expr := do
  let c ← mkConstWithFreshMVarLevels fam.head
  let bs ← headBinders fam.head
  let (xs, bis, _) ← forallMetaTelescopeReducing (← inferType c)
  for (n, v) in roles do
    let some i := bs.findIdx? (·.1 == n)
      | throwError "logic: `{fam.head}` has no binder named `{n}` (statement interface version {fam.version})"
    unless ← isDefEq (← inferType xs[i]!) (← inferType v) do
      throwError "logic: the role `{n}` of `{fam.head}` doesn't take{indentExpr v}"
    xs[i]!.mvarId!.assign v
  for i in [0:xs.size] do
    let m := xs[i]!.mvarId!
    if bis[i]!.isInstImplicit && !(← m.isAssigned) then
      let t ← instantiateMVars (← m.getType)
      let mut done := false
      for inst in insts do
        if !done && (← isDefEq (← inferType inst) t) then m.assign inst; done := true
      unless done do
        let some inst ← synthInstance? t
          | throwError "logic: no instance{indentExpr t}
to rebuild a statement of `{fam.head}`"
        m.assign inst
  let e ← instantiateMVars (mkAppN c xs)
  if e.hasExprMVar then
    throwError "logic: a statement of `{fam.head}` is not determined by its roles{indentExpr e}"
  return e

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
    if let some v := ((← getEnv).find? thm).bind Cleap.Meta.valueOrProof? then
      let v := v.consumeMData
      -- The typing argument `hS`, read by binder name (step E5.4, J10).
      -- A proof by the raw route that the decoder can't read is refused, not skipped.
      if v.isAppOf rawRouteFamily.head then
        let r ← decodeStatement rawRouteFamily v
        for n in ← conservationOf (r.get! `hS) do ev := push ev n
  return ev

/-- The family of a head of the claim table. -/
def claimFamily (head : Name) : StatementFamily := (familyOf? claimFamilies head).get!

/-- The key of the registered laws of a supplied view of `q` (step B4, Z7). -/
def viewKey (q : Name) : Name := q ++ `viewLaws

/-- The key of the registered converse of a supplied view of `q` (step B4, Z7). -/
def losslessKey (q : Name) : Name := q ++ `viewLossless

/-- The roles `(S, P, view, eSup, eRd, out)` of a `Cleap.Bridge.ViewLaws` statement, by name. -/
def viewLawsArgs? (ty : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
  unless ty.consumeMData.isAppOf `Cleap.Bridge.ViewLaws do return none
  let r ← decodeStatement (claimFamily `Cleap.Bridge.ViewLaws) ty
  return some (r.get! `S, r.get! `P, r.get! `view, r.get! `eSup, r.get! `eRd, r.get! `out)

/-- The roles `(eSup, eRd, out)` of a `Cleap.Bridge.Lossless` statement, by name. -/
def losslessArgs? (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  unless ty.consumeMData.isAppOf `Cleap.Bridge.Lossless do return none
  let r ← decodeStatement (claimFamily `Cleap.Bridge.Lossless) ty
  return some (r.get! `eSup, r.get! `eRd, r.get! `out)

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
  let some (_, _, view, eSup, eRd, out) ← viewLawsArgs? (← thmType laws)
    | throwError "logic: internal error, `{laws}` does not state `ViewLaws`"
  let ctx := Lean.mkConst (q ++ `ctx)
  -- The example or the list, by binder name (step E5.4, J10).
  let r ← decodeStatement (← familyAt viewFactFamilies h 1) ty
  let mk (n : Name) (xs : Array Expr) : MetaM Expr := do
    try mkAppM n xs catch e =>
      throwError "logic: the fact `{thm}` cannot be stated for `{q}` with its own instances: {e.toMessageData}"
  match h with
  | `Cleap.Bridge.ViewDefined =>
    return some (domainKey q, "view domain", ← mk h #[ctx, P, view])
  | `Cleap.Bridge.ViewPartialAt =>
    return some (domainKey q, "view domain", ← mk h #[ctx, P, view, r.get! `b])
  | `Cleap.Bridge.SpecInhabited | `Cleap.Bridge.SpecEmpty =>
    return some (specFactKey q, "specification fact", ← mk h #[eSup])
  | `Cleap.Bridge.SpecPositives =>
    if ← isEmptyListE (r.get! `L) then
      throwError "logic: `{thm}` names no observation: an empty list is no evidence that the specification is inhabited"
    return some (specFactKey q, "specification fact", ← mk h #[eSup, r.get! `L])
  | _ =>
    return some (lossKey q, "strict loss", ← mk h #[eSup, eRd, out, r.get! `w])

/-- **A replacement of the laws of a supplied view** (Y6; Codex on PR 158): the converse, the facts
of the view and the claims of the supplied specification were checked against the laws they were
registered with, so a replacement that changes the view, the supplied specification or the
projection is refused while any of them is registered. -/
def checkLawsReplacement (thm q : Name) (view eSup out : Expr) : MetaM Unit := do
  let env ← getEnv
  let some old := slotFind env (viewKey q) | return
  let some (_, _, view', eSup', _, out') ← viewLawsArgs? (← thmType old)
    | throwError "logic: internal error, `{old}` does not state `ViewLaws`"
  if (← isDefEq view view') && (← isDefEq eSup eSup') && (← isDefEq out out') then return
  let mut deps : Array Name := #[]
  for key in [losslessKey q, domainKey q, specFactKey q, lossKey q] do
    if let some t := slotFind env key then deps := deps.push t
  for k in coveredKeys env q ++ soundKeys env q do
    if let some t := slotFind env k then
      let some (_, r) ← decodeAny? claimFamilies (← thmType t) | continue
      if ← isDefEq (r.get! `e) eSup' then deps := deps.push t
  unless deps.isEmpty do
    throwError "logic: `{thm}` replaces the laws `{old}` with another view, supplied specification or projection, but {", ".intercalate (deps.toList.map fun t => s!"`{t}`")} were checked against `{old}` and would no longer be about the registered laws; a replacement keeps the view, the supplied specification and the projection while these are registered (Y6 of doc/TASK-B5.md)"

/-- The roles of the arguments of `Cleap.Bridge.SourceLevelA` (step B8, C2; Fable's ruling 1): the
context, the reading (the term and its source type), the encoding, the program (and its type), the
instances (the answer type and the joint semantics). -/
def sourceLevelARoles : List (String × List Nat) :=
  [("the context", [4]), ("the reading", [3, 5]), ("the encoding", [6]),
   ("the program", [0, 7]), ("the instances", [1, 2])]

/-- Two argument lists shown side by side: plainly, or, when their plain forms print alike, with
explicit arguments and instances (`pp.explicit`), or failing that every detail (`pp.all`). -/
def showArgs (g w : Array Expr) : MetaM (MessageData × MessageData) := do
  let render (opts : Options → Options) (es : Array Expr) : MetaM Format :=
    withOptions opts do
      return Format.joinSep (← es.toList.mapM ppExpr) Format.line
  for opts in [id, (Lean.pp.explicit.set · true), (Lean.pp.all.set · true)] do
    let fg ← render opts g
    let fw ← render opts w
    if fg.pretty != fw.pretty then return (.ofFormat fg, .ofFormat fw)
  return (.ofFormat (← render id g), .ofFormat (← render id w))

/-- Why two statements can't be compared role by role (W6 of doc/TASK-E9.md): the theorem's type
is not an application of a constant; the two have different heads; or one head is applied to
different numbers of arguments. -/
inductive StmtMismatch where
  | noHead
  | heads (got : Name) (want : Option Name)
  | arity (head : Name) (got want : Nat)
  deriving Inhabited, BEq, Repr

/-- The line that says why the roles of two statements couldn't be recovered. -/
def StmtMismatch.describe : StmtMismatch → MessageData
  | .noHead => m!"the theorem's type is not an application of a constant"
  | .heads g (some w) => m!"the statements have different heads: `{g}` in the theorem's type, `{w}` rebuilt here"
  | .heads g none => m!"the statements have different heads: `{g}` in the theorem's type, and the one rebuilt here is not an application of a constant"
  | .arity h g w => m!"the statements apply the head `{h}` to different numbers of arguments: {g} in the theorem's type, {w} rebuilt here"

/-- **Which parts of two statements differ, read from the theorem's own type** (E8.4, H6 of
doc/TASK-E8.md; step B8, C2). `got` is the type of the theorem already checked (a registration, a
derived claim), `want` the statement rebuilt here from the query and the instances selected here.
When both apply one head to the same number of arguments, every role whose arguments are not
definitionally equal is named, with those of its arguments that differ in `got` beside those in `want`. The roles are
`roles` when given (groups of argument positions), else one per argument, named by the head's
binder. Diagnostic only: whether a statement is accepted is decided by comparing the whole
statements, never by this. An error when the two are not applications of one head, the same number
of times (the roles can't then be recovered from the type), saying which (W6 of doc/TASK-E9.md). -/
def statementDiff (got want : Expr) (roles? : Option (List (String × List Nat)) := none) :
    MetaM (Except StmtMismatch (List (String × MessageData × MessageData))) := do
  let g := got.consumeMData
  let w := want.consumeMData
  let some h := g.getAppFn.consumeMData.constName? | return .error .noHead
  unless w.getAppFn.consumeMData.isConstOf h do
    return .error (.heads h w.getAppFn.consumeMData.constName?)
  unless g.getAppNumArgs == w.getAppNumArgs do
    return .error (.arity h g.getAppNumArgs w.getAppNumArgs)
  let ga := g.getAppArgs
  let wa := w.getAppArgs
  let roles ← match roles? with
    | some rs => pure rs
    | none => do
      let mut names : Array Name := #[]
      let mut ty := (← getConstInfo h).type
      while ty.isForall do
        names := names.push ty.bindingName!
        ty := ty.bindingBody!
      pure <| (List.range ga.size).map fun i =>
        (s!"`{(names[i]?.getD (.mkSimple s!"arg{i}")).eraseMacroScopes}`", [i])
  let mut out : List (String × MessageData × MessageData) := []
  for (label, is) in roles do
    -- Only the arguments of the role that differ are shown.
    let ds ← is.filterM fun i => return !(← withNewMCtxDepth (isDefEq ga[i]! wa[i]!))
    unless ds.isEmpty do
      let (sg, sw) ← showArgs (ds.toArray.map (ga[·]!)) (ds.toArray.map (wa[·]!))
      out := out ++ [(label, sg, sw)]
  return .ok out

/-- The parts of a joint source statement that differ (`statementDiff` with the roles of
`SourceLevelA`), by name only; `none` when either is not a `SourceLevelA` application of eight
arguments. -/
def sourceLevelADiff (got want : Expr) : MetaM (Option (List String)) := do
  unless got.consumeMData.isAppOfArity `Cleap.Bridge.SourceLevelA 8 &&
      want.consumeMData.isAppOfArity `Cleap.Bridge.SourceLevelA 8 do
    return none
  return (← statementDiff got want sourceLevelARoles).toOption.map (·.map (·.1))

/-- **The lines a refusal adds when a statement differs from the one rebuilt here** (E8.4, H6, H7):
which parts differ, each with its arguments in the theorem's type (`got`) beside the ones rebuilt
here (`want`). Where an encoding or an instance differs, the line says that two that agree as
functions still differ, and that a transport theorem is the way across: nothing is transported
automatically. When the parts can't be recovered from the type, the line says why (different heads,
or different numbers of arguments) and shows the theorem's whole type; the caller shows the whole
statement rebuilt here (W6 of doc/TASK-E9.md). -/
def statementDiffLines (got want : Expr) (roles? : Option (List (String × List Nat)) := none) :
    MetaM MessageData := do
  match ← statementDiff got want roles? with
  | .error why =>
    return m!"\nthe parts can't be compared: {why.describe}; the theorem's whole type:{indentExpr got}"
  | .ok [] => return m!"\ndiffers in: no single component (the statements differ as a whole)"
  | .ok ds =>
    let mut msg := m!"\ndiffers in: {", ".intercalate (ds.map (·.1))}"
    for (label, g, w) in ds do
      msg := msg ++ m!"\n{label}, in the theorem's type:{indentD g}\nand rebuilt here:{indentD w}"
    let instanceLike := ds.any fun (l, _, _) =>
      l == "the encoding" || l == "the instances" || l.startsWith "`inst"
    if instanceLike then
      msg := msg ++ m!"\nTwo encodings or instances that agree as functions are still different \
        statements: a transport theorem from the checked statement to this one is the way across; \
        nothing is transported automatically (H7 of doc/TASK-E8.md)."
    return msg

/-- The line a refusal adds when a joint source statement differs from the fixed one (C2; E8.4). -/
def sourceDiffLine (got want : Expr) : MetaM MessageData := do
  if got.consumeMData.isAppOfArity `Cleap.Bridge.SourceLevelA 8 &&
      want.consumeMData.isAppOfArity `Cleap.Bridge.SourceLevelA 8 then
    statementDiffLines got want sourceLevelARoles
  else statementDiffLines got want

/-- **Registers the laws of a supplied view** (step B4, Z6, Z7; `@[logic_view q]`): a theorem
`ViewLaws q.ctx P view eSup (source% q) out` about `q`'s program and its reader's term, or, once
those are registered, the converse `Lossless eSup (source% q) out` for the same specification and
projection. -/
def registerView (thm q : Name) (replaces? : Option Name := none) : MetaM Unit := do
  let ty ← thmType thm
  let some P ← programOf q
    | throwError "logic: `{q}` has parameters, so it has no program to state the laws of a view of"
  if let some (S, P', _, _, eRd, _) ← viewLawsArgs? ty then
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
    let some (_, _, view, eSup, _, out) ← viewLawsArgs? ty | unreachable!
    let β ← instantiateMVars ((← decodeStatement (claimFamily `Cleap.Bridge.ViewLaws) ty).get! `β)
    let (inst, a) ← faithfulOf β
    let expected ← try
        rebuildStatement (claimFamily `Cleap.Bridge.ViewLaws)
          [(`a, a), (`S, mkConst ctx), (`P, P), (`view, view), (`eSup, eSup), (`eRd, er),
            (`out, out)] #[inst]
      catch e =>
      throwError "logic: the laws of a view cannot be stated for `{q}` with its own instances: {e.toMessageData}"
    unless ← isDefEq ty expected do
      throwError m!"logic: `{thm}` states the laws of a view with other instances or another encoding than `{q}`'s program and its registered encoding; expected{indentExpr expected}{← statementDiffLines ty expected}"
    if replaces?.isSome then checkLawsReplacement thm q view eSup out
    claimSlot q "view laws" (viewKey q) thm replaces?
    modifyEnv fun env => capabilityExt.addEntry env (viewKey q, thm)
    return
  if let some (eSup, eRd, out) ← losslessArgs? ty then
    let some laws := slotFind (← getEnv) (viewKey q)
      | throwError "logic: `{thm}` is a converse, but `{q}` has no registered laws of a supplied view to be the converse of (register `ViewLaws` first)"
    let some (_, _, _, eSup', eRd', out') ← viewLawsArgs? (← thmType laws)
      | throwError "logic: internal error, `{laws}` does not state `ViewLaws`"
    unless (← isDefEq eSup eSup') && (← isDefEq eRd eRd') && (← isDefEq out out') do
      throwError "logic: `{thm}` is the converse for another specification, reader's term or projection than `{laws}`'s"
    -- Step B6 (Y7): the converse is a fact of the view, read at use; the claims don't copy it,
    -- so it may come after them (in a later module).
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

/-! ## Ownership where a query selects its runtime instances (step B7, B7.6, Y7)

When a claim about `q` is generated or registered, the instances its statements select for `q`'s
result type (the six claim instances: `NonDet`, `Normalize`, `Semantics`, `Simulates`, `TermTyping`,
`BranchTerm`) are **collected**, with every constant they are built from, so transported instances are
looked through. Two checks follow:

* **the probe**: the bound proof `q.bbranching`, which the coverage route consumes, must state its
  bound for the same probe, the `BranchTerm` instance the search uses (the same declarations);
* **the owner**: a constant of an owned lift (`T.L.…` for a type of `liftOwners`) among the selected
  declarations must come from one of the owner's modules.

A local experiment (an instance declared in a test, a bound proved under another probe) is allowed
until it enters a public claim: only generation and registration of a claim check.

The selection is not kept (step E7.5, doc/TASK-E7.md M6). Step B7 recorded it in an extension that no
check, reader or client read (REPORT-E6 F9). What an elaborated claim used is in its statement: the
claim's type names the instances, and the kernel checked the proof against exactly those. A record of
the constants they are built from, a flat list, could not say which instance filled which role, and a
drift check would compare it with a re-synthesis that the check above already performs at every
generation and registration. -/

/-- The six claim instances for the result type `α` of `q`'s program, with the value type. -/
def claimInstances (α : Expr) : MetaM (Array (Name × Expr)) := do
  let β ← mkFreshExprMVar (mkSort Level.one)
  let get (c : Name) (args : Array Expr) : MetaM (Name × Expr) := do
    -- The class applied to its explicit arguments, its own instance parameters synthesized.
    let arity ← forallTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels c))
      fun xs _ => pure xs.size
    let t ← mkAppOptM c (args.map some ++ Array.replicate (arity - args.size) none)
    let some i ← synthInstance? t
      | throwError "logic: no instance{indentExpr (← instantiateMVars t)}\nfor the claims of a query whose result type is{indentExpr α}"
    return (c, ← instantiateMVars i)
  let sem ← get ``KicsLean.Semantics #[α, β]
  let β ← instantiateMVars β
  return #[← get ``KicsLean.NonDet #[α], ← get ``KicsLean.Normalize #[α], sem,
    ← get ``KicsLean.Simulates #[α, β], ← get ``KicsLean.TermTyping #[α, β],
    ← get ``KicsLean.BranchTerm #[α, β]]

/-- **Y7's check** for `q`: collects the selected declarations and checks the bound proof's probe and
the owner of the head lift. Returns the selected declarations. A query with parameters is skipped
(it has no single program). -/
def checkSelectedInstances (q : Name) : MetaM (Array Name) := do
  let some P ← programOf q | return #[]
  let α ← forallTelescopeReducing (← inferType P) fun _ r => whnfR r
  let insts ← claimInstances α
  let mut selected : Array Name := #[]
  for (c, i) in insts do
    for n in ← instanceConsts s!"`{c}` instance" i do
      unless selected.contains n do selected := selected.push n
  -- Through transported instances: the declarations of the head lift that the selected ones are
  -- built from (an instance by `Transport.simulates T.L.refIso …` brings `T.L.refIso`, …).
  let env ← getEnv
  if let some head := α.getAppFn.constName? then
    let mut work := selected.filter (head.isPrefixOf ·)
    while !work.isEmpty do
      let n := work.back!
      work := work.pop
      if bodilessKind env n then continue
      for c in ← bodyUses n do
        if head.isPrefixOf c && !selected.contains c then
          selected := selected.push c
          work := work.push c
  -- The probe of the bound proof (O7): the `BranchTerm` instance of `q.bbranching`'s statement.
  if let some ci := env.find? (q ++ `bbranching) then
    -- Not reducing: `BBranching` itself unfolds to a universal statement.
    let body ← forallTelescope ci.type fun _ b => instantiateMVars b
    unless body.consumeMData.isAppOf ``KicsLean.BBranching do
      throwError "logic: `{q ++ `bbranching}` does not state a branching bound (`KicsLean.BBranching`) of every run of `{q}`{indentExpr body}"
    let body := body.consumeMData
    do
      let some (_, searchProbe) := insts.find? (·.1 == ``KicsLean.BranchTerm) | unreachable!
      let mut boundProbe? : Option Expr := none
      for a in body.getAppArgs do
        if (← instantiateMVars (← inferType a)).isAppOf ``KicsLean.BranchTerm then boundProbe? := some a
      if let some boundProbe := boundProbe? then
        let sc ← instanceConsts "search's probe" searchProbe
        let bc ← instanceConsts "bound proof's probe" boundProbe
        unless bc.all sc.contains && sc.all bc.contains do
          throwError "logic: the bound proof `{q ++ `bbranching}` is stated for the probe{indentExpr boundProbe}\nbut the search of `{q}`'s claims uses the probe{indentExpr searchProbe}\nso the bound is not about the search (Y7 of doc/TASK-B7.md)"
  -- The owner of the head lift, through transported instances: each selected instance of an owned
  -- lift is the owner's, and so is every declaration of the lift it is built from.
  for o in liftOwners do
    let L := liftedTypeName o.type
    if α.getAppFn.isConstOf L then
      for (c, i) in insts do
        if let some h := i.getAppFn.constName? then
          let m? := moduleOf? env h
          unless m?.any o.modules.contains do
            throwError "logic: the claims of `{q}` select the `{c}` instance `{h}` of the owned lift `{L}` from {match m? with | some m => m!"the module `{m}`" | none => m!"this module"}, outside its owner's modules ({o.modules}); a local experiment may declare it, a claim may not use it (Y7 of doc/TASK-B7.md)"
    for n in selected do
      if L.isPrefixOf n && n != L then
        match moduleOf? env n with
        | some m =>
          unless o.modules.contains m do
            throwError "logic: the claims of `{q}` select `{n}`, a declaration of the owned lift `{L}`, from the module `{m}`, outside its owner's modules ({o.modules}); import the owner `{o.publicModule}` instead (Y7 of doc/TASK-B7.md)"
        | none =>
          throwError "logic: the claims of `{q}` select `{n}`, a declaration of the owned lift `{L}`, declared in this module, outside its owner's modules ({o.modules}); a local experiment may use it, a claim may not (Y7 of doc/TASK-B7.md)"
  return selected

/-- `#logic_instances q`: Y7's check, run alone; prints the selected declarations. -/
elab "#logic_instances " id:ident : command => liftTermElabM do
  let q := (← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))).getPrefix
  let sel ← checkSelectedInstances q
  logInfo m!"{q}: the claim instances select {sel.size} declarations; the bound proof's probe is the search's; no owned lift outside its owner"

/-! ## Instances on owned lifts, independent of claims (step E5.2, J4–J6)

Y7's check sees the instances today's claims select. A competing instance of a library class on an
owned lift, declared outside the owner and selected by no present claim, can still be selected in
another client (REPORT-P8 F8; J5). **The owner scan** lists, for each lift of `liftOwners`, every
instance of a library class whose class arguments include an application of that lift (the head of
an argument is the lift), with its module and its scope:

* **global**: exported; flagged when its module is not one of the owner's modules;
* **scoped** (to a namespace): exported, active wherever the namespace is opened; flagged the same
  way, and told apart in the report;
* **local** (`local instance`, `attribute [local instance]`): this module's section only, so it
  cannot reach another client; reported, never flagged.

**The owner's bridge part** (step G6.3, Fable's ruling; an amendment of J4 for review): an exported
instance from one of the owner's `bridgeModules` is not flagged when its class is declared in a
reusable-bridge module of the inventory (the proof-side `HoleScalar` of the pair readers); it is
reported as the owner's bridge part. An instance of any other library class there is flagged as
before, and a `bridgeModules` entry that is not a reusable-bridge module fails the scan.

**Library classes, runtime and bridge** (step E10.4, A6 of doc/TASK-E10.md): a *library class* is a
class declared in a library module of the inventory (not the toolchain); it is a **bridge class** when
that module is a reusable-bridge module (the proof side, such as `HoleScalar`), and a **runtime class**
otherwise (the search's classes, such as `NonDet` or `Simulates`). Only a bridge class may have an
instance in the owner's bridge part; the report counts the two kinds apart and names each finding's
kind. (Until step E10 the scan called every library class a "runtime class".) The
scan reads the instance extension's entries module by module (so scoped instances of imported modules,
inactive here, are seen), and this module's entries. Where two clients can't share one environment,
the scan runs in each and the union is reported (`lake exe coverage`, J6). Both other checks stay:
the import check of the owner's internal modules (CO1) and Y7's (J5). -/

/-- The scope of an instance found by the owner scan. -/
inductive InstScope where
  | global
  | «scoped» (ns : Name)
  | «local»
  deriving Inhabited, BEq, Repr

/-- How a scope is written. -/
def InstScope.describe : InstScope → String
  | .global => "global"
  | .scoped ns => s!"scoped (namespace `{ns}`)"
  | .local => "local"

/-- One instance the owner scan found. -/
structure OwnerFinding where
  inst : Name
  cls : Name
  lift : Name
  /-- The declaring module; `none` for the current one. -/
  module : Option Name
  scope : InstScope
  /-- Exported from a module outside the owner's: a violation. -/
  flagged : Bool
  /-- Exported from the owner's bridge part, for a bridge-declared class (step G6.3). -/
  bridgePart : Bool := false
  /-- The class is a bridge class (declared in a reusable-bridge module), not a runtime class
  (step E10.4, A6). -/
  bridgeClass : Bool := false
  deriving Inhabited, Repr

/-- How a finding is written. -/
def OwnerFinding.describe (f : OwnerFinding) (here : Name) : String :=
  s!"{if f.flagged then "OUTSIDE THE OWNER" else if f.scope matches .local then "local, not flagged" else if f.bridgePart then "owner's bridge part" else "owner's"}: `{f.inst}`, a {f.scope.describe} instance of the {if f.bridgeClass then "bridge" else "runtime"} class `{f.cls}` for the owned lift `{f.lift}`, from the module `{f.module.getD here}`"

/-- The instances of an environment: name, declaring module (`none`: this one), scope. -/
def instancesWithScope (env : Environment) : Array (Name × Option Name × InstScope) := Id.run do
  let ext := Meta.instanceExtension.ext
  let mut out : Array (Name × Option Name × InstScope) := #[]
  for h : i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    for e in PersistentEnvExtension.getModuleEntries ext env i do
      match e with
      | .global ie => if let some n := ie.globalName? then out := out.push (n, some m, .global)
      | .scoped ns ie => if let some n := ie.globalName? then out := out.push (n, some m, .scoped ns)
  let st := ext.getState env
  let mut seen : NameSet := {}
  for e in st.newEntries do
    match e with
    | .global ie => if let some n := ie.globalName? then
        out := out.push (n, none, .global); seen := seen.insert n
    | .scoped ns ie => if let some n := ie.globalName? then
        out := out.push (n, none, .scoped ns); seen := seen.insert n
  -- Local instances: active in this scope, declared here, exported by no entry.
  if let some top := st.stateStack.head? then
    for (n, ie) in top.state.instanceNames.toList do
      if ie.attrKind == .local && (env.getModuleIdxFor? n).isNone && !seen.contains n then
        out := out.push (n, none, .local)
  return out

/-- **The owner scan's decision** for one instance (J4; step G6.3): `(flagged, bridgePart)` for an
instance declared in `home`, of the given scope, whose class is or isn't declared in a reusable-bridge
module. Pure, so its cases are tested without declaring a bad instance (`Cleap/Bridge/G6Tests.lean`). -/
def ownerDecision (o : LiftOwner) (home : Name) (scope : InstScope) (bridgeClass : Bool) :
    Bool × Bool :=
  let bridgePart := !o.modules.contains home && o.bridgeModules.contains home && bridgeClass
  (!(scope matches .local) && !o.modules.contains home && !bridgePart, bridgePart)

/-- **The owner scan** (J4): every instance of a library class on an owned lift, flagged when exported
from a module outside its owner's. Sorted by instance name. -/
def ownerScan : MetaM (Array OwnerFinding) := do
  let env ← getEnv
  let lib := Cleap.Meta.Inventory.librarySetOf env
  -- The reusable-bridge modules, from each module's own fact (step I9). A bridge part that isn't
  -- imported contributes no instance; one that is imported must state category bridge. That every
  -- listed bridge part is a bridge module of the list is checked statically by `lake exe audit`.
  let bridge : NameSet := env.header.moduleNames.foldl (init := {}) fun s m =>
    if Cleap.Meta.Inventory.categoryOf? env m == some .bridge then s.insert m else s
  for o in liftOwners do
    for m in o.bridgeModules do
      if env.header.moduleNames.contains m && !bridge.contains m then
        throwError "owner scan: `{m}`, listed as the bridge part of the owner of `{o.type}`, is not a reusable-bridge module of the inventory (step G6.3)"
  -- A library class (step E10.4, A6): a bridge class or a runtime class, told apart below.
  let isLibraryClass (c : Name) : Bool :=
    isClass env c && (moduleOf? env c).any lib.contains
  let isBridgeClass (c : Name) : Bool := (moduleOf? env c).any bridge.contains
  let mut out : Array OwnerFinding := #[]
  for (n, m?, scope) in instancesWithScope env do
    let some ci := env.find? n | continue
    let (cls?, heads) ← forallTelescopeReducing ci.type fun _ b => do
      let b ← whnfR b
      -- Each argument is normalised too: an instance on a reducible alias of an owned lift
      -- (`abbrev BB := Prod.L Bool.L Bool.L`) is an instance on the lift.
      let args ← b.getAppArgs.mapM fun a => return (← whnfR a).getAppFn.constName?
      return (b.getAppFn.constName?, args.filterMap id)
    let some cls := cls? | continue
    unless isLibraryClass cls do continue
    for o in liftOwners do
      let L := liftedTypeName o.type
      if heads.contains L then
        let home := m?.getD env.mainModule
        let bridgeClass := isBridgeClass cls
        let (flagged, bridgePart) := ownerDecision o home scope bridgeClass
        let f : OwnerFinding :=
          { inst := n, cls, lift := L, module := m?, scope, flagged, bridgePart, bridgeClass }
        out := out.push f
  return out.qsort (·.inst.lt ·.inst)

/-- `#logic_owner_scan`: the owner scan of this environment; fails on an instance outside its owner. A failure names
the instances outside and doesn't say how many others are in scope, which depends on the imports (step I14, E9).
`#logic_owner_scan all` also lists the owner's own instances. -/
elab "#logic_owner_scan" all:(&" all")? : command => liftTermElabM do
  let fs ← ownerScan
  let here := (← getEnv).mainModule
  let bad := fs.filter (·.flagged)
  let shown := if all.isSome then fs else fs.filter fun f => f.flagged || f.scope matches .local
  let lines := shown.toList.map (·.describe here)
  let nb := (fs.filter (·.bridgeClass)).size
  if bad.isEmpty then
    let head := s!"owner scan: {fs.size} instances of library classes on owned lifts ({fs.size - nb} runtime, {nb} bridge), 0 outside their owner"
    logInfo (String.intercalate "\n" (head :: lines))
  else
    let head := s!"owner scan: {bad.size} instances of library classes on owned lifts are outside their owner (J4 of doc/TASK-E5.md)"
    throwError (String.intercalate "\n" (head :: lines))

/-- **Registers coverage or source soundness** (N2–N4 of doc/TASK-B3.md; Z2, Z4, Z7 of
doc/TASK-B4.md): checks `thm` against the statement of `q`, reads its specification and scope, and
records them with the evidence. A supplied specification needs the registered laws of its view,
whose evidence joins the claim's. -/
def registerSpecClaim (thm q : Name) (c : Capability) (replaces? : Option Name := none)
    (origin : Option Name := none) : MetaM Unit := do
  let env ← getEnv
  let some P ← programOf q
    | throwError "logic: `{q}` has parameters, so it has no program to state `{c.name}` of"
  let needed := if c == .covered then `Cleap.Bridge.Covered else `Cleap.Bridge.SourceSound
  unless env.contains needed do
    throwError "logic: the capability `{c.name}` needs `{needed}` (import the bridge)"
  -- The context is the generated one; neither claim needs a typing proof of its own.
  let ctx ← requireCtx s!"`{c.name}`" q
  -- Step B7 (Y7): the instances the claim selects, recorded and checked.
  discard <| checkSelectedInstances q
  let ty ← thmType thm
  -- form: 0 every observation, 1 a named list, 2 named positives; sound: 0. Read by binder name
  -- (step B7, Y6): only a family of the table is read; a statement with the expected names and
  -- another head is not.
  let heads := if c == .covered then
      [(`Cleap.Bridge.Covered, 0), (`Cleap.Bridge.CoveredOn, 1), (`Cleap.Bridge.CoveredNamed, 2)]
    else [(`Cleap.Bridge.SourceSound, 0)]
  let some (head, form) := heads.find? (ty.getAppFn.isConstOf ·.1)
    | if c == .covered then throwError (notCoverageMsg thm q)
      else throwError "logic: `{thm}` does not state source soundness of `{q}` (`Cleap.Bridge.SourceSound`: every candidate of every round of every schedule represents only observations of the specification, Z2 of doc/TASK-B4.md)"
  let roles ← decodeStatement (claimFamily head) ty
  let scopeList? : Option Expr := if form == 0 then none else some (roles.get! `L)
  let (a, β, S, e, view, P') :=
    (roles.get! `a, roles.get! `β, roles.get! `S, roles.get! `e, roles.get! `view, roles.get! `P)
  unless ← isDefEq S (mkConst ctx) do
    throwError "logic: `{thm}` states `{c.name}` in another typing context than `{ctx}`"
  unless ← isDefEq P' P do
    throwError "logic: `{thm}` states `{c.name}` of another program than `{q}`'s{indentExpr P}"
  -- Step B6 (Y7): coverage at any named schedule, each schedule its own slot; the stated schedule is
  -- the one readers use when no schedule is asked for.
  let sched ← if c == .covered then
      match (roles.get! `sch).consumeMData.constName? with
      | some n => pure n
      | none => throwError "logic: `{thm}` states coverage at an unnamed schedule{indentExpr (roles.get! `sch)}\ncoverage is registered at a schedule declared by name, which keys its slot (Y7 of doc/TASK-B6.md)"
    else pure .anonymous
  -- Z4: an empty list promises nothing, and is refused.
  if let some L := scopeList? then
    if ← isEmptyListE L then
      throwError "logic: `{thm}` names no observation: an empty list promises nothing, so it is refused (Z4 of doc/TASK-B4.md)"
  -- The whole statement, rebuilt with the query's own instances (Codex on PR 134): only the
  -- specification, its view and the list of observations come from the theorem.
  -- Rebuilt by binder name from the roles (Y6), the rest by unification and synthesis.
  let expected ← rebuildStatement (claimFamily head)
    ([(`S, Lean.mkConst ctx), (`e, e), (`view, view), (`P, P)] ++
      (if c == .covered then [(`sch, Lean.mkConst sched)] else []) ++
      (match scopeList? with | some L => [(`L, L)] | none => []))
  unless ← isDefEq ty expected do
    throwError m!"logic: `{thm}` states `{c.name}` with other instances than `{q}`'s program uses; expected{indentExpr expected}{← statementDiffLines ty expected}"
  -- The specification (N4): the reader's term and the registered encoding, else supplied for an
  -- observation of several values.
  let reader ← readerTerm? q
  -- The checked encoding's instance and the reader's instances are evidence too (R4 of
  -- doc/TASK-B1.md; Codex on PR 134): the view may unfold to the encoding without naming them.
  let scalar? : Option (Array Name) ← match reader with
    | .ok (er, choices) =>
      (do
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
  -- specification and view. The converse and the other facts are read at use (Y7 of
  -- doc/TASK-B6.md), not copied here.
  let mut laws := Name.anonymous
  let mut lawsEv : Array Name := #[]
  if supplied then
    let some l := slotFind env (viewKey q)
      | throwError "logic: `{thm}` states `{c.name}` of a supplied specification, and `{q}` has no registered laws of its view (`@[logic_view {q}]` on a `Cleap.Bridge.ViewLaws` theorem: projection, anchoring and correspondence, Z6 and Z7 of doc/TASK-B4.md)"
    let some (_, _, view', eSup', _, _) ← viewLawsArgs? (← thmType l)
      | throwError "logic: internal error, `{l}` does not state `ViewLaws`"
    unless (← isDefEq view view') && (← isDefEq e eSup') do
      throwError "logic: `{thm}` states `{c.name}` of another specification or view than the registered laws `{l}` are about"
    laws := l
    -- The checked encoding the laws' projection is about is evidence too (R4; Codex on PR 146).
    let (inst, _) ← faithfulOf β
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
  unless laws.isAnonymous do
    let (h', g') ← claimEvidence laws q
    for n in h' do unless hand.contains n || gen.contains n do hand := hand.push n
    for n in g' do unless hand.contains n || gen.contains n do gen := gen.push n
  let kind ← evidenceKind thm
  let key := if c == .covered then coveredKey q supplied form sched else soundKey q supplied
  claimSlot q (slotLabel q key) key thm replaces?
  modifyEnv fun env => capabilityExt.addEntry env (key, thm)
  modifyEnv fun env => registrationExt.addEntry env (recordKey key thm, { statement := ty, evidence := hand ++ gen })
  modifyEnv fun env => claimExt.addEntry env (recordKey key thm,
    { generated := gen, byHand := hand, kind, spec, scope,
      schedule := sched, supplied, universal := form == 0, positives := form == 2,
      viewLaws := laws })
  if let some cmd := origin then recordRegOrigin key thm cmd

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
  let some (_, _, view, eSup, eRd, out) ← viewLawsArgs? (← thmType laws)
    | throwError "logic: internal error, `{laws}` does not state `ViewLaws`"
  if let some t := slotFind env (losslessKey q) then
    let some (e1, e2, o) ← losslessArgs? (← thmType t) | staleFact t laws q
    unless (← isDefEq e1 eSup) && (← isDefEq e2 eRd) && (← isDefEq o out) do staleFact t laws q
  for key in [domainKey q, specFactKey q, lossKey q] do
    if let some t := slotFind env key then
      let ty ← thmType t
      let some (_, _, expected) ← viewFactStatement? t q P ty | staleFact t laws q
      unless ← isDefEq ty expected do staleFact t laws q
  for k in coveredKeys env q ++ soundKeys env q do
    if let some t := slotFind env k then
      if let some (_, r) ← decodeAny? claimFamilies (← thmType t) then
        let (e, v) := (r.get! `e, r.get! `view)
        -- A claim of the reader's term doesn't depend on the laws.
        unless ← isDefEq e eRd do
          unless (← isDefEq e eSup) && (← isDefEq v view) do staleFact t laws q

/-- What every reader of `q`'s registrations checks first (Y6): no slot in conflict, and the
registrations that depend on the view's laws agree with them. -/
def checkReadable (q : Name) : MetaM Unit := do
  checkSlots q
  checkViewDeps q

/-- Checks that `thm` proves the capability `c` of `q`, and registers it (K2). -/
def registerCapability (thm q : Name) (c : Capability) (replaces? : Option Name := none)
    (origin : Option Name := none) : MetaM Unit := do
  if c == .covered || c == .sound then return ← registerSpecClaim thm q c replaces? origin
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
      throwError m!"logic: `{thm}` does not state the capability `source` of `{q}`: the statement is fixed, with the context `{q}.ctx`, the term `source% {q}` and the registered encoding (doc/TASK-S3.md, G1; step N2); expected{indentExpr stmt}\nA theorem about another term or encoding registers as `paired`; an equivalence with `source% {q}` gives the fixed statement (`Cleap.Bridge.SourceLevel.of_obs_iff`).{← sourceDiffLine ty stmt}"
    throwError m!"logic: `{thm}` does not state the capability `{c.name}` of `{q}`; expected{indentExpr stmt}{← statementDiffLines ty stmt}"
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
    if let some cmd := origin then recordRegOrigin (c.key q) thm cmd
    return
  let ev ← evidenceOf thm q c fromStatement
  claimSlot q c.name (c.key q) thm replaces?
  modifyEnv fun env => capabilityExt.addEntry env (c.key q, thm)
  modifyEnv fun env => registrationExt.addEntry env (recordKey (c.key q) thm, { statement := stmt, evidence := ev })
  if let some cmd := origin then recordRegOrigin (c.key q) thm cmd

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
  add := fun decl stx kind => Atomic.atomically do
    unless kind == .global do throwError "logic: `logic_schedule` must be global"
    let qId : Ident := ⟨stx[1]⟩
    let l ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom qId (qId.getId ++ `L))
    let q := l.getPrefix
    discard <| (do
      unless ← isDefEq (← inferType (mkConst decl)) (mkConst `KicsLean.ISchedule) do
        throwError "logic: `{decl}` is not an `ISchedule`"
      let stated ← statedSchedule q
      let env ← getEnv
      if (coveredKeys env q).any fun k => keySchedule q k == stated && (slotFind env k).isSome then
        throwError "logic: `{q}` already has coverage registered at its stated schedule"
      modifyEnv fun env => scheduleExt.addEntry env (q, decl)).run' }

/-! ### Evidence registered with a schedule (step B6, Y9)

Derived coverage at a schedule needs two facts about it: resource growth
(`Cleap.Bridge.ResourceProgress`) and progress of its solver along a leaf
(`Cleap.Bridge.LeafProgress`); a query whose successful paths have empty logs needs the first only.
They are facts about the schedule, not about a query, so they are registered with the schedule
(`@[logic_schedule_fact]`) and found there by `coveredOutcome` and by the generator. The old law
`SchedProgress` is not a condition. Two registrations of one fact are proofs of one proposition, so
the first is kept and a second in the same module is refused as redundant; across imports either
serves. -/

/-- `sched ++ resource ↦ theorem`, `sched ++ leaf ↦ theorem`. -/
initialize scheduleFactExt : MapExt Name ← registerMapExt `Cleap.Meta.scheduleFactExt

/-- The two facts a schedule can carry: their key suffix, their statement and how messages name
them. -/
def scheduleFactKinds : List (Name × Name × String) :=
  [(`resource, `Cleap.Bridge.ResourceProgress, "resource growth (`Cleap.Bridge.ResourceProgress`)"),
   (`leaf, `Cleap.Bridge.LeafProgress, "progress of its solver along a leaf (`Cleap.Bridge.LeafProgress`)")]

/-- The registered evidence of the schedule `sched`: resource growth and leaf progress. -/
def scheduleFacts (sched : Name) : MetaM (Option Name × Option Name) := do
  let env ← getEnv
  return (findIn scheduleFactExt env (sched ++ `resource), findIn scheduleFactExt env (sched ++ `leaf))

/-- **Registers a fact of a schedule** (Y9): a theorem `ResourceProgress sched` or
`LeafProgress sched` about a named schedule. -/
def registerScheduleFact (thm : Name) : MetaM Unit := do
  let ty ← thmType thm
  let some (k, _, what) := scheduleFactKinds.find? fun (_, c, _) => ty.isAppOfArity c 1
    | throwError "logic: `{thm}` states neither resource growth (`Cleap.Bridge.ResourceProgress sch`) nor progress of a solver along a leaf (`Cleap.Bridge.LeafProgress sch`) of a schedule (Y9 of doc/TASK-B6.md)"
  let some sched := ty.appArg!.consumeMData.constName?
    | throwError "logic: `{thm}` states {what} of an unnamed schedule{indentExpr ty.appArg!}\nevidence is registered with a schedule declared by name"
  if let some old := findIn scheduleFactExt (← getEnv) (sched ++ k) then
    throwError "logic: the schedule `{sched}` already has {what} registered (`{old}`); a second proof of the same proposition adds nothing"
  modifyEnv fun env => scheduleFactExt.addEntry env (sched ++ k, thm)

syntax (name := logic_schedule_fact) "logic_schedule_fact" : attr

initialize registerBuiltinAttribute {
  name := `logic_schedule_fact
  descr := "registers resource growth or leaf progress of a schedule, the evidence derived coverage at that schedule needs (TASK-B6, Y9)"
  applicationTime := .afterTypeChecking
  add := fun decl _ kind => Atomic.atomically do
    unless kind == .global do throwError "logic: `logic_schedule_fact` must be global"
    discard <| (registerScheduleFact decl).run' }

syntax (name := logic_view) "logic_view " ident (" replaces " ident)? : attr

initialize registerBuiltinAttribute {
  name := `logic_view
  descr := "registers the laws of a supplied view of a logic definition, or their converse (TASK-B4, Z6, Z7)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => Atomic.atomically do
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
  add := fun decl stx kind => Atomic.atomically do
    unless kind == .global do throwError "logic: `logic_capability` must be global"
    let qId : Ident := ⟨stx[1]⟩
    let cId : Ident := ⟨stx[2]⟩
    let some c := Capability.ofName? cId.getId.toString
      | throwError "logic: unknown capability `{cId.getId}` (iterates, good, source, sourceRaw, paired, certified, covered or sound)"
    let l ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom qId (qId.getId ++ `L))
    let replaces? ← replacesOf stx[3]
    discard <| (registerCapability decl l.getPrefix c replaces?).run' }

/-- Classifies a reason that the generator recorded for missing evidence (K3), as data (step P19,
R4): a resource limit is `resources`, a generator fault an `internal error`, any other reason
`unsupported`; the text is shown, never read. -/
def classifyReason {ρ : Type} [ConnReason ρ] (why : ρ) : Outcome :=
  let msg := ConnReason.message why
  match ConnReason.kind why with
  | .limit _ => .resources msg
  | .fault _ => .internalError msg
  | .ordinary => .unsupported msg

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
      else match (findIn monoRecordExt env l).bind (·.final) with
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
      else match (if paramOk then (findIn goodRecordExt env (q ++ `R)).bind (·.final) else none) <|>
          (findIn goodRecordExt env l).bind (·.final) with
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
  unless ty.isAppOf `Cleap.Bridge.SourceLevelRaw do return some (thm, ty, ty)
  let r ← decodeStatement (claimFamily `Cleap.Bridge.SourceLevelRaw) ty
  return some (thm, r.get! `e, r.get! `enc)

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
  if (← whnf a).isAppOfArity `Cleap.Source.Ty.pair 2 then
    logInfo m!"{β}: faithful encoding {inst} as {a}; field reads: the fields' registered encodings after `Prod.fst` and `Prod.snd`, read by the reader as the source pair"
  else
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

/-! ## Reading the specification claims (step B6, Y7) -/

/-- The coverage registered for `q` at `sched`, best first: the reader's specification before the
supplied one, and every observation before named positives before a named list. -/
def coverageAt (q sched : Name) : MetaM (Array (Name × Name)) := do
  let env ← getEnv
  let mut out : Array (Name × Name) := #[]
  for supplied in [false, true] do
    for form in [0, 2, 1] do
      let k := coveredKey q supplied form sched
      if let some t := slotFind env k then out := out.push (k, t)
  return out

/-- Every coverage registration of `q`, with its key, in key order. -/
def allCoverage (q : Name) : MetaM (Array (Name × Name)) := do
  let env ← getEnv
  return (coveredKeys env q).filterMap fun k => (slotFind env k).map (k, ·)

/-- The source soundness registered for `q`, the reader's specification first. -/
def soundnessOf (q : Name) : MetaM (Array (Name × Name)) := do
  let env ← getEnv
  let mut out : Array (Name × Name) := #[]
  for supplied in [false, true] do
    if let some t := slotFind env (soundKey q supplied) then out := out.push (soundKey q supplied, t)
  return out

/-- The badge of `q` (N6 of doc/TASK-B3.md; Z1 of doc/TASK-B4.md): the literal conjunction of
certification and coverage, derived and never registered. Correctness is assembled apart
(`assembleCorrect`, step B5, Y7). -/
def derivedText (q : Name) (certOk : Bool) (registered : String) : MetaM String := do
  let env ← getEnv
  let stated ← statedSchedule q
  let some (k, _) := (← coverageAt q stated)[0]? | return ""
  let some ci := recordIn claimExt env k | return ""
  -- Certification registered or derived (Codex on PR 146): the corollary and its scope come
  -- from the coverage claim either way.
  if !certOk then return ""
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
    let pf ← mkAppM `Cleap.Bridge.Certified.of_good_typed #[mkConst goodThm, mkConst t]
    unless ← isDefEq (← inferType pf) stmt do
      return .unsupported "goodness and typing do not give the statement"
    return .proved s!"Cleap.Bridge.Certified.of_good_typed ({goodThm}, {t}), derived" #[goodThm, t]
  catch e => return .unsupported (← e.toMessageData.toString)

/-- What derived coverage at `sched` lacks of the schedule's registered evidence (Y9): empty when
both facts are registered. -/
def scheduleLacks (sched : Name) : MetaM (List String) := do
  let (res, leaf) ← scheduleFacts sched
  return (if res.isNone then ["resource growth (`Cleap.Bridge.ResourceProgress`)"] else []) ++
    (if leaf.isNone then ["progress of its solver along a leaf (`Cleap.Bridge.LeafProgress`)"] else [])

/-- The outcome of coverage for `q` at its stated schedule, or at `sch?` (step B3; step B6, Y9):
registered, else why not. Without a registration, a schedule that lacks the evidence derived
coverage needs is named with the facts it lacks. -/
def coveredOutcome (q : Name) (sch? : Option Name := none) : MetaM Outcome := do
  let sched ← match sch? with
    | some s => pure s
    | none => statedSchedule q
  if let some (_, thm) := (← coverageAt q sched)[0]? then
    return .proved s!"{thm} (registered)" #[thm]
  let lacks ← scheduleLacks sched
  unless lacks.isEmpty do
    return .unsupported s!"no coverage registered at `{sched}`, and the schedule has no registered {" and no ".intercalate lacks} (`@[logic_schedule_fact]`), which derived coverage needs: both facts, or resource growth alone for a query whose successful paths all have empty logs (Y9 of doc/TASK-B6.md); a coverage theorem registered directly needs neither, and certification needs neither"
  match ← readerTerm? q with
  | .error why => return .unsupported s!"no specification: the reader cannot read `{q}` ({why}), and a supplied specification is allowed only for an observation of several values"
  | .ok _ => return .unsupported s!"no coverage theorem registered at `{sched}`; the schedule's evidence is registered, so a derivation gives one (`#logic_derive_claims` for a generated query; `Cleap.Bridge.coversObs_of_run` for each observation)"

/-- The outcome of source soundness for `q` (step B4): registered, else why not. -/
def soundOutcome (q : Name) : MetaM Outcome := do
  if let some (_, thm) := (← soundnessOf q)[0]? then
    return .proved s!"{thm} (registered)" #[thm]
  match ← readerTerm? q with
  | .error why => return .unsupported s!"no specification: the reader cannot read `{q}` ({why}), and a supplied specification is allowed only for an observation of several values"
  | .ok _ => return .unsupported "no source soundness theorem registered (the soundness direction of the bridge with soundness of the search gives one, `Cleap.Bridge.SourceSound.of_semA`)"

/-! ## Correctness, assembled (step B5, Y1, Y7; step B6, Y6)

One elaborator builds the proof of correctness from the three checked claims: the registered (or
derived) certification, the registered source soundness and the registered coverage of every
observation, of one specification and view, at one schedule, applied to
`Cleap.Bridge.Correct.of_claims`. It fails with the mismatch named. A request names the theorem it
wants (Y6 of doc/TASK-B6.md):

* `logic_correct_reader% q` is about the reader's relation: the reader's claims directly, or the
  supplied view's with both transfers (`Cleap.Bridge.Correct.toReader`); refused otherwise, with
  what the transfer lacks;
* `logic_correct_for% q e v` is about the named specification `e` read by the view `v`, and
  never changes type when more evidence is imported;
* `logic_correct% q` is the strongest available, for interactive use, and says which it returned.

`#logic_record` and `#logic_claims` use the strongest. -/

/-- What a request for correctness asks for (Y6). -/
inductive CorrectRequest where
  | strongest
  | reader
  | spec (e view : Expr)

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

/-- The claims of one specification assembled at `sched` (Y7): `Correct.of_claims` applied to the
certification `hc`, its soundness and its coverage of every observation, or why not. -/
def assembleSpec (q ctx sched : Name) (P hc : Expr) (supplied : Bool) :
    MetaM (Except MessageData (Expr × Expr × ClaimInfo × Expr)) := do
  let env ← getEnv
  let which := if supplied then "the supplied specification" else "the reader's specification"
  let some sThm := slotFind env (soundKey q supplied)
    | return .error m!"no source soundness of {which} is registered"
  let cKey := coveredKey q supplied 0 sched
  let some cThm := slotFind env cKey | do
    -- The coverage there is, named, so that the message says what the slot lacks.
    for form in [2, 1] do
      if let some t := slotFind env (coveredKey q supplied form sched) then
        if let some ci := recordIn claimExt env (coveredKey q supplied form sched) then
          if ci.positives then
            return .error m!"the coverage `{t}` is of named positives, {ci.scope}, not of every observation"
          return .error m!"the coverage `{t}` is of {ci.scope}, not of every observation"
    let others := (← allCoverage q).filter fun (k, _) => keySupplied q k == supplied
    if let some ((k, t) : Name × Name) := others[0]? then
      return .error m!"the coverage `{t}` is at the schedule `{keySchedule q k}`, not at `{sched}`"
    return .error m!"no coverage of {which} is registered"
  let some ci := recordIn claimExt env cKey | return .error m!"internal error, `{cThm}` has no record"
  let some sr := recordIn registrationExt env (soundKey q supplied) | return .error m!"internal error, `{sThm}` has no record"
  let some cr := recordIn registrationExt env cKey | return .error m!"internal error, `{cThm}` has no record"
  -- Step B7 (Y6): both stored statements read by binder name.
  let some (sf, sa) ← decodeAny? claimFamilies sr.statement
    | return .error "internal error, the stored statement of soundness is not of a claim family"
  let some (cf, ca) ← decodeAny? claimFamilies cr.statement
    | return .error "internal error, the stored statement of coverage is not of a claim family"
  unless sf.head == `Cleap.Bridge.SourceSound && cf.head == `Cleap.Bridge.Covered do
    return .error "internal error, the stored statements are not `SourceSound` and `Covered`"
  unless (← isDefEq (sa.get! `a) (ca.get! `a)) && (← isDefEq (sa.get! `e) (ca.get! `e)) do
    return .error m!"the soundness `{sThm}` is of the specification{indentExpr (sa.get! `e)}\nand the coverage `{cThm}` of{indentExpr (ca.get! `e)}"
  unless ← isDefEq (sa.get! `view) (ca.get! `view) do
    return .error m!"the soundness `{sThm}` reads by the view{indentExpr (sa.get! `view)}\nand the coverage `{cThm}` by{indentExpr (ca.get! `view)}"
  let pf ← try mkAppM `Cleap.Bridge.Correct.of_claims #[hc, Lean.mkConst sThm, Lean.mkConst cThm]
    catch e => return .error m!"internal error, the three claims don't apply: {e.toMessageData}"
  let expected ← rebuildStatement (claimFamily `Cleap.Bridge.Correct)
    [(`S, Lean.mkConst ctx), (`sch, Lean.mkConst sched), (`e, ca.get! `e), (`view, ca.get! `view), (`P, P)]
  unless ← isDefEq (← inferType pf) expected do
    return .error m!"internal error, the assembled proof doesn't state{indentExpr expected}"
  return .ok (pf, expected, ci, ca.get! `β)

/-- **Assembles correctness** of `q` at its stated schedule, or at `sch?`, as requested (Y6, Y7). -/
def assembleCorrect (q : Name) (sch? : Option Name := none)
    (req : CorrectRequest := .strongest) : MetaM Assembled := do
  checkReadable q
  let env ← getEnv
  let fail {γ : Type} (why : MessageData) : MetaM γ :=
    throwError m!"logic: correctness of `{q}` is not assembled: {why}"
  let some P ← programOf q | fail "it has parameters, so it has no program"
  let ctx ← requireCtx "correctness" q
  let hc ← match slotFind env (Capability.certified.key q), ← certifiedOutcome q with
    | some thm, _ => pure (Lean.mkConst thm)
    | none, .proved _ #[g, t] => mkAppM `Cleap.Bridge.Certified.of_good_typed #[Lean.mkConst g, Lean.mkConst t]
    | none, o => fail m!"certification is {o.render}"
  let sched ← match sch? with
    | some s => pure s
    | none => statedSchedule q
  let typed? ← typedCertThm? q
  let consts (pf : Expr) : Array Name :=
    let cs := pf.getUsedConstants
    match typed? with
    | some t => if cs.contains t then cs else cs.push t
    | none => cs
  let rd ← assembleSpec q ctx sched P hc false
  let sp ← if (← soundnessOf q).any (keySupplied q ·.1) || (← allCoverage q).any (keySupplied q ·.1) then
      some <$> assembleSpec q ctx sched P hc true
    else pure none
  -- Why neither specification gives correctness: each route's reason, when it has any claim.
  let rdAny := (← soundnessOf q).any (!keySupplied q ·.1) || (← allCoverage q).any (!keySupplied q ·.1)
  let reasons : MessageData := match rd, sp with
    | .error r, some (.error s) =>
      if rdAny then m!"for the reader's specification, {r}; for the supplied specification, {s}" else s
    | .error r, _ => r
    | _, some (.error s) => s
    | _, _ => m!""
  -- The supplied view's proof with both transfers, or what they lack.
  let transfer (pf : Expr) (ci : ClaimInfo) : MetaM (Except (Array String) Expr) := do
    let mut lacks : Array String := #[]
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
      let args := #[pf, Lean.mkConst ci.viewLaws, Lean.mkConst hL, Lean.mkConst hd, Lean.mkConst g,
        Lean.mkConst t]
      let pfR ← try mkAppM `Cleap.Bridge.Correct.toReader args
        catch e => fail m!"internal error, the transfers don't apply: {e.toMessageData}"
      return .ok pfR
    | _, _, _, _ => return .error lacks
  let readerResult : MetaM (Except MessageData Assembled) := do
    if let .ok (pf, ty, _, _) := rd then
      return .ok { proof := pf, type := ty, reader := true, lacks := #[], schedule := sched, consts := consts pf }
    match sp with
    | some (.ok (pf, _, ci, β)) =>
      match ← transfer pf ci with
      | .ok pfR =>
        let (er, _) ← readSourceOf q
        let (inst, a) ← faithfulOf β
        let expectedR ← mkAppM `Cleap.Bridge.Correct #[Lean.mkConst ctx, Lean.mkConst sched, er,
          ← mkAppOptM `Cleap.Bridge.scalarView #[β, a, inst], P]
        unless ← isDefEq (← inferType pfR) expectedR do
          fail m!"internal error, the transferred proof doesn't state{indentExpr expectedR}"
        return .ok { proof := pfR, type := expectedR, reader := true, lacks := #[], schedule := sched,
                     consts := consts pfR }
      | .error lacks =>
        return .error m!"the reader's relation is reached only through the supplied view, and the transfer lacks {"; ".intercalate lacks.toList}"
    | _ => return .error reasons
  match req with
  | .reader =>
    match ← readerResult with
    | .ok a => return a
    | .error why => fail why
  | .spec e v =>
    -- The request names its specification and view; the type is theirs whatever is imported. The
    -- route is chosen by both: a supplied specification may be the reader's term read by another
    -- view (Codex on PR 167).
    let isReaderTerm ← (do let (er, _) ← readSourceOf q; isDefEq e er) <|> pure false
    let routes := (if isReaderTerm then #[(rd, true)] else #[]) ++
      (match sp with | some r => #[(r, false)] | none => #[]) ++
      (if isReaderTerm then #[] else #[(rd, true)])
    let mut why? : Option MessageData := none
    for (r, isRd) in routes do
      match r with
      | .ok (pf, ty, _, _) =>
        let tArgs := ty.getAppArgs
        if (← isDefEq tArgs[tArgs.size - 3]! e) && (← isDefEq tArgs[tArgs.size - 2]! v) then
          return { proof := pf, type := ty, reader := isRd, lacks := #[], schedule := sched,
                   consts := consts pf }
        if why?.isNone then
          why? := some m!"the registered claims are of the specification{indentExpr tArgs[tArgs.size - 3]!}\nread by{indentExpr tArgs[tArgs.size - 2]!}\nnot of the requested ones"
      | .error w => if why?.isNone then why? := some w
    fail (why?.getD m!"no claims are registered")
  | .strongest =>
    match ← readerResult with
    | .ok a => return a
    | .error why =>
      match sp with
      | some (.ok (pf, ty, ci, _)) =>
        let lacks ← match ← transfer pf ci with
          | .error l => pure l
          | .ok _ => pure #[]
        return { proof := pf, type := ty, reader := false, lacks, schedule := sched, consts := consts pf }
      | _ => fail why

/-- The schedule of an optional ` at sch` clause, resolved. -/
def atSchedule? (stx : Syntax) : TermElabM (Option Name) := do
  if stx.isNone then return none
  some <$> realizeGlobalConstNoOverloadWithInfo (TSyntax.mk (ks := `ident) stx[1])

/-- The query named by `id` (through its lift `id.L`). -/
def queryOfIdent (id : Syntax) : TermElabM Name := do
  let qId : Ident := ⟨id⟩
  return (← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom qId (qId.getId ++ `L))).getPrefix

/-- **The strongest proof of correctness available** (Y6, interactive use): the reader's relation
when it is reached, else the supplied view's; it says which it returned. -/
syntax (name := logicCorrect) "logic_correct% " ident (" at " ident)? : term

/-- **Correctness for the reader's relation** (Y6): refused unless it is reached. -/
syntax (name := logicCorrectReader) "logic_correct_reader% " ident (" at " ident)? : term

/-- **Correctness for a named specification and view** (Y6): `logic_correct_for% q e v`. -/
syntax (name := logicCorrectFor) "logic_correct_for% " ident ppSpace term:max ppSpace term:max
  (" at " ident)? : term

@[term_elab logicCorrect] def elabLogicCorrect : TermElab := fun stx _ => do
  let q ← queryOfIdent stx[1]
  let a ← assembleCorrect q (← atSchedule? stx[2]) .strongest
  let what := if a.reader then "the reader's relation (`logic_correct_reader%` asks for it by name)"
    else s!"the supplied view's relation (`logic_correct_for%` asks for it by name); the reader's relation needs {"; ".intercalate a.lacks.toList}"
  logInfo m!"logic_correct% {q}: correctness for {what}, at `{a.schedule}`"
  return a.proof

@[term_elab logicCorrectReader] def elabLogicCorrectReader : TermElab := fun stx _ => do
  let q ← queryOfIdent stx[1]
  return (← assembleCorrect q (← atSchedule? stx[2]) .reader).proof

@[term_elab logicCorrectFor] def elabLogicCorrectFor : TermElab := fun stx _ => do
  let q ← queryOfIdent stx[1]
  let e ← instantiateMVars (← elabTerm stx[2] none)
  let v ← instantiateMVars (← elabTerm stx[3] none)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← instantiateMVars v
  return (← assembleCorrect q (← atSchedule? stx[4]) (.spec e v)).proof

/-- A value or term as the record prints it. -/
def ppText (e : Expr) : MetaM String := return (← ppExpr e).pretty 100000

/-- **The three facts of a supplied specification** (Y4), as the record prints them, beside the
output projection; empty for a query without a supplied view. -/
def factsText (q : Name) : MetaM String := do
  let env ← getEnv
  let some laws := slotFind env (viewKey q) | return ""
  let some (_, _, view, eSup, _, out) ← viewLawsArgs? (← thmType laws) | return ""
  let spec ← match slotFind env (specFactKey q) with
    | none => pure "unknown"
    | some t => do
      let ty ← thmType t
      if ty.isAppOf `Cleap.Bridge.SpecEmpty then pure s!"proved empty (`{t}`)"
      else if ty.isAppOf `Cleap.Bridge.SpecPositives then
        pure s!"inhabited: the observations {← ppText ((← decodeStatement (← familyAt viewFactFamilies `Cleap.Bridge.SpecPositives 1) ty).get! `L)} (`{t}`)"
      else pure s!"inhabited (`{t}`)"
  let proj ← match slotFind env (losslessKey q), slotFind env (lossKey q) with
    | some t, _ => pure s!"lossless: the converse (`{t}`)"
    | none, some t => pure s!"a strict loss at {← ppText ((← decodeStatement (← familyAt viewFactFamilies `Cleap.Bridge.LossAt 1) (← thmType t)).get! `w)}: a reader observation that no supplied observation projects to (`{t}`)"
    | none, none => pure "unknown (no converse proved, which is not a loss)"
  let dom ← match slotFind env (domainKey q) with
    | none => pure "unknown"
    | some t => do
      let ty ← thmType t
      if ty.isAppOf `Cleap.Bridge.ViewDefined then pure s!"total on represented instances (`{t}`)"
      else pure s!"not total: undefined at the example {← ppText ((← decodeStatement (← familyAt viewFactFamilies `Cleap.Bridge.ViewPartialAt 1) ty).get! `b)} (`{t}`)"
  return s!"\n  supplied specification: {← ppText eSup}, viewed by {← ppText view}; output projection: {← ppText out}; specification: {spec}; projection: {proj}; domain: {dom}"


/-- **The correctness line** (Y1, Y7): from the assembled proof (the strongest available), when all
three claims exist; nothing otherwise. With `full`, the proof term and its axioms. -/
def correctText (q : Name) (full : Bool) : CommandElabM String := do
  let certOk ← liftTermElabM do return (← certifiedOutcome q).isProved
  let some_ ← liftTermElabM do
    return !(← soundnessOf q).isEmpty && !(← allCoverage q).isEmpty
  unless certOk && some_ do return ""
  let env ← getEnv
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

/-! ## Origins and the two measurements (step B6, Y8)

One rule for the record and for the tests of the generator: they read the registration that
survives in its slot, as the assembler does, and its recorded origins. Two measurements, labelled:
the **direct premises** of one bridge application (the registered theorem's value is one
application of a theorem to proofs: each premise is generated, evidence registered with a
schedule, or by hand), and the **transitive** dependencies of the claim's record (`claimEvidence`).
Whether a hand item is for the query or reusable is stated by `@[logic_evidence query]` or
`@[logic_evidence reusable]`, and otherwise estimated (`countsText`), and said to be. -/

/-- `declaration ↦ true` (for the query) or `false` (reusable), as an attribute states it. -/
initialize evidenceScopeExt : MapExt Bool ← registerMapExt `Cleap.Meta.evidenceScopeExt

syntax (name := logic_evidence) "logic_evidence " ident : attr

initialize registerBuiltinAttribute {
  name := `logic_evidence
  descr := "states whether a hand-written piece of evidence is specific to a query (`query`) or reusable (`reusable`) (TASK-B6, Y8)"
  applicationTime := .afterTypeChecking
  add := fun decl stx kind => Atomic.atomically do
    unless kind == .global do throwError "logic: `logic_evidence` must be global"
    let forQuery ← match (⟨stx[1]⟩ : Ident).getId with
      | `query => pure true
      | `reusable => pure false
      | other => throwError "logic: `logic_evidence {other}`: say `query` or `reusable`"
    modifyEnv fun env => evidenceScopeExt.addEntry env (decl, forQuery) }

/-- Whether `n` is evidence registered with a schedule (Y9). -/
def isScheduleFact (env : Environment) (n : Name) : Bool :=
  (scheduleFactExt.getState env).toList.any (·.2 == n)

/-- The origin of a declaration, as the record prints it. -/
def declOriginText (env : Environment) (n : Name) : String :=
  match findIn declOriginExt env n with
  | some cmd => s!"generated by `{cmd}`"
  | none => if isGeneratedDecl env n then "generated (the generator records no command)" else "by hand"

/-- The origin of the registration of `thm` in the slot `key`, as the record prints it. -/
def regOriginText (env : Environment) (key thm : Name) : String :=
  match findIn regOriginExt env (recordKey key thm) with
  | some cmd => s!"by `{cmd}`"
  | none => "by hand (an attribute)"

/-- The direct premises of one bridge application (Y8): the head theorem and its explicit proof
arguments that are constants, counted as generated, evidence registered with a schedule, or by
hand. -/
structure DirectPremises where
  bridge : Name
  generated : Nat
  schedule : Nat
  byHand : Nat
  deriving Inhabited, Repr

/-- The direct premises of `thm`, when its value is one application of a theorem. -/
def directPremises? (thm : Name) : MetaM (Option DirectPremises) := do
  let env ← getEnv
  let some v := (env.find? thm).bind Cleap.Meta.valueOrProof? | return none
  let v := v.consumeMData
  let some h := v.getAppFn.consumeMData.constName? | return none
  if v.getAppArgs.isEmpty then return none
  let mut r : DirectPremises := { bridge := h, generated := 0, schedule := 0, byHand := 0 }
  for a in v.getAppArgs do
    if let some n := a.getAppFn.consumeMData.constName? then
      if ← isProof a then
        if isGeneratedDecl env n then r := { r with generated := r.generated + 1 }
        else if isScheduleFact env n then r := { r with schedule := r.schedule + 1 }
        else r := { r with byHand := r.byHand + 1 }
  return some r

/-- The text of the direct premises of `thm`. -/
def directText (thm : Name) : MetaM String := do
  match ← directPremises? thm with
  | some d => return s!"direct premises (one application of `{d.bridge}`): generated {d.generated}, schedule evidence {d.schedule}, by hand {d.byHand}"
  | none => return "direct premises: none (not one application of a theorem)"

/-- **The measurement of a generated or registered claim**, as the generator's tests read it: the
surviving registration (or the declaration itself, for one that isn't registered), its direct
premises, and whether its registration was by hand. -/
def claimMeasure (key? : Option Name) (decl : Name) :
    MetaM (Name × Option DirectPremises × Bool) := do
  let env ← getEnv
  let thm := match key? with
    | some k => (slotFind env k).getD decl
    | none => decl
  let regHand := match key? with
    | some k => (findIn regOriginExt env (recordKey k thm)).isNone
    | none => false
  return (thm, ← directPremises? thm, regHand)

def closerText (sched : Name) : MetaM String :=
  go 8 sched
where
  /-- At most `fuel` names unfolded. -/
  go : Nat → Name → MetaM String
  | 0, n => return s!"not stated: `{n}` is too many names away from a reference schedule"
  | fuel + 1, n => do
    let some ci := (← getEnv).find? n | return "unknown (no definition)"
    let some v := Cleap.Meta.valueOrProof? ci | return "unknown (no definition)"
    let v := v.consumeMData
    if v.isAppOfArity ``KicsLean.refSchedule 1 then
      let c := v.appArg!.consumeMData
      match c with
      | .lam _ _ b _ => if b.consumeMData.isAppOf ``Option.none then return "none" else pure ()
      | _ => pure ()
      return (← ppExpr c).pretty 100000
    if let some m := v.constName? then return ← go fuel m
    return s!"not stated: `{n}` is not a reference schedule `KicsLean.refSchedule c`"

/-- The hand items of a claim's record (the theorem itself excepted), split into those **for the
query** and those **reusable**, by `@[logic_evidence]` where stated and otherwise by the estimate
below; and whether every one is stated. A function-valued parameter does not make an item reusable
(step B7, Y8): a view builder and its laws are reusable only when annotated so. -/
def classifyHand (q thm : Name) (ci : ClaimInfo) : MetaM (Array Name × Array Name × Bool) := do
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
  let estimate (n : Name) : Bool := match env.find? n with
    | some cinfo =>
      cinfo.type.getUsedConstants.any (fun c => q.isPrefixOf c || handDef c) ||
        (moduleOf env n == home && !universal cinfo.type)
    | none => false
  let others := ci.byHand.filter (· != thm)
  let stated := others.filter fun n => (findIn evidenceScopeExt env n).isSome
  let hq := others.filter fun n => (findIn evidenceScopeExt env n).getD (estimate n)
  return (hq, others.filter (!hq.contains ·), stated.size == others.size)

/-- **The transitive counts of a claim's evidence** (step B5, O8; REVIEW-B4-V4 P3; step B6, Y8):
generated dependencies, reusable proved dependencies and hand lemmas for the query. The registered
theorem itself is the claim, not a dependency. A hand item is **for the query** or **reusable** as
`@[logic_evidence]` states; otherwise estimated: for the query when its statement mentions a
declaration of the query (`q.…`) or a hand definition of data (a definition that is neither
generated nor in the library nor a predicate, such as a supplied specification or view), or when it
is declared in the query's own module and has no parameter for a program or a source term;
otherwise reusable (a universal lemma, an encoding's instance). -/
def countsText (q thm : Name) (ci : ClaimInfo) : MetaM String := do
  let (hq, reusable, allStated) ← classifyHand q thm ci
  let est := if allStated then "" else " (estimated where no `@[logic_evidence]` states it)"
  return s!"transitive: generated {ci.generated.size}, reusable {reusable.size}, by hand for the query {hq.size}{est}"

/-- **Uses per query apart from unique library declarations** (step B7, Y8): for each query, its
claims' hand items for the query and its uses of reusable ones; then the reusable declarations
across all the queries, each counted once. -/
elab "#logic_evidence_census " ids:ident* : command => liftTermElabM do
  let env ← getEnv
  let mut lines : Array String := #[]
  let mut unique : Array Name := #[]
  let mut estimated := false
  for id in ids do
    let q := (← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))).getPrefix
    let keys := #[Capability.certified.key q] ++ coveredKeys env q ++ soundKeys env q
    let mut forQ : Array Name := #[]
    let mut uses : Array Name := #[]
    for k in keys do
      let some t := slotFind env k | continue
      let some ci := findIn claimExt env (recordKey k t) | continue
      let (hq, ru, st) ← classifyHand q t ci
      unless st do estimated := true
      for n in hq do unless forQ.contains n do forQ := forQ.push n
      for n in ru do unless uses.contains n do uses := uses.push n
    for n in uses do unless unique.contains n do unique := unique.push n
    lines := lines.push s!"{q}: by hand for the query {forQ.size}, uses of reusable items {uses.size}"
  let est := if estimated then " (estimated where no `@[logic_evidence]` states it)" else ""
  logInfo (("\n".intercalate lines.toList) ++
    s!"\nreusable declarations, each counted once: {unique.size} {unique.toList}{est}")

/-- The short summary of a specification claim (Z8): the schedule, the kind of specification and
the scope's qualification. -/
def claimSummary (ci : ClaimInfo) (cov : Bool) : String :=
  let kind := if ci.supplied then "supplied" else "the reader's"
  let scope := if ci.universal then "every observation"
    else if ci.positives then "the listed observations, each shown to be one"
    else "conditional: a named list; an entry that isn't an observation is promised nothing"
  if cov then s!"; schedule: {ci.schedule}; specification: {kind}; {scope}; threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model"
  else s!"; every schedule; specification: {kind}"

/-- **The relation a statement proves** (Y10): the head of the registered statement, joint,
binding or raw; `none` for a capability that is not a relation of answers. -/
def relationOf (stmt : Expr) : Option String :=
  let h := stmt.consumeMData.getAppFn.constName?.getD .anonymous
  if h == `Cleap.Bridge.SourceLevel then some "binding"
  else if h == `Cleap.Bridge.SourceLevelRaw then some "raw"
  else if [`Cleap.Bridge.SourceLevelA, `Cleap.Bridge.Certified, `Cleap.Bridge.Covered,
      `Cleap.Bridge.CoveredOn, `Cleap.Bridge.CoveredNamed, `Cleap.Bridge.SourceSound,
      `Cleap.Bridge.Correct].contains h then some "joint"
  else none

/-- **The relation proved and the classification** (Y10), on two lines: the relation of each
registered statement, grouped, and the reader's classification of the query, apart. No line
derives one from the other. -/
def relationLines (q : Name) (regs : List (String × Expr)) : MetaM String := do
  let env ← getEnv
  let mut groups : Array (String × Array String) := #[]
  for (label, stmt) in regs do
    if let some r := relationOf stmt then
      match groups.findIdx? (·.1 == r) with
      | some i => groups := groups.modify i fun (r, ls) => (r, if ls.contains label then ls else ls.push label)
      | none => groups := groups.push (r, #[label])
  let rel := if groups.isEmpty then "none registered"
    else ", ".intercalate (groups.toList.map fun (r, ls) => s!"{r} ({", ".intercalate ls.toList})")
  return s!"\n  relation proved: {rel}\n  classification (the reader's, of the query): {readingText env q}"

/-- `#logic_claims q`: inspects, and creates nothing (Y2 of doc/TASK-B6.md): the three directions of
a run (step B4, Z1: certification, coverage and source soundness, reported apart), the typed
capability (Z10), and the derived badge and correctness (N6, Z3). Coverage is shown at the stated
schedule, and at each other schedule where it is registered. -/
elab "#logic_claims " id:ident : command => do
  let l ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))
  let q := l.getPrefix
  liftTermElabM <| checkReadable q
  let (cert, cov, snd, typed) ← liftTermElabM do
    pure (← certifiedOutcome q, ← coveredOutcome q, ← soundOutcome q, ← typedCertText q)
  let env ← getEnv
  let stated ← liftTermElabM <| statedSchedule q
  let covSum ← liftTermElabM do
    match cov.isProved, (← coverageAt q stated)[0]? with
    | true, some (k, _) => pure ((recordIn claimExt env k).map (claimSummary · true) |>.getD "")
    | _, _ => pure ""
  let sndSum ← liftTermElabM do
    match snd.isProved, (← soundnessOf q)[0]? with
    | true, some (k, _) => pure ((recordIn claimExt env k).map (claimSummary · false) |>.getD "")
    | _, _ => pure ""
  let others ← liftTermElabM do
    let all ← allCoverage q
    let mut out : Array String := #[]
    let mut seen : Array Name := #[]
    for (k, _) in all do
      let s := keySchedule q k
      if s != stated && !seen.contains s then
        seen := seen.push s
        out := out.push s!"\n  covered at `{s}`: {(← coveredOutcome q (some s)).render}"
    return String.join out.toList
  let typedLine := if cert.isProved then s!"; typed certification: {typed}" else ""
  let derived ← liftTermElabM <| derivedText q cert.isProved ""
  let comb := if cert.isProved && cov.isProved then
      (if derived.isEmpty then "\n  certified and covered: derived from both (`Cleap.Bridge.certified_covered`)" else derived)
    else "\n  certified and covered: not derived: needs both claims"
  let facts ← liftTermElabM <| factsText q
  let correct ← correctText q false
  logInfo m!"{q}:\n  certified: {cert.render}{typedLine}\n  covered: {cov.render}{covSum}{others}\n  sound: {snd.render}{sndSum}{facts}{comb}{correct}"

/-- `#logic_record q`: the record of the query `q` (R1 of doc/TASK-B1.md): its program, the origin
of its typing context, the relation its registered statements prove and the reader's classification
of the query on two lines (Y10 of doc/TASK-B6.md), and for each registered capability its theorem,
the origins of its declaration and of its registration (Y8), its evidence and the axiom profile of
the evidence taken together (R4). The statement each theorem was checked against is stored with its
evidence (`registrationExt`); a registration without that record is shown as incomplete, with no
profile. The three directions of a run (step B4, Z1) are shown apart: once any of them is
registered, an absent one is shown as not registered. -/
elab "#logic_record " id:ident : command => do
  let l ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id (id.getId ++ `L))
  let q := l.getPrefix
  liftTermElabM <| checkReadable q
  let env ← getEnv
  let origin := match findIn ctxOriginExt env q with
    | some .generated => s!"generated ({q ++ `ctx})"
    | some (.declined why) => s!"none: the lifter declined ({why})"
    | none => "none recorded"
  let typed ← liftTermElabM <| typedCertText q
  let typedThm ← liftTermElabM <| typedCertThm? q
  -- Every registered slot, in the order the record shows them.
  let fixedCaps := [Capability.iterates, .good, .source, .sourceRaw, .paired, .certified]
  let slots : List (Capability × Name) :=
    fixedCaps.map (fun c => (c, c.key q)) ++
      (coveredKeys env q).toList.map (.covered, ·) ++ (soundKeys env q).toList.map (.sound, ·)
  let anyDirection := slots.any fun (c, k) =>
    [Capability.certified, .covered, .sound].contains c && (slotFind env k).isSome
  let missing : List Capability := if !anyDirection then [] else
    [Capability.certified, .covered, .sound].filter fun c =>
      !(slots.any fun (c', k) => c' == c && (slotFind env k).isSome)
  let regs : List (String × Expr) := slots.filterMap fun (c, k) => do
    let _ ← slotFind env k
    let r ← recordIn registrationExt env k
    pure (c.name, r.statement)
  let rel ← liftTermElabM <| relationLines q regs
  let line (c : Capability) (key : Name) : AuditM (Option String) := do
    let some thm := slotFind env key | return none
    let origins := s!"; declaration: {declOriginText env thm}; registration: {regOriginText env key thm}"
    let some r := recordIn registrationExt env key
      | return some s!"\n  {c.name}: {thm}{origins}; evidence: missing (incomplete record); no profile"
    let ev := r.evidence
    let mut axs : Array Name := #[]
    for e in ev do axs := unionNames axs (← runAxioms (axiomsOf env e))
    -- The claims of steps B3 and B4: evidence by hand and generated apart (N5), its kind (N7),
    -- the scope read off the checked statement (Z9), and for coverage and source soundness the
    -- specification, its view laws, the scope and the schedule (N2–N4, Z4, Z7, Z8).
    if let some ci := recordIn claimExt env key then
      let closer ← closerText ci.schedule
      let counts ← countsText q thm ci
      let direct ← directText thm
      let detail := match c with
        | .covered => s!"; specification: {ci.spec}{viewLawsText ci}; observations: {ci.scope}; schedule: {ci.schedule} (closer: {closer}); threshold: per observation and fee slice; it gives a witnessed label and a representing valuation, not a displayed model"
        | .sound => s!"; specification: {ci.spec}{viewLawsText ci}; candidates: every candidate of every round, at every schedule and fee slice, under every valuation and instance it represents"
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
      return some s!"\n  {c.name}: {thm}{detail}{origins}; evidence by hand: {ci.byHand.toList}; generated: {ci.generated.toList}; kind: {ci.kind}; {direct}; {counts}; axioms: {(Profile.ofAxioms axs).name}{typedProfile}"
    -- A pairing with a supplied specification is labelled as such (M3 of doc/TASK-B2.md).
    let label := if c == .paired then "paired (a supplied specification, not the query's reading)" else c.name
    return some s!"\n  {label}: {thm}{origins}; evidence: {ev.toList}; axioms: {(Profile.ofAxioms axs).name}"
  let lines ← runAudit <| slots.mapM fun (c, key) => return (c, ← line c key)
  -- The directions in their order, an absent one shown as not registered.
  let order := [Capability.iterates, .good, .source, .sourceRaw, .paired, .certified, .covered, .sound]
  let mut shown : Array String := #[]
  for c in order do
    for (c', l?) in lines do
      if c' == c then if let some l := l? then shown := shown.push l
    if missing.contains c then shown := shown.push s!"\n  {c.name}: not registered"
  let certOk ← liftTermElabM do return (← certifiedOutcome q).isProved
  let derived ← liftTermElabM <| derivedText q certOk ", not registered"
  let facts ← liftTermElabM <| factsText q
  let correct ← correctText q true
  logInfo m!"{q}: program {l}; typing context: {origin}{rel}{String.join shown.toList}{facts}{derived}{correct}"

end Cleap.Meta
