import Lean
import Cleap.Meta.Atomic
library_module generator

/-!
# Cleap.Meta.Ext: environment extensions and the `logic` attribute syntax

Metaprogram module (exempt from the text check by name, see `scripts/check-forbidden.sh`).

* `skeletonExt` maps the public name of every logic definition to its skeleton (D6, Q13).
* `binderOriginExt` records where each parameter of a lifted declaration comes from (step P20).
* `liftedTypeExt` maps an inductive type to its generated lifted type (D2).
* `liftedFunExt` maps a source definition (a skeleton or an existing definition) to its lift.
* `tierExt` records declared tiers (D20).
* `generatedExt` lists every generated lifted declaration, for the mechanical check that they
  are structural and axiom-free (TASK-3y, Rules).
* `generatedProofExt` lists generated theorems and bundles, checked with the permitted axioms
  (TASK-3i J7).
* `generatedTypeExt` lists generated inductive types, checked by the type audit (step E6.2).
* `auditRunExt` holds what an audit command checked, as pairs of audit kind and declaration name,
  so that the coverage check compares expected against checked (step E6.1).
-/

open Lean

namespace Cleap.Meta

/-- The namespace that holds skeletons: the skeleton of `A.b` is `LogicSkel.A.b` (Q13). -/
def skelRoot : Name := `LogicSkel

/-- A persistent map from names, built from entries. -/
abbrev MapExt (α : Type) := SimplePersistentEnvExtension (Name × α) (NameMap α)

/-- Registers a `MapExt`. Later entries for the same key replace earlier ones. -/
def registerMapExt {α : Type} [Inhabited α] (name : Name) : IO (MapExt α) :=
  registerSimplePersistentEnvExtension {
    name
    addEntryFn := fun m (k, v) => m.insert k v
    addImportedFn := fun arrs =>
      arrs.foldl (fun m a => a.foldl (fun m (k, v) => m.insert k v) m) {} }

/-- Functions called rigidly (tier 2, TASK-3i I7) from generated code: user code that runs
unchanged on plain values. The audit treats them as boundaries: their own recursion and
axioms are the user's, not the generator's (G2, G3). -/
initialize rigidCalleeExt : MapExt Unit ← registerMapExt `Cleap.Meta.rigidCalleeExt

/-- Skeleton map: public name ↦ skeleton name. -/
initialize skeletonExt : MapExt Name ← registerMapExt `Cleap.Meta.skeletonExt

/-- Where the typing context of a lifted query came from (R2 of doc/TASK-B1.md). -/
inductive CtxOrigin where
  /-- The lifter emitted `q.ctx` for the query. -/
  | generated
  /-- The lifter declined to emit a context, for the reason given. -/
  | declined (why : String)
  deriving Inhabited, BEq, Repr

/-- The origin of each lifted query's typing context, written by the lifter for every query it
lifts (`q ↦ origin`). `source` consults it: a declaration that merely has the name `q.ctx` is not
a generated context. -/
initialize ctxOriginExt : MapExt CtxOrigin ← registerMapExt `Cleap.Meta.ctxOriginExt

/-- **The reading of a lifted query** (R5 of doc/TASK-B1.md): joint when its program can post a
theory atom (an `atom!` in its group or in a lifted callee), binding otherwise. `via` names a
declaration that posts, for messages. -/
inductive Reading where
  | binding
  | joint (via : Name)
  deriving Inhabited, BEq, Repr

/-- The reading of each lifted query (`q ↦ reading`), written by the lifter. -/
initialize readingExt : MapExt Reading ← registerMapExt `Cleap.Meta.readingExt

/-- **The reader**, in one read (R4 of doc/TASK-B1.md): the source term of a query and the
constants of every instance it chose for it (the `CheckedOp` instance of each checked conditional,
arguments included). The reader lives in `Cleap.Bridge.Extract`, above this module, and installs
itself here when it is loaded. Until then there is none, and a statement that needs the term is
refused: a missing reader is never taken for a reading that chose no instance. -/
initialize sourceReaderHook : IO.Ref (Option (Name → MetaM (Expr × Array Name))) ← IO.mkRef none

/-- **A registration** (R1, R4 of doc/TASK-B1.md): the fixed statement the theorem was checked
against, and every declaration the capability rests on, collected while that statement was built.
Its axiom profile is the union over `evidence`. -/
structure Registration where
  statement : Expr
  evidence : Array Name
  deriving Inhabited

/-- The registration of each registered capability (`q ++ cap ↦ registration`). -/
initialize registrationExt : MapExt Registration ← registerMapExt `Cleap.Meta.registrationExt

/-- What the generators know about a lifted inductive type. -/
structure LiftedType where
  /-- The original type. -/
  orig : Name
  /-- The generated type, `T.L`. -/
  lifted : Name
  /-- Original constructor ↦ lifted constructor, in constructor order. -/
  ctors : Array (Name × Name)
  /-- Number of type parameters. -/
  numParams : Nat
  /-- `T.L.narrow`. -/
  narrow : Name
  /-- `T.L.embed`, structural and computable. -/
  embed : Name
  deriving Inhabited, Repr

/-- Lifted types: original type ↦ info. -/
initialize liftedTypeExt : MapExt LiftedType ← registerMapExt `Cleap.Meta.liftedTypeExt

/-- How a lifted type is connected to the verified runtime (TASK-3i J1): its reference type
and the generated maps. -/
structure Connection where
  /-- The reference lifted type, such as `KicsLean.N.L`. -/
  ref : Name
  /-- The reference's ground values, such as `Nat`. -/
  val : Name
  /-- `T.L.toRef`, `T.L.ofRef`. -/
  toRef : Name
  ofRef : Name
  /-- `T.L.refIso : KicsLean.RefIso T.L ref` and `T.L.valIso : KicsLean.ValIso T val`. -/
  refIso : Name
  valIso : Name
  /-- `T.L.Approx`, the native approximation order. -/
  approx : Name
  /-- Monotonicity lemmas the evidence tactic may use for this type (J2). -/
  monoLemmas : Array Name
  /-- Goodness lemmas the goodness walker may use for this type (TASK-E1, E1.3); empty when
  the type's scope predicate could not be generated. -/
  goodLemmas : Array Name := #[]
  /-- Typing lemmas the typing walker may use for this type (step N2d); empty when the
  reference type has no typing shape. -/
  typedLemmas : Array Name := #[]
  deriving Inhabited, Repr

/-- Connected types: original type ↦ connection. -/
initialize connectionExt : MapExt Connection ← registerMapExt `Cleap.Meta.connectionExt

/-- What the generators know about a lifted function. -/
structure LiftedFun where
  /-- The definition it was lifted from (a skeleton or an existing definition). -/
  source : Name
  /-- The fuel-indexed lift `f.L : Nat → [Supply →] group → R.L`. -/
  lift : Name
  /-- Whether `f.L` takes a supply after the fuel (D11, D27). -/
  supply : Bool
  /-- The number of leading binders of the source (type parameters included) that `f.L` takes
  as one group: its first group of lambdas (D27). A call with fewer arguments is an under-
  application; arguments beyond the group are applied to the function value it returns. -/
  groupArity : Nat
  deriving Inhabited, Repr

/-- Lifted functions: source definition ↦ info. -/
initialize liftedFunExt : MapExt LiftedFun ← registerMapExt `Cleap.Meta.liftedFunExt

/-- The tier of a function in logic mode (D20). -/
inductive Tier where
  /-- Tier 1, narrowing lift from the case tree: every logic definition, and existing
  definitions declared with `logic_narrowing`. -/
  | narrowing
  /-- Tier 2, rigid lift, declared with `logic_rigid` (the combinator is TASK-T2's). -/
  | rigid
  deriving Inhabited, Repr, BEq

/-- How a tier is shown to the user. -/
def Tier.describe : Tier → String
  | .narrowing => "tier 1 (narrowing)"
  | .rigid => "tier 2 (rigid)"

/-- Declared tiers: function (a skeleton or an existing definition) ↦ tier. -/
initialize tierExt : MapExt Tier ← registerMapExt `Cleap.Meta.tierExt

/-! ## Where a lifted binder comes from (steps P20 and P21, doc/TASK-P20.md, doc/TASK-P21.md)

Explanation data (R3): written by the lifter beside each declaration it generates and read only when
a reason is shown. No generator, classification or pin reads it; erasing it
(the test option `eraseOrigins` of `Cleap.Meta.Atomic`) changes only what is printed.

**Two identities** (step P21, R5). A reason's coordinate (`Cleap.Meta.MonoTac.BinderRef`) identifies a
binder in the lifted statement. A position here identifies where that binder comes from **in this
revision of the source only**: an edit that moves the definition's subterms changes it, so it is no
name to keep across revisions. Spellings identify nothing. -/

/-- **A binder of a source definition** (R1, R4): the definition (its public name) and the binder's
position in the definition's value. The position is the identity; the spelling is shown and never
compared (`SourceBinder.same`). -/
structure SourceBinder where
  decl : Name
  /-- The position of the `fun` or `let` that binds it in the definition's value. -/
  pos : SubExpr.Pos
  /-- The user's spelling; `none` for a binder the user didn't name. -/
  spelling : Option String
  /-- Its index among the definition's leading `fun`s, if it is one of them: a parameter. The position
  doesn't say it by itself (`SubExpr.Pos` gives an argument and a body the same step). -/
  param? : Option Nat
  deriving Inhabited, BEq, ToJson, FromJson

/-- The same source binder: definition and position (R4). -/
def SourceBinder.same (a b : SourceBinder) : Bool := a.decl == b.decl && a.pos == b.pos

/-- What a binder the generator made up is for (R1). The brief's four roles are `supply`, `fuel`,
`continuation` and `captured`; the others are the remaining binders the lifter creates. -/
inductive GenRole where
  /-- A supply of IDs: a declaration's, or a function value's per application. -/
  | supply
  /-- The fuel. -/
  | fuel
  /-- A match site's closure for one alternative. -/
  | continuation
  /-- An argument bound once, so that it is shared (D27). -/
  | captured
  /-- A unit's own recursive calls, one fuel level down (`k` of `u.G`). -/
  | knot
  /-- A recursive call on a sibling, suspended by the caller (D3). -/
  | suspended
  /-- The value of an expression a `match` inspects. -/
  | scrutinee
  /-- A constructor field that no pattern of the source binds. -/
  | field
  /-- A parameter added by eta-expansion. -/
  | eta
  /-- The `NonDet` instance of a type parameter. -/
  | inst
  deriving Inhabited, BEq, Hashable, Repr, ToJson, FromJson

/-- The name of a role, as a reason shows it. -/
def GenRole.render : GenRole → String
  | .supply => "supply"
  | .fuel => "fuel"
  | .continuation => "continuation"
  | .captured => "captured value"
  | .knot => "recursive knot"
  | .suspended => "suspended call"
  | .scrutinee => "matched value"
  | .field => "constructor field"
  | .eta => "eta parameter"
  | .inst => "instance"

/-- **A `match` of a source definition** (step P21, R1): the definition (its public name) and the
position in its value of the matcher applied up to its last alternative (what it is applied to after
that, if anything, doesn't change the position). Valid in one revision, like `SourceBinder.pos`. -/
structure SourceMatch where
  decl : Name
  pos : SubExpr.Pos
  deriving Inhabited, BEq, ToJson, FromJson

/-- **What a reason says of a source match** (step P22, R5): what it inspects, as the source writes it,
and which of the matches of its definition with that text it is, from 0 in the source's order, of how
many. Shown and never compared (R6): the match is identified by `SourceMatch`. -/
structure MatchText where
  scrutinee : String
  ordinal : Nat
  total : Nat
  deriving Inhabited, BEq, ToJson, FromJson

/-- `first`, `second`, … for 0, 1, … -/
def ordinalWord (i : Nat) : String :=
  let n := i + 1
  match (["first", "second", "third", "fourth", "fifth", "sixth", "seventh", "eighth", "ninth"] : List String)[i]? with
  | some w => w
  | none =>
    let suffix := if n % 100 / 10 == 1 then "th" else match n % 10 with
      | 1 => "st"
      | 2 => "nd"
      | 3 => "rd"
      | _ => "th"
    s!"{n}{suffix}"

#guard [0, 1, 9, 10, 20, 21, 110].map ordinalWord == ["first", "second", "10th", "11th", "21st", "22nd", "111th"]

/-- A match as a reason names it, without its definition: by what it inspects, with its number where
several of the definition's matches inspect the same text. -/
def MatchText.render (t : MatchText) : String :=
  let nth := if t.total > 1 then ordinalWord t.ordinal ++ " " else ""
  s!"{nth}match on `{t.scrutinee}`"

/-- One part of a pattern (step P21, R1). -/
inductive PatternPart where
  /-- A constructor, followed by its `arity` arguments. -/
  | ctor (name : Name) (arity : Nat)
  /-- A number literal. -/
  | lit (n : Nat)
  /-- A variable by the source's spelling; `none` for `_`. Shown and never compared. -/
  | var (spelling : Option String)
  /-- A part that is none of these (an inaccessible term). -/
  | other
  deriving Inhabited, BEq, ToJson, FromJson

/-- **A pattern** as its path of constructors, outermost first (step P21, R1): each constructor is
followed by the parts of its arguments, left to right, so the arities give the tree back. -/
abbrev Pattern := Array PatternPart

/-- A pattern as the source writes it: constructors by their short names, an applied one in
parentheses when it is an argument. Read from the last part to the first; a part takes its arguments
off the stack of what is already read. -/
def Pattern.render (p : Pattern) : String :=
  let stack := p.foldr (init := ([] : List (String × Bool))) fun part stack =>
    match part with
    | .ctor n arity =>
      let args := (stack.take arity).map fun (s, applied) => if applied then s!"({s})" else s
      (" ".intercalate (n.getString! :: args), arity != 0) :: stack.drop arity
    | .lit n => (toString n, false) :: stack
    | .var s => (s.getD "_", false) :: stack
    | .other => ("_", false) :: stack
  " ".intercalate (stack.map (·.1))

#guard Pattern.render #[.ctor `N.succ 1, .ctor `N.succ 1, .var (some "w")] == "succ (succ w)"
#guard Pattern.render #[.ctor `P.mk 2, .ctor `N.succ 1, .var none, .ctor `N.zero 0] == "mk (succ _) zero"

/-- **An alternative of a source match** (step P21, R1): its number, from 0, and one pattern for each
value matched. The number is the identity. -/
structure Alternative where
  index : Nat
  patterns : Array Pattern
  deriving Inhabited, BEq, ToJson, FromJson

/-- An alternative's patterns, as the source writes them. -/
def Alternative.render (a : Alternative) : String :=
  ", ".intercalate (a.patterns.toList.map Pattern.render)

/-- **The origin of a lifted binder** (R1, R2): one source binder; a role with its ordinal among
the binders of that role made while lifting `decl`; or, for a continuation whose match is in the
source (step P21), that match and the alternatives the continuation stands for: one, or several when
the compiled match hasn't told them apart yet where the continuation is called (all of them given).
`path` is the constructors that lead to it in the generated matcher, outermost first, and `split` says
that its one alternative has other continuations in that matcher (a wildcard, say). `text?` is what a
reason calls the match (step P22). -/
inductive BinderOrigin where
  | source (b : SourceBinder)
  | generated (decl : Name) (role : GenRole) (ordinal : Nat)
  | branch (site : SourceMatch) (alts : Array Alternative) (path : Array Name) (split : Bool) (ordinal : Nat)
      (text? : Option MatchText)
  deriving Inhabited, BEq, ToJson, FromJson

/-- The same origin, spelling aside (R4). -/
def BinderOrigin.same : BinderOrigin → BinderOrigin → Bool
  | .source a, .source b => a.same b
  | .generated d r i, .generated d' r' i' => d == d' && r == r' && i == i'
  | .branch s _ _ _ i _, .branch s' _ _ _ i' _ => s == s' && i == i'
  | _, _ => false

/-- **What is known of a lifted binder's origin** (R2, R6): one origin; several candidates, all of
them given, when source binders were merged into it; or none. One candidate is never picked from
several. -/
inductive OriginView where
  | known (o : BinderOrigin)
  | ambiguous (candidates : Array BinderOrigin)
  | missing
  deriving Inhabited, BEq, ToJson, FromJson

/-- The view of a set of candidates: distinct ones only (R6). -/
def OriginView.ofCandidates (os : Array BinderOrigin) : OriginView :=
  let distinct := os.foldl (init := #[]) fun acc o => if acc.any (·.same o) then acc else acc.push o
  match distinct with
  | #[] => .missing
  | #[o] => .known o
  | os => .ambiguous os

/-- The candidates of a view. -/
def OriginView.candidates : OriginView → Array BinderOrigin
  | .known o => #[o]
  | .ambiguous os => os
  | .missing => #[]

/-- A source binder, as a reason shows it (R5). -/
def SourceBinder.render (b : SourceBinder) : String :=
  match b.param?, b.spelling with
  | some _, some n => s!"the parameter `{n}` of `{b.decl}`"
  | some i, none => s!"parameter {i + 1} (unnamed) of `{b.decl}`"
  | none, some n => s!"the binder `{n}` inside `{b.decl}`"
  | none, none => s!"an unnamed binder inside `{b.decl}`"

/-- An origin, as a reason shows it. -/
def BinderOrigin.render : BinderOrigin → String
  | .source b => b.render
  | .generated d r i => s!"generated {r.render} {i} of `{d}`"
  | .branch site alts path split i text? =>
    let which := (text?.map (·.render)).getD "match"
    let case := " then ".intercalate (path.toList.map fun c => s!"`{c.getString!}`")
    match alts with
    | #[a] => s!"the branch `{a.render}` of the {which} in `{site.decl}`" ++
        (if split then s!", for {case}" else "")
    | _ => s!"generated continuation {i} of the {which} in `{site.decl}`, for {case}, of ambiguous " ++
        s!"alternative: {" or ".intercalate (alts.toList.map fun a => s!"`{a.render}`")}"

/-- **The origins of one lifted declaration**: `params[i]` for its `i`-th parameter (implicit ones
included), and, for the pilot of P20.3, each `fun` of its body by the name the lifter gave the
binder, which is unique in one run of the lifter. -/
structure OriginRecord where
  params : Array OriginView := #[]
  lambdas : Array (Name × OriginView) := #[]
  deriving Inhabited, BEq

/-- The origins of each lifted declaration (`f.L`, `f.G`), kept in the module that declares it and
looked up there, so importing it costs nothing (R7). -/
initialize binderOriginExt : MapDeclarationExtension OriginRecord ←
  mkMapDeclarationExtension `Cleap.Meta.binderOriginExt

/-- The origins recorded for a lifted declaration. -/
def originsOf? (env : Environment) (d : Name) : Option OriginRecord := binderOriginExt.find? env d

/-- Every generated lifted declaration. -/
initialize generatedExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[] }

/-- Looks up a map extension, including imported entries. -/
def findIn {α : Type} [Inhabited α] (ext : MapExt α) (env : Environment) (k : Name) : Option α :=
  (ext.getState env).find? k


/-- Generated theorems, and *bundles*: definitions whose value packs a generated theorem (a
`RefIso`, a transported `Completes`). Audited by rule P (TASK-3i J7): structural, and no axiom
beyond `propext`, `Quot.sound` and `Classical.choice`, so no `sorryAx`. -/
initialize generatedProofExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[] }

/-! ## Declared here, reused here (step E12.1, doc/TASK-E12.md F1, F2)

A generator records a declaration as generated once, in the module that declares it. A later
command that finds the declaration already there and reuses it doesn't record it again: it writes a
*use record* (`generatedUseExt`) instead, which no audit and no coverage count reads; the
registration check (`#registration_check`) reports it as reused. Before step E12 a reused lemma
(`Cleap.Std.add.toRef_rec`) was recorded by every module whose command reached it, so the records
and the extension deltas of the rollback wrapper carried duplicates.

Both entries are this module's own, so rolling back a consumer's command (the shared wrapper,
`Cleap.Meta.Atomic`) removes its declarations and its use records, never the provider's record,
which is an imported module's entry (F2). -/

/-- Which recording extension a use record is about. -/
inductive RecordKind where
  /-- `generatedExt`. -/
  | decl
  /-- `generatedProofExt`. -/
  | proof
  deriving Inhabited, BEq, Repr, DecidableEq

/-- How a record kind is written. -/
def RecordKind.name : RecordKind → String
  | .decl => "decl"
  | .proof => "proof"

/-- **Use records** (F1): `(kind, name)` for each declaration a command reused that a record of
`kind` already lists, in the module that declares it or earlier in this module. Read by the
registration check's report only. -/
initialize generatedUseExt : SimplePersistentEnvExtension (RecordKind × Name)
    (Array (RecordKind × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[] }

/-- Whether `ext` already records `n` where F1 puts the record: at `n`'s declaring module if that
is an imported one, or among this module's own entries. A name an imported module declares but
didn't record (no generator of the declaring module recorded it) is not recorded, so the first
module that records it does, and the audit still covers it. Looks at one module's entries, not
the whole state. -/
def recordedAtHome (ext : SimplePersistentEnvExtension Name (Array Name)) (env : Environment)
    (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (ext.getModuleEntries env i).contains n
  | none => (ext.getEntries env).contains n

/-- Records `n` in `ext`, or writes a use record of kind `k` if F1 finds its record already. -/
def recordOnce (ext : SimplePersistentEnvExtension Name (Array Name)) (k : RecordKind)
    (env : Environment) (n : Name) : Environment :=
  if recordedAtHome ext env n then generatedUseExt.addEntry env (k, n) else ext.addEntry env n

/-- Records generated declarations for the audit, each once (F1). -/
def recordGenerated {m : Type → Type} [Monad m] [MonadEnv m] (ns : Array Name) : m Unit :=
  modifyEnv fun env => ns.foldl (recordOnce generatedExt .decl) env

/-- Records generated theorems and bundles for the audit (rule P), each once (F1). -/
def recordGeneratedProofs {m : Type → Type} [Monad m] [MonadEnv m] (ns : Array Name) : m Unit :=
  modifyEnv fun env => ns.foldl (recordOnce generatedProofExt .proof) env

/-- Generated inductive types (step E6.2, doc/TASK-E6.md Q3): every inductive type a generator
emits, each member of a mutual group. The type audit (`#audit_types`, `Audit/Types.lean`) checks
the group, its constructors, recursors and Lean's auxiliaries, and their safety. -/
initialize generatedTypeExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[] }

/-- Records generated inductive types for the type audit. -/
def recordGeneratedTypes {m : Type → Type} [Monad m] [MonadEnv m] (ns : Array Name) : m Unit :=
  modifyEnv fun env => ns.foldl (fun env n => generatedTypeExt.addEntry env n) env

/-! ## What the audit checked (step E6.1, doc/TASK-E6.md Q1, Q2)

The unit of coverage is a pair of audit kind and declaration name. *Expected* pairs come from the
recording extensions (one per kind, `AuditKind.extension`); *checked* pairs are what an audit
command reports having run, in `auditRunExt`, in the module that ran it. Importing a module whose
audit ran elsewhere contributes nothing: the coverage check reads a job's own module entries only
(Q2). Only the audit commands write this extension (`lake exe coverage` checks the sources). -/

/-- The kinds of audit, one per recording extension. -/
inductive AuditKind where
  /-- A generated definition (`generatedExt`), checked by `#audit_generated`. -/
  | decl
  /-- A generated theorem or bundle (`generatedProofExt`), checked by `#audit_generated`. -/
  | proof
  /-- A declared count gate (`gateDeclExt`), checked by `#count_gate_audit`. -/
  | gate
  /-- A generated inductive type (`generatedTypeExt`), checked by `#audit_types`. -/
  | type
  deriving Inhabited, BEq, Hashable, Repr, DecidableEq, Ord

/-- Every audit kind, in report order. -/
def AuditKind.all : List AuditKind := [.decl, .proof, .gate, .type]

/-- How a kind is written. -/
def AuditKind.name : AuditKind → String
  | .decl => "decl"
  | .proof => "proof"
  | .gate => "gate"
  | .type => "type"

/-- The inverse of `AuditKind.name`. -/
def AuditKind.ofName? (s : String) : Option AuditKind := AuditKind.all.find? (·.name == s)

/-- The recording extension each kind is expected from, as written in reports. -/
def AuditKind.extension : AuditKind → Name
  | .decl => `Cleap.Meta.generatedExt
  | .proof => `Cleap.Meta.generatedProofExt
  | .gate => `Cleap.Meta.gateDeclExt
  | .type => `Cleap.Meta.generatedTypeExt

/-- The command whose run checks a kind. -/
def AuditKind.checkedBy : AuditKind → String
  | .decl | .proof => "#audit_generated"
  | .gate => "#count_gate_audit"
  | .type => "#audit_types"

theorem AuditKind.ofName?_name (k : AuditKind) : AuditKind.ofName? k.name = some k := by
  cases k <;> rfl

/-- Pairs checked by the audit commands run in a module. -/
initialize auditRunExt : SimplePersistentEnvExtension (AuditKind × Name) (Array (AuditKind × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[] }

/-- Records that an audit command checked `ns` with kind `k`. Called by the audit commands only. -/
def recordChecked {m : Type → Type} [Monad m] [MonadEnv m] (k : AuditKind) (ns : Array Name) :
    m Unit :=
  modifyEnv fun env => ns.foldl (fun env n => auditRunExt.addEntry env (k, n)) env

/-- The profile the audit computed for each name it checked, by kind (integration step I2,
doc/CHECKS.md "Integration rules"): `(kind, name, profile)` for `#audit_generated`, and for
`#audit_types` one entry per constant of a generated group, under the group's first member. `lake exe
coverage` sums them per declaring module and compares the sums with that module's pin files in
`Audit/pins/`, so a pin states one module's fact. Written by the audit commands only, after every
check passed. -/
initialize auditProfileExt : SimplePersistentEnvExtension (AuditKind × Name × String)
    (Array (AuditKind × Name × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[] }

/-- Records the profiles an audit command computed. Called by the audit commands only. -/
def recordProfiles {m : Type → Type} [Monad m] [MonadEnv m] (k : AuditKind)
    (ps : Array (Name × String)) : m Unit :=
  modifyEnv fun env => ps.foldl (fun env (n, p) => auditProfileExt.addEntry env (k, n, p)) env

/-- The count gate's bypasses a run of `#count_gate_audit` reported (and its pin accepted), in the
module that ran it. Recorded when the audit runs, so a bypass declared after the audit command in the
same module is not reported, and the coverage check doesn't count it as audited (step E6.1). -/
initialize auditBypassExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[] }

/-- Records the bypasses a run of the gate audit reported. Called by `#count_gate_audit` only. -/
def recordCheckedBypasses {m : Type → Type} [Monad m] [MonadEnv m] (ns : Array Name) : m Unit :=
  modifyEnv fun env => ns.foldl (fun env n => auditBypassExt.addEntry env n) env

/-- The public name of a skeleton, or the name itself. -/
def publicName (env : Environment) (src : Name) : Name :=
  ((skeletonExt.getState env).toList.find? (·.2 == src)).map (·.1) |>.getD src

/-! ## The `logic` attribute syntax

`logic` is the syntax of an attribute, never a token of the command category. The `attr`
category reads a leading identifier-like atom without reserving it, so `logic` stays an
identifier in every importing file (REPORT-3x finding 1). `@[logic]` is intercepted by command
elaborators before Lean's own declaration elaborator runs (`Surface`), so no plain declaration
is made and no `logic` attribute is registered with Lean: a use the interceptor doesn't take
fails with Lean's own error. The tier attributes `logic_narrowing` and `logic_rigid` are
ordinary attributes on existing definitions (`Surface`). -/

/-- `@[logic]`: a logic definition. -/
syntax (name := logicAttr) "logic" : attr

/-- Whether an `attrInstance` node is a `logic` attribute instance. -/
def isLogicAttr (inst : Syntax) : Bool := inst[1].getKind == ``logicAttr

end Cleap.Meta
