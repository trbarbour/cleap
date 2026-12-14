import Lean

/-!
# Experiments.Meta.Ext: environment extensions shared by the generators

Metaprogram module (exempt from the text check by name, see scripts/check-forbidden.sh).

* `skeletonExt` maps the public name of every `logic def` to its skeleton (X2; D6, Q13).
* `liftedTypeExt` maps an inductive type to its generated lifted type (X3; D2).
* `liftedFunExt` maps a definition (a skeleton or an existing definition) to its lift (X4).
* `tierExt` records declared tiers (X5; D20, Q11).
* `generatedExt` lists every generated lifted declaration, for the mechanical check that they
  are structural and axiom-free (TASK-3x, Rules).
-/

open Lean

namespace Exp.Meta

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

/-- Skeleton map: public name ↦ skeleton name. -/
initialize skeletonExt : MapExt Name ← registerMapExt `Exp.Meta.skeletonExt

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
  /-- `T.L.embed`, for the sanity checks. -/
  embed : Name
  deriving Inhabited, Repr

/-- Lifted types: original type ↦ info. -/
initialize liftedTypeExt : MapExt LiftedType ← registerMapExt `Exp.Meta.liftedTypeExt

/-- What the generators know about a lifted function. -/
structure LiftedFun where
  /-- The definition it was lifted from (a skeleton or an existing definition). -/
  source : Name
  /-- The fuel-indexed lift `f.L : Nat → [Supply →] args → result`. -/
  lift : Name
  /-- Whether `f.L` takes a supply after the fuel (D11, D27). -/
  supply : Bool
  deriving Inhabited, Repr

/-- Lifted functions: source definition ↦ info. -/
initialize liftedFunExt : MapExt LiftedFun ← registerMapExt `Exp.Meta.liftedFunExt

/-- The tier of a function in logic mode (D20). -/
inductive Tier where
  /-- `attribute [logic] f`: narrowing lift from the case tree. -/
  | derive
  /-- `attribute [logic rigid] f`: rigid lift (no lifting behind it yet, TASK-3x X5). -/
  | rigid
  deriving Inhabited, Repr, BEq

/-- Declared tiers: function ↦ tier. -/
initialize tierExt : MapExt Tier ← registerMapExt `Exp.Meta.tierExt

/-- Every generated lifted declaration. -/
initialize generatedExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrs => arrs.foldl (· ++ ·) #[] }

/-- Looks up a map extension, including imported entries. -/
def findIn {α : Type} [Inhabited α] (ext : MapExt α) (env : Environment) (k : Name) : Option α :=
  (ext.getState env).find? k

/-- Records generated declarations for the audit. -/
def recordGenerated {m : Type → Type} [Monad m] [MonadEnv m] (ns : Array Name) : m Unit :=
  modifyEnv fun env => ns.foldl (fun env n => generatedExt.addEntry env n) env

/-! ## The `logic` attribute surface

`logic` is never a token of the command category. It is the syntax of an attribute, and the
`attr` category reads a leading identifier-like atom without reserving it, so `logic` and
`rigid` stay usable as identifiers in every importing file. The `@[logic]` and
`attribute [logic …]` forms are intercepted by command elaborators before Lean's own
declaration and `attribute` elaborators run (`LogicDef`, `LiftType`, `Tier`), so no plain
declaration is made and no `logic` attribute is ever registered with Lean: a use the
interceptors don't take fails with Lean's own error. -/

/-- `@[logic]` (a `logic def`, or tier 1 for an existing name) and `@[logic rigid]` (tier 2). -/
syntax (name := logicAttr) "logic" (ppSpace &"rigid")? : attr

/-- Whether an `attrInstance` node is a global `logic` attribute instance. -/
def isLogicAttr (inst : Syntax) : Bool := inst[1].getKind == ``logicAttr

/-- Whether a `logic` attribute instance carries `rigid`. -/
def isRigidAttr (inst : Syntax) : Bool := !inst[1][1].isNone

/-- Checks the attribute instances of one interception site: `logic` must be the only
attribute, global, and appear once. Returns `none` when no `logic` attribute is present (the
site is not ours), and otherwise whether it is `rigid`. -/
def logicAttrOf? {m : Type → Type} [Monad m] [MonadError m]
    (insts : Array Syntax) : m (Option Bool) := do
  let logics := insts.filter isLogicAttr
  if logics.isEmpty then return none
  unless logics.size == 1 && insts.size == 1 do
    throwErrorAt insts[0]! "logic: `logic` must be the only attribute here"
  let inst := logics[0]!
  unless inst[0].isNone || inst[0][0].isNone do
    throwErrorAt inst "logic: `logic` can't be `local` or `scoped`"
  return some (isRigidAttr inst)

/-- The attribute instances of a declaration's modifiers. -/
def declAttrInstances (decl : Syntax) : Array Syntax :=
  let opt := decl[0][1]
  if opt.getNumArgs == 0 then #[] else opt[0][1].getSepArgs

end Exp.Meta
