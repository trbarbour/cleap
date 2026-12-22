import Lean.AddDecl

/-!
# Cleap.Meta.Body: a constant's body, or why there is none (step I15, N5)

Inside a file with a `module` header, a definition whose body its module doesn't expose is shown by the
environment as an **axiom** (`ConstantInfo.axiomInfo`), and so is every imported theorem. A reader that
asks "is this an axiom?" then gives a false alarm; one that walks bodies and finds none could call the
constant clean. `bodyOf` gives each case its own answer, so a reader has to say what it does with a body
that is **not available**: neither clean nor an axiom.

In a legacy file (no `module` header), and for a module imported with `import all`, every body is there.
`requireBodies` is the precondition of a reader of a whole environment: where it holds, no answer of
`ConstantInfo` stands for a missing body. The audit and the coverage check start with it.

It imports only Lean, and states its category by a marker (`Cleap.Category`, second form), so that the
experiment's test can compile this very text as a module (scripts/checks.d/150-I15-modules.sh, T3).
-/

theorem CleapLibraryModule.Cleap.Meta.Body.generator : True := trivial

namespace Cleap.Meta

open Lean

/-- What the environment says of a constant's body. -/
inductive BodyAnswer where
  /-- The body, or the proof. -/
  | value (e : Expr)
  /-- Declared with a body of this kind, which isn't loaded here. Not an axiom, and not known to be clean. -/
  | unavailable (declared : ConstantKind)
  /-- Declared as an axiom. -/
  | isAxiom
  /-- A constant that has no body by its kind: an inductive type, a constructor, a recursor, a quotient. -/
  | none
  /-- Not in the environment. A private name of a module read without `import all` is not. -/
  | unknown

/-- The body of `n`, or why there is none. -/
def bodyOf (env : Environment) (n : Name) : BodyAnswer :=
  match env.find? n with
  | .none => .unknown
  | some (.axiomInfo _) =>
    -- Lean records the kind each constant was declared with. Without a record the answer is `isAxiom`:
    -- a false alarm, never a silent pass.
    match getOriginalConstKind? env n with
    | some .axiom | .none => .isAxiom
    | some k => .unavailable k
  | some (.defnInfo d) => .value d.value
  | some (.thmInfo t) => .value t.value
  | some (.opaqueInfo o) => .value o.value
  | some (.quotInfo _) | some (.inductInfo _) | some (.ctorInfo _) | some (.recInfo _) => .none

/-- The imported constants whose bodies aren't loaded. Empty for an environment imported by a legacy
file, or by `importModules` at its default level. -/
def hiddenBodies (env : Environment) : List Name :=
  env.constants.map₁.fold (init := []) fun out n _ =>
    if bodyOf env n matches .unavailable _ then n :: out else out

/-- **The precondition of a walk over bodies**: every imported constant's body is loaded. The error names
some that are not, so a walk that would call them axioms, or clean, isn't started. -/
def requireBodies (env : Environment) : Except String Unit :=
  match hiddenBodies env with
  | [] => .ok ()
  | ns => .error s!"the bodies of {ns.length} imported constants are not available, e.g. \
      {(ns.toArray.qsort Name.lt).toList.take 3}: read them from a file without a `module` header, or with `import all`"

end Cleap.Meta
