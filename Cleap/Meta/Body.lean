import Lean.AddDecl
import Lean.DeclarationRange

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
  /-- The value of an opaque constant. It shows that the type has an element and is never unfolded, so it needn't
  be what the constant does: a recursion that Lean doesn't check is one, and its program is somewhere else. -/
  | sealed (e : Expr)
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
  | some (.opaqueInfo o) => .sealed o.value
  | some (.quotInfo _) | some (.inductInfo _) | some (.ctorInfo _) | some (.recInfo _) => .none

/-- The value of a definition or the proof of a theorem; none for an opaque constant, as for an axiom.
**Use this and not `ConstantInfo.value?`** where the constant may be a theorem: from Lean 4.36 at the latest
that one answers `none` for a theorem, and a walk that takes `none` for "names nothing" then passes over
every proof. -/
def valueOrProof? : ConstantInfo → Option Expr
  | .defnInfo d => some d.value
  | .thmInfo t => some t.value
  | _ => Option.none

/-! ## Which constants a body uses (step I17, U3a)

Lean puts parts of a definition into auxiliary definitions beside it. Which parts depends on the version:
up to 4.25 the body of a structural recursion stays in the definition, and by 4.36 it is in `f._f`; a
recursion on a measure is in `f._unary`, a mutual one in `f._mutual`. A reader that takes the constants
of `f`'s own value sees none of `f`'s calls there, and "calls nothing" is an answer that loses evidence
without a message. So everything that asks which functions a definition calls asks `usesOf` or `bodyUses`.

A walk that follows *every* constant to its own body needs none of this: it meets the auxiliary as a
constant. doc/trace/I17.md lists the readers of both kinds. -/

/-- What an auxiliary constant that Lean makes holds, by the last part of its name. -/
inductive AuxiliaryKind where
  /-- A part of the definition's program: its uses are the definition's. -/
  | body
  /-- A proof, a case split, a size function, a tactic block of a default argument: it can't call what the
  definition calls, except through arguments that the definition itself names. -/
  | noCalls
  deriving DecidableEq, Repr

/-- The auxiliary forms known, on Lean 4.25.0 and 4.36.0. The part of the name after the underscore, with
its numbers taken off. -/
def auxiliaryForms : List (String × AuxiliaryKind) :=
  [("_f", .body), ("_unary", .body), ("_mutual", .body), ("_aux", .body), ("_private", .body),
   ("_proof", .noCalls), ("_simp", .noCalls), ("_sparseCasesOn", .noCalls), ("_sizeOf", .noCalls),
   ("_sizeOf_inst", .noCalls), ("_auto", .noCalls), ("_autoParam", .noCalls)]

/-- The form of an auxiliary's name: its last part without numbers (`_proof_1_2` is `_proof`). `none` for a
name that isn't an auxiliary's: its last part doesn't begin with an underscore. -/
def auxiliaryForm? : Name → Option String
  | .str _ s =>
    if !s.startsWith "_" then none else
    let kept := (s.splitOn "_").reverse.dropWhile fun part => part.isNat
    some ("_".intercalate kept.reverse)
  | _ => none

/-- The constants that the expression `v` uses, those of Lean's auxiliary definitions included, without
repeats: those that `v` names first, then those of each auxiliary. An auxiliary is in the answer too. **An auxiliary of an unknown
form is an error**: it may hold calls, and a later version of Lean may make it. A constant whose name only
looks like one, because its author chose it, has a place in a source file, and is an ordinary constant. -/
def usesThrough (env : Environment) (v : Expr) : Except String (Array Name) := do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  -- The expressions still to read; the last one is next.
  let mut todo : Array Expr := #[v]
  while h : todo.size > 0 do
    let e := todo.back
    todo := todo.pop
    for c in e.getUsedConstants do
      if seen.contains c then continue
      seen := seen.insert c
      out := out.push c
      let some form := auxiliaryForm? c | continue
      match auxiliaryForms.lookup form with
      | some .noCalls => pure ()
      | some .body =>
        match bodyOf env c with
        | .value w => todo := todo.push w
        | _ => throw s!"the body of the auxiliary definition `{c}` isn't available, so what it uses isn't known"
      | none =>
        unless (declRangeExt.find? env c).isSome do
          throw s!"`{c}` is an auxiliary definition of a form that `Cleap.Meta.usesThrough` doesn't know; \
            say in `Cleap.Meta.auxiliaryForms` whether it holds a part of a program"
  return out

/-- The constants that the body of `f` uses, as `usesThrough` reads them. **An empty answer says one thing**: there
is a body, and it uses nothing. Where there is no body to read, that is an error with its own reason (step I21, R2);
a walk that meets constants of every kind asks `bodilessKind` or `bodyOf` first, and says what it does with each. -/
def usesOf (env : Environment) (f : Name) : Except String (Array Name) :=
  let unknown (why : String) := .error s!"what the body of `{f}` uses isn't known: {why}"
  match bodyOf env f with
  | .value v => (usesThrough env v).mapError fun why => s!"what the body of `{f}` uses: {why}"
  | .sealed _ => unknown "it is opaque, so its value needn't be its program"
  | .isAxiom => unknown "it is an axiom"
  | .none => unknown "a constant of its kind has no body"
  | .unavailable _ => unknown "the body isn't loaded"
  | .unknown => unknown s!"`{f}` isn't declared"

/-- Whether `n` is a type, a constructor, a recursor or a quotient constant: a walk that meets one has no body to go
through, and goes on. True for these alone, so an axiom, an opaque constant or a missing body still stops it. -/
def bodilessKind (env : Environment) (n : Name) : Bool := bodyOf env n matches .none

/-- `usesOf` in a monad of the elaborator; its error is the elaborator's. -/
def bodyUses {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m] (f : Name) : m (Array Name) := do
  match usesOf (← getEnv) f with
  | .ok used => return used
  | .error why => throwError why

/-! ## Which recursions aren't structural (U3) -/

/-- **The constants that mark a recursion that isn't structural**, by which the audits refuse it (L3, D3).
This is the one list; `Audit.Main`, `Cleap.Meta.AuditChecks` and `Experiments.Meta.Audit` read it. A list
of names doesn't show that it is complete: `Cleap/Tests/BodyUses.lean` compiles a definition of each kind
and requires that the audit refuses it on this version of Lean. (`WellFounded.Nat.fix` is
what a measure in `Nat` compiles to on 4.36.0; 4.25.0 has no such constant, so its name isn't checked here.) -/
def nonStructural : List Name :=
  [``WellFounded.fix, ``WellFounded.fixF, `WellFounded.Nat.fix, ``Lean.Order.fix]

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

theorem trial_edit : True := trivial

end Cleap.Meta
