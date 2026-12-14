/-
`audit`: semantic checks on the compiled KicsLean environment.

The text check in `scripts/check-forbidden.sh` catches forbidden keywords in
the sources; this tool checks what the kernel actually received, so it also
catches `sorry` produced by tactics (`admit`, a failing `decide` with error
recovery), `native_decide` (axiom `Lean.ofReduceBool`), axioms reached through
helper definitions, and well-founded recursion, none of which a text search
sees reliably.

Each rule names the requirement it enforces; doc/CHECKS.md has the full table.

Usage: `lake exe audit [--axiom-free MODULE]... [ROOT ...]`
(default roots: `KicsLean Bench Cleap.Prelude`; default axiom-free modules:
`KicsLean.Core KicsLean.Lifted Cleap.Prelude`). Every module whose name is a root or starts
with a root is audited.
Exit code 0 when no rule is violated, 1 on a violation, 2 on bad arguments.
-/
import Lean

open Lean

namespace Audit

/-- Axioms a declaration may depend on (TASK.md acceptance criteria). -/
def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- Default modules whose non-theorem declarations must use no axioms at all
(TASK.md: "`#print axioms` reports no axioms for any lifted definition"). -/
def defaultAxiomFree : List Name :=
  [`KicsLean.Core, `KicsLean.Lifted, `KicsLean.Rigid, `Cleap.Prelude]

/-- Default roots: the library, the bench executable, and the runtime part of the Cleap
generator that generated code refers to (doc/TASK-3y.md). The generator's metaprograms are not
audited here (they may use `partial def`); the code they generate is (`#audit_generated`). -/
def defaultRoots : List Name := [`KicsLean, `Bench, `Cleap.Prelude]

/-- Command-line configuration. -/
structure Config where
  roots : List Name
  axiomFree : List Name

/-- Parses `[--axiom-free MODULE]... [ROOT ...]`. -/
def parseArgs : List String → Except String (List Name × List Name)
  | [] => .ok ([], [])
  | "--axiom-free" :: m :: rest => do
      let (rs, afs) ← parseArgs rest
      .ok (rs, m.toName :: afs)
  | ["--axiom-free"] => .error "--axiom-free needs a module name"
  | a :: rest => do
      if a.startsWith "-" then .error s!"unknown option {a}"
      let (rs, afs) ← parseArgs rest
      .ok (a.toName :: rs, afs)

def Config.ofArgs (args : List String) : Except String Config := do
  let (rs, afs) ← parseArgs args
  return { roots := if rs.isEmpty then defaultRoots else rs
           axiomFree := if afs.isEmpty then defaultAxiomFree else afs }

/-- Constants whose direct use marks a definition as non-structural
(L3 and D3: lifted code is structural; no well-founded recursion and no
`partial_fixpoint`). -/
def nonStructuralMarkers : List Name :=
  [``WellFounded.fix, ``WellFounded.fixF, `Lean.Order.fix]

/-- A rule violation, for reporting. -/
structure Violation where
  decl : Name
  rule : String
  detail : String

def Violation.render (v : Violation) : String :=
  s!"{v.rule}: {v.decl}: {v.detail}"

def isAudited (roots : List Name) (mod : Name) : Bool :=
  roots.any (·.isPrefixOf mod)

/-- Suffix of the compiler-only companion of a recursive definition. -/
def unsafeRecSuffix : Name := `_unsafe_rec

def isUnsafeRecCompanion : Name → Bool
  | .str _ "_unsafe_rec" => true
  | _ => false

def isTheorem : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

/-- Checks one constant `n` declared in module `mod`. -/
def checkConst (cfg : Config) (env : Environment) (mod n : Name) (ci : ConstantInfo) :
    CoreM (List Violation) := do
  let mut vs : List Violation := []
  -- R1 (L9): nothing unsafe.
  if ci.isUnsafe then
    vs := ⟨n, "R1 unsafe", "declaration is unsafe"⟩ :: vs
  -- R2 (L3): nothing partial. Lean 4.25 compiles `partial def f` to an
  -- `opaque f` plus a partial companion `f._unsafe_rec`; it also emits such a
  -- companion, for the code generator only, for every recursive definition,
  -- structural ones included. So the companion itself is not a violation, and
  -- an opaque with a companion is.
  if ci.isPartial && !isUnsafeRecCompanion n then
    vs := ⟨n, "R2 partial", "declaration is partial"⟩ :: vs
  if ci matches .opaqueInfo _ && env.contains (n ++ unsafeRecSuffix) then
    vs := ⟨n, "R2 partial", "declared with `partial def`"⟩ :: vs
  -- R3 (L9): no implemented_by.
  if let some impl := Compiler.getImplementedBy? env n then
    vs := ⟨n, "R3 implemented_by", s!"implemented by {impl}"⟩ :: vs
  -- R4 (L9): no @[extern].
  if isExtern env n then
    vs := ⟨n, "R4 extern", "declaration is @[extern]"⟩ :: vs
  -- R5 (L9): no axioms declared by the package itself.
  if ci matches .axiomInfo _ then
    vs := ⟨n, "R5 axiom", "package declares an axiom"⟩ :: vs
  -- R6 (L3, D3): definitions are structural.
  if let .defnInfo d := ci then
    let used := d.value.getUsedConstants
    for m in nonStructuralMarkers do
      if used.contains m then
        vs := ⟨n, "R6 non-structural", s!"uses {m}"⟩ :: vs
  -- R7 (TASK acceptance) and R8 (lifted code is axiom-free).
  let axs ← collectAxioms n
  let bad := axs.filter (fun a => !allowedAxioms.contains a)
  unless bad.isEmpty do
    vs := ⟨n, "R7 axioms", s!"depends on {bad.toList}"⟩ :: vs
  if !isTheorem ci && cfg.axiomFree.contains mod && !axs.isEmpty then
    vs := ⟨n, "R8 axiom-free", s!"definition depends on {axs.toList}"⟩ :: vs
  return vs

/-- Audits every constant declared in an audited module. -/
def auditEnv (cfg : Config) (env : Environment) :
    CoreM (Nat × List Violation) := do
  let mut count := 0
  let mut vs : List Violation := []
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless isAudited cfg.roots mod do continue
    count := count + 1
    vs := (← checkConst cfg env mod n ci) ++ vs
  return (count, vs)

end Audit

def main (args : List String) : IO UInt32 := do
  let cfg ← match Audit.Config.ofArgs args with
    | .ok c => pure c
    | .error e => IO.eprintln s!"audit: {e}"; return 2
  let roots := cfg.roots
  initSearchPath (← findSysroot)
  let env ← importModules (roots.map ({ module := · })).toArray {}
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default }
  let ((count, vs), _) ← (Audit.auditEnv cfg env).toIO ctx { env }
  let sorted := vs.toArray.qsort (fun a b => a.render < b.render)
  for v in sorted do
    IO.eprintln v.render
  -- A vacuous pass would hide a misconfigured root list.
  if count == 0 then
    IO.eprintln s!"audit: no declarations found under {roots}"
    return 1
  if sorted.isEmpty then
    IO.println s!"audit: {count} declarations under {roots}, no violations"
    return 0
  IO.eprintln s!"audit: {sorted.size} violation(s) in {count} declarations"
  return 1
