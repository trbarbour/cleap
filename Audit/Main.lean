/-
`audit`: semantic checks on the compiled KicsLean environment.

The text check in `scripts/check-forbidden.sh` catches forbidden keywords in
the sources; this tool checks what the kernel actually received, so it also
catches `sorry` produced by tactics (`admit`, a failing `decide` with error
recovery), `native_decide` (axiom `Lean.ofReduceBool`), axioms reached through
helper definitions, and well-founded recursion, none of which a text search
sees reliably.

Each rule names the requirement it enforces; doc/CHECKS.md has the full table.

Usage: `lake exe audit [--axiom-free MODULE]... [--profile-root MODULE]...
[--exclude MODULE]... [--emit-exceptions] [--report] [--self-test-exceptions] [ROOT ...]`
(default roots: `KicsLean Bench Cleap.Prelude`; default axiom-free modules:
`KicsLean.Core KicsLean.Lifted KicsLean.Rigid Cleap.Prelude`). Every module whose name is a
root or starts with a root is audited by R1–R8. Without explicit roots, R1–R8 also cover every
library module of the inventory (`Cleap.Meta.Inventory.libraryEntries`, step E4), exactly: a library
module the run did not reach is a violation. For the generator's metaprograms
(`Cleap.Meta.Inventory.metaprograms`) only R2 and R6 findings are waived, and listed.

Rule R9 (TASK-A1, check 3 and the exception list) covers every theorem in the modules under
the profile roots (default `KicsLean Bench Cleap CleapTests`, or the roots when roots are given
and no profile root is; without explicit roots the environment loaded is the inventory's
`Audit.Inventory.mainEnvironment`, step E4), and every declaration a generator recorded there,
except in the
excluded modules and their submodules (default `Cleap.Tests.AuditSelfTest`, the self-test's
deliberately bad fixtures, and `Cleap.Meta`, the generator's metaprograms, whose structures'
automatic theorems are not verified claims). R9 accepts a use listed in `exceptions` or in
`deliberate` (permanent test subjects). Rule R10 checks that the declared axioms of the main
environment are exactly `fixtureAxioms`. `--emit-exceptions` prints the current inventory as the Lean source of
`Audit/ExceptionData.lean` (reasons and next steps kept from the list for roots already in it)
and exits 0; `--report` prints the inventory grouped by root; `--self-test-exceptions` checks
against the self-test's list instead of the real one.
Before any rule the run requires every imported body to be loaded, as in a legacy file (step I15, N5).
Exit code 0 when no rule is violated, 1 on a violation or a missing body, 2 on bad arguments.
-/
import Lean
import Cleap.Meta.AuditChecks
import Cleap.Meta.Body
import Audit.ExceptionData
import Audit.TestSubjects
import Audit.Inventory

open Lean

namespace Audit

/-- Axioms a declaration may depend on (TASK.md acceptance criteria). -/
def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- Default modules whose non-theorem declarations must use no axioms at all
(TASK.md: "`#print axioms` reports no axioms for any lifted definition"). -/
def defaultAxiomFree : List Name :=
  [`KicsLean.Core, `KicsLean.Lifted, `KicsLean.Rigid, `Cleap.Prelude]

/-- Default roots: the library, the bench executable, and the runtime part of the Cleap
generator that generated code refers to (doc/TASK-3y.md). Without explicit roots the run adds
every library module of the inventory (step E4); the metaprograms among them get the R2/R6
waiver, and the code they generate is audited by `#audit_generated`. -/
def defaultRoots : List Name := [`KicsLean, `Bench, `Cleap.Prelude]

/-- Default modules of rule R9: the runtime, the generator, and its tests with every generated
declaration (TASK-A1, A1.2). -/
def defaultProfileRoots : List Name := [`KicsLean, `Bench, `Cleap, `CleapTests]

/-- Modules R9 skips by default: deliberately bad fixtures of the self-test. -/
def defaultExcluded : List Name := [`Cleap.Tests.AuditSelfTest, `Cleap.Meta]

/-- What the run does besides auditing. -/
inductive Mode where
  | audit
  | emitExceptions
  | report
  deriving BEq

/-- Command-line configuration. -/
structure Config where
  roots : List Name
  axiomFree : List Name
  profileRoots : List Name
  excluded : List Name
  mode : Mode
  /-- Load the inventory's main environment too (step E4.3b): the default run, with no roots and no
  profile roots given. The rules' scopes are unchanged; only what is loaded widens. -/
  loadInventory : Bool
  /-- Modules audited by R1–R8 by exact name (step E4, Fable's ruling 3): the inventory's library
  list on the default run, beside the prefix roots. -/
  exactRoots : NameSet := {}
  /-- Check R9 against `selfTestExceptions` instead of the real list (`scripts/test-checks.sh`). -/
  selfTestList : Bool

/-- The arguments as given, before defaults. -/
structure RawArgs where
  roots : List Name := []
  axiomFree : List Name := []
  profileRoots : List Name := []
  excluded : List Name := []
  mode : Mode := .audit
  selfTestList : Bool := false

/-- Parses the command line (see the module comment). -/
def parseArgs : List String → Except String RawArgs
  | [] => .ok {}
  | "--axiom-free" :: m :: rest => do
      let r ← parseArgs rest
      .ok { r with axiomFree := m.toName :: r.axiomFree }
  | "--profile-root" :: m :: rest => do
      let r ← parseArgs rest
      .ok { r with profileRoots := m.toName :: r.profileRoots }
  | "--exclude" :: m :: rest => do
      let r ← parseArgs rest
      .ok { r with excluded := m.toName :: r.excluded }
  | "--emit-exceptions" :: rest => do
      let r ← parseArgs rest
      .ok { r with mode := .emitExceptions }
  | "--report" :: rest => do
      let r ← parseArgs rest
      .ok { r with mode := .report }
  | "--self-test-exceptions" :: rest => do
      let r ← parseArgs rest
      .ok { r with selfTestList := true }
  | [o] => if o == "--axiom-free" || o == "--profile-root" || o == "--exclude" then
        .error s!"{o} needs a module name"
      else if o.startsWith "-" then .error s!"unknown option {o}"
      else .ok { roots := [o.toName] }
  | a :: rest => do
      if a.startsWith "-" then .error s!"unknown option {a}"
      let r ← parseArgs rest
      .ok { r with roots := a.toName :: r.roots }

def Config.ofArgs (args : List String) : Except String Config := do
  let r ← parseArgs args
  let roots := if r.roots.isEmpty then defaultRoots else r.roots
  return { roots
           axiomFree := if r.axiomFree.isEmpty then defaultAxiomFree else r.axiomFree
           profileRoots := if !r.profileRoots.isEmpty then r.profileRoots
             else if r.roots.isEmpty then defaultProfileRoots else r.roots
           excluded := if !r.excluded.isEmpty then r.excluded
             else if r.roots.isEmpty then defaultExcluded else []
           mode := r.mode
           loadInventory := r.roots.isEmpty && r.profileRoots.isEmpty
           exactRoots := if r.roots.isEmpty then Cleap.Meta.Inventory.librarySet else {}
           selfTestList := r.selfTestList }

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
def checkConst (cfg : Config) (env : Environment) (mod n : Name) (ci : ConstantInfo)
    (axs : Array Name) : CoreM (List Violation) := do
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
  -- R7 (TASK acceptance) and R8 (lifted code is axiom-free). `axs` is check 3's transitive walk,
  -- memoized across constants (step E4: the library list made a fresh walk per constant too slow).
  let bad := axs.filter (fun a => !allowedAxioms.contains a)
  unless bad.isEmpty do
    vs := ⟨n, "R7 axioms", s!"depends on {bad.toList}"⟩ :: vs
  if !isTheorem ci && cfg.axiomFree.contains mod && !axs.isEmpty then
    vs := ⟨n, "R8 axiom-free", s!"definition depends on {axs.toList}"⟩ :: vs
  return vs

/-- Audits every constant declared in an audited module. -/
def auditEnv (cfg : Config) (env : Environment) (memo : Cleap.Meta.AxiomMemo) :
    CoreM (Nat × List Violation) := do
  let mut count := 0
  let mut memo := memo
  let mut vs : List Violation := []
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless isAudited cfg.roots mod || cfg.exactRoots.contains mod do continue
    count := count + 1
    let (axs, memo') := (Cleap.Meta.axiomsOf env n).run memo
    memo := memo'
    vs := (← checkConst cfg env mod n ci axs) ++ vs
  return (count, vs)

/-! ## The metaprograms' waiver and the fixture axioms (step E4, Fable's ruling 3) -/

/-- Whether a violation is waived for a metaprogram: R2 (partial) or R6 (non-structural) only. -/
def isWaivable (v : Violation) : Bool :=
  v.rule.startsWith "R2 " || v.rule.startsWith "R6 "

/-- The module that declares `n`, if it is imported. -/
def moduleOfDecl (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

/-- Splits R1–R8's violations into those kept and those waived for the metaprograms
(`Cleap.Meta.Inventory.metaprograms`), and checks the list: each entry a library module of the
generator or the bridge, listed once, and with at least one waived finding (else stale). The list is
checked only on a run over the inventory (`check`). -/
def applyWaiver (env : Environment) (vs : List Violation) (check : Bool) :
    List Violation × List Violation := Id.run do
  let metas : NameSet := Cleap.Meta.Inventory.metaprograms.foldl (·.insert ·) {}
  let mut kept : List Violation := []
  let mut waived : List Violation := []
  for v in vs do
    match moduleOfDecl env v.decl with
    | some m => if metas.contains m && isWaivable v then waived := v :: waived else kept := v :: kept
    | none => kept := v :: kept
  if check then
    let cats : NameMap Cleap.Meta.Inventory.Category := Cleap.Meta.Inventory.libraryEntries.foldl (fun c (m, k, _) => c.insert m k) {}
    let mut seen : NameSet := {}
    for m in Cleap.Meta.Inventory.metaprograms do
      if seen.contains m then kept := ⟨m, "R2/R6 waiver", "module listed twice"⟩ :: kept
      seen := seen.insert m
      match cats.find? m with
      | some .generator | some .bridge => pure ()
      | some c => kept := ⟨m, "R2/R6 waiver", s!"a {c.describe} module cannot be waived"⟩ :: kept
      | none => kept := ⟨m, "R2/R6 waiver", "not a library module"⟩ :: kept
      unless waived.any (fun v => moduleOfDecl env v.decl == some m) do
        kept := ⟨m, "R2/R6 waiver", "no R2 or R6 finding: remove the module from the list"⟩ :: kept
  return (kept, waived)

/-- **Fixture axioms** (ruling 3): every axiom declared by a project module of the main environment
is listed in `fixtureAxioms`; an entry that is not declared, or that is declared in a library
module, is a violation. -/
def checkFixtureAxioms (env : Environment) (fixtureAxioms : List Name) : List Violation := Id.run do
  let lib := Cleap.Meta.Inventory.librarySet
  let project : NameSet := Audit.Inventory.mainEnvironment.foldl (·.insert ·) {}
  let mut vs : List Violation := []
  for (n, ci) in env.constants.map₁.toList do
    if ci matches .axiomInfo _ then
      if let some m := moduleOfDecl env n then
        if project.contains m && !fixtureAxioms.contains n then
          vs := ⟨n, "fixture axioms", s!"axiom declared in {m}, not on the list of fixture axioms"⟩ :: vs
  for a in fixtureAxioms do
    match env.find? a with
    | some (.axiomInfo _) =>
      if let some m := moduleOfDecl env a then
        if Cleap.Meta.Inventory.isLibraryModule lib m then
          vs := ⟨a, "fixture axioms", s!"a fixture axiom in the library module {m}"⟩ :: vs
    | _ => vs := ⟨a, "fixture axioms", "listed but no such axiom is declared"⟩ :: vs
  return vs

/-! ## Rule R9: check 3 and the exception list (TASK-A1, A1.2) -/

open Cleap.Meta (axiomsOf pathTo classicalRoots renderPath AxiomMemo)

/-- Whether `n` was declared by this package rather than by Lean itself. -/
def inThisPackage (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx => match env.header.moduleNames[idx.toNat]? with
    | some m => !([`Init, `Std, `Lean, `Lake].any (·.isPrefixOf m))
    | none => false

def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

/-- The declarations R9 covers: every theorem in the profile modules, and every declaration a
generator recorded there; internal auxiliaries are covered through the declarations that use
them. Sorted by name. -/
def r9Scope (cfg : Config) (env : Environment) : Array Name := Id.run do
  let inScope (n : Name) : Bool := match moduleOf env n with
    | some m => isAudited cfg.profileRoots m && !isAudited cfg.excluded m
    | none => false
  let mut out : NameSet := {}
  for (n, ci) in env.constants.map₁.toList do
    if ci matches .thmInfo _ && !n.isInternal && inScope n then out := out.insert n
  for n in Cleap.Meta.generatedExt.getState env ++ Cleap.Meta.generatedProofExt.getState env do
    if inScope n then out := out.insert n
  return out.toList.toArray.qsort Name.lt

/-- One declaration's need for `Classical.choice`: its roots, each with the core constant it
enters through. -/
structure Need where
  decl : Name
  roots : Array (Name × Name)

/-- The declarations in scope that need `Classical.choice`, with their roots. -/
def classicalNeeds (env : Environment) (scope : Array Name) : StateM AxiomMemo (Array Need) := do
  let mut out := #[]
  for n in scope do
    if (← axiomsOf env n).contains ``Classical.choice then
      out := out.push { decl := n, roots := ← classicalRoots env (inThisPackage env) n }
  return out

/-- The violations and warnings of R9. -/
def checkExceptions (env : Environment) (needs : Array Need) (groups : List ExceptionGroup)
    (wholeList : Bool) (deliberate : List ExceptionGroup := []) (scope : NameSet := {})
    (deliberateWhole : Bool := wholeList) :
    StateM AxiomMemo (List Violation × List String) := do
  let mut vs : List Violation := []
  let mut warns : List String := []
  -- The list itself is checked only on a run over the default profile modules, where every
  -- listed name must exist (a fixture run loads other modules).
  let groupsChecked := if wholeList then groups else []
  -- The deliberate uses live in an example module, so their names are checked only on a run that
  -- loaded the whole main environment (`deliberateWhole`), not merely the default profile roots.
  let deliberateChecked := if deliberateWhole then deliberate else []
  -- Deliberate uses (E4.3b): every name exists, every entry in R9's scope (`scope`; a declaration
  -- removed by `--exclude` is not judged) is still needed (else the test has lost its subject: a
  -- violation, not a warning), and no root is in a library module.
  let lib := Cleap.Meta.Inventory.librarySet
  for g in deliberateChecked do
    unless env.contains g.root do
      vs := ⟨g.root, "R9 deliberate", "root on the list of deliberate uses is not declared"⟩ :: vs
    if let some m := moduleOf env g.root then
      if Cleap.Meta.Inventory.isLibraryModule lib m then
        vs := ⟨g.root, "R9 deliberate", s!"a deliberate use in the library module {m}"⟩ :: vs
    for d in g.decls do
      if !env.contains d then
        vs := ⟨d, "R9 deliberate", s!"listed under {g.root} but not declared"⟩ :: vs
      else if scope.contains d && !needs.any (fun nd => nd.decl == d && nd.roots.any (·.1 == g.root)) then
        vs := ⟨d, "R9 deliberate", s!"no longer needs Classical.choice through {g.root}: \
          the test has lost its subject"⟩ :: vs
  let groups := groups ++ deliberate
  -- Every name on the list exists.
  for g in groupsChecked do
    unless env.contains g.root do
      vs := ⟨g.root, "R9 exceptions", "root on the exception list is not declared"⟩ :: vs
    for d in g.decls do
      unless env.contains d do
        vs := ⟨d, "R9 exceptions", s!"listed under {g.root} but not declared"⟩ :: vs
  -- Every need is listed.
  for nd in needs do
    for (r, e) in nd.roots do
      let listed := groups.any fun g => g.root == r && g.decls.contains nd.decl
      unless listed do
        let p ← pathTo env nd.decl ``Classical.choice
        vs := ⟨nd.decl, "R9 classical", s!"needs Classical.choice through {r} (via {e}), \
          not on the exception list: {renderPath p}"⟩ :: vs
  -- The list only shrinks: an entry that is no longer needed is reported.
  for g in groupsChecked do
    for d in g.decls do
      let still := needs.any fun nd => nd.decl == d && nd.roots.any (·.1 == g.root)
      if env.contains d && !still then
        warns := s!"R9 warning: {d} no longer needs Classical.choice through {g.root}; \
          remove it from the exception list" :: warns
  return (vs, warns.reverse)

/-- The exception list of the self-test (`--self-test-exceptions`, `scripts/test-checks.sh`),
over `AuditFixtures/Classical.lean`: one entry that admits `usesEm` but not `viaHelper`, which
needs choice through the same root; one stale entry, which must give a warning; and one
unknown name, which must be a violation. -/
def selfTestExceptions : List ExceptionGroup :=
  [{ root := `AuditFixtures.Classical.usesEm, uses := [``Classical.em]
     reason := "fixture", next := "none"
     decls := [`AuditFixtures.Classical.usesEm] },
   { root := `AuditFixtures.Classical.constructive, uses := []
     reason := "fixture: stale", next := "none"
     decls := [`AuditFixtures.Classical.constructive] },
   { root := `AuditFixtures.Classical.usesEm, uses := [``Classical.em]
     reason := "fixture: unknown name", next := "none"
     decls := [`AuditFixtures.Classical.noSuchTheorem] }]

/-- The inventory grouped by root: root, the core constants it uses, its dependants. -/
def groupByRoot (needs : Array Need) : Array (Name × Array Name × Array Name) := Id.run do
  let mut m : NameMap (NameSet × NameSet) := {}
  for nd in needs do
    for (r, e) in nd.roots do
      let (es, ds) := (m.find? r).getD ({}, {})
      m := m.insert r (es.insert e, ds.insert nd.decl)
  let arr := m.toList.toArray.map fun (r, es, ds) =>
    (r, es.toList.toArray.qsort Name.lt, ds.toList.toArray.qsort Name.lt)
  return arr.qsort fun a b => a.1.lt b.1

/-- Lean source for a name. -/
def nameSrc (n : Name) : String := "`" ++ n.toString

/-- A string literal. -/
def strSrc (s : String) : String := s.quote

/-- The Lean source of `Audit/ExceptionData.lean` for the current inventory, keeping the
reasons and next steps of roots already on the list. -/
def emitExceptions (needs : Array Need) (old : List ExceptionGroup) : String := Id.run do
  let mut out := "import Audit.Exceptions\n\n/-! The exception list (TASK-A1, V4); see \
    `Audit/Exceptions.lean`. Generated by\n`lake exe audit --emit-exceptions`, then given \
    reasons and next steps by hand. -/\n\nnamespace Audit\n\n\
    def exceptions : List ExceptionGroup := [\n"
  let groups := groupByRoot needs
  for h : i in [:groups.size] do
    let (r, es, ds) := groups[i]
    let prev := old.find? (·.root == r)
    let reason := (prev.map (·.reason)).getD "TODO"
    let next := (prev.map (·.next)).getD "TODO"
    let usesSrc := ", ".intercalate (es.toList.map nameSrc)
    out := out ++ "  { root := " ++ nameSrc r ++ "\n    uses := [" ++ usesSrc ++ "]\n" ++
      "    reason := " ++ strSrc reason ++ "\n    next := " ++ strSrc next ++ "\n    decls := [\n"
    for h : j in [:ds.size] do
      let sep := if j + 1 == ds.size then "]" else ","
      out := out ++ s!"      {nameSrc ds[j]}{sep}\n"
    let sep := if i + 1 == groups.size then " }" else " },"
    out := out ++ s!"   {sep}\n"
  out := out ++ "]\n\nend Audit\n"
  return out

/-! ## Library facts against the list (step I9, L2, T2) -/

/-- **L2 and T2 on the loaded environment**: for every module of the inventory that this run loaded,
the category it states in the environment (`Cleap.Meta.Inventory.categoryOf?`, from its command or
its marker) passes the leaf check against the list (`Audit.Inventory.factViolations`); the library
set the policies read (`librarySetOf`) equals the list's library modules among those loaded; and the
facts read from the module's text (`Audit.Inventory.textFacts`, what `lake exe inventory` checks)
equal the environment's, so the two readers can't drift apart. Run from the repository's root. -/
def checkFacts (env : Environment) : IO (List Violation) := do
  let inv := Audit.Inventory.inventory
  let listed : NameSet := inv.foldl (fun s (m, _, _) => s.insert m) {}
  let loaded := env.header.moduleNames.toList.filter listed.contains
  let loadedSet : NameSet := loaded.foldl (·.insert ·) {}
  let mut vs : List Violation := []
  let mut facts : List (Name × List Cleap.Meta.Inventory.Category) := []
  for m in loaded do
    let envCats := (Cleap.Meta.Inventory.categoryOf? env m).toList
    unless envCats.isEmpty do facts := (m, envCats) :: facts
    let path : System.FilePath := (m.components.map toString |> String.intercalate "/") ++ ".lean"
    if ← path.pathExists then
      let (textCats, errs) := Audit.Inventory.textFacts m (← IO.FS.readFile path)
      for e in errs do vs := ⟨m, "I9 facts", e⟩ :: vs
      if textCats != envCats then
        vs := ⟨m, "I9 T2", s!"the text states {textCats.map (·.keyword)}, the environment {envCats.map (·.keyword)}"⟩ :: vs
    else vs := ⟨m, "I9 T2", s!"no file {path} to read the module's fact from"⟩ :: vs
  for e in Audit.Inventory.factViolations (inv.filter fun (m, _, _) => loadedSet.contains m) facts do
    vs := ⟨`I9, "I9 facts", e⟩ :: vs
  -- L2: the environment's library set is the list's, on every module loaded.
  let envLib := Cleap.Meta.Inventory.librarySetOf env
  for (m, c, _) in inv do
    if loadedSet.contains m && c.isLibrary != envLib.contains m then
      vs := ⟨m, "I9 L2", s!"the list says {c.describe}, the environment's library set {if envLib.contains m then "holds" else "lacks"} it"⟩ :: vs
  for m in envLib.toList do
    unless loadedSet.contains m do
      vs := ⟨m, "I9 L2", "in the environment's library set, but in no list of the inventory"⟩ :: vs
  return vs

end Audit

def main (args : List String) : IO UInt32 := do
  let cfg ← match Audit.Config.ofArgs args with
    | .ok c => pure c
    | .error e => IO.eprintln s!"audit: {e}"; return 2
  let roots := cfg.roots
  initSearchPath (← findSysroot)
  -- E4.3b: the default run loads the inventory's main environment as well, so R9 sees every
  -- module of the build targets, not only those the roots import (REPORT-E4).
  let mods := (roots ++ cfg.profileRoots ++
    (if cfg.loadInventory then Audit.Inventory.mainEnvironment else [])).eraseDups
  -- The generators' records (`generatedExt`, `generatedProofExt`) are environment extensions
  -- registered by `initialize` in `Cleap.Meta.Ext`, which this executable imports, so their
  -- imported entries are loaded with `loadExts`.
  let env ← importModules (mods.map ({ module := · })).toArray {} (loadExts := true)
  -- Step I15 (N5): the walks below read bodies, and a body that isn't loaded would look like an axiom.
  -- `importModules` at its default level loads every body, as an import by a legacy file does.
  if let .error e := Cleap.Meta.requireBodies env then
    IO.eprintln s!"audit: {e}"
    return 1
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default, maxHeartbeats := 0 }
  -- R9: check 3 over the profile modules, against the exception list.
  let scope := Audit.r9Scope cfg env
  let (needs, memo) := (Audit.classicalNeeds env scope).run {}
  match cfg.mode with
  | .emitExceptions =>
    -- Deliberate uses are not debt: they are never emitted into the exception list.
    let isDeliberate (nd : Audit.Need) := Audit.deliberate.any (·.decls.contains nd.decl)
    IO.print (Audit.emitExceptions (needs.filter (!isDeliberate ·)) Audit.exceptions)
    return 0
  | .report =>
    let recorded := Cleap.Meta.generatedExt.getState env ++ Cleap.Meta.generatedProofExt.getState env
    IO.println s!"R9 scope: {scope.size} declarations ({recorded.size} recorded), \
      {needs.size} need Classical.choice"
    for (r, es, ds) in Audit.groupByRoot needs do
      IO.println s!"{r} (via {es.toList}): {ds.size}"
    return 0
  | .audit => pure ()
  let list := if cfg.selfTestList then Audit.selfTestExceptions else Audit.exceptions
  let ((r9, warns), memo) := (Audit.checkExceptions env needs list
    (cfg.selfTestList || cfg.profileRoots == Audit.defaultProfileRoots)
    (if cfg.selfTestList then [] else Audit.deliberate)
    (scope.foldl (·.insert ·) {}) (!cfg.selfTestList && cfg.loadInventory)).run memo
  let ((count, vs0), _) ← (Audit.auditEnv cfg env memo).toIO ctx { env }
  let (vs, waived) := Audit.applyWaiver env vs0 cfg.loadInventory
  let fx := if cfg.loadInventory then Audit.checkFixtureAxioms env Audit.fixtureAxioms else []
  let facts ← if cfg.loadInventory then Audit.checkFacts env else pure []
  let sorted := (vs ++ r9 ++ fx ++ facts).toArray.qsort (fun a b => a.render < b.render)
  if cfg.loadInventory then
    let r2 := (waived.filter (·.rule.startsWith "R2 ")).length
    IO.println s!"metaprograms: {Cleap.Meta.Inventory.metaprograms.length} modules, {waived.length} \
      findings waived ({r2} R2, {waived.length - r2} R6); fixture axioms: \
      {Audit.fixtureAxioms.length}, each declared in an example module"
  for w in warns do
    IO.println w
  let deliberateNote := if cfg.selfTestList then "" else
    s!"; deliberate uses, tests of a classical profile: {Audit.deliberate.length} roots"
  IO.println s!"R9: {scope.size} declarations checked, {needs.size} need Classical.choice, \
    all on the exception list ({list.length} roots){deliberateNote}" |> fun act =>
    if r9.isEmpty then act else pure ()
  for v in sorted do
    IO.eprintln v.render
  -- A vacuous pass would hide a misconfigured root list.
  if count == 0 then
    IO.eprintln s!"audit: no declarations found under {roots}"
    return 1
  if sorted.isEmpty then
    let lib := if cfg.exactRoots.isEmpty then "" else s!" and the {cfg.exactRoots.size} library modules of the inventory"
    IO.println s!"audit: {count} declarations under {roots}{lib}, no violations"
    return 0
  IO.eprintln s!"audit: {sorted.size} violation(s) in {count} declarations"
  return 1
