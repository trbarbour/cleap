import Cleap.Bridge.V32Spine
import Lean.Environment

/-!
# Cleap.Bridge.V32Inspect: does a theorem name the unit that a client wrote down (steps V32.1 and V32.2)

doc/TASK-LEAN-PARALLEL-478.md, V32. A client's idea of a unit is a `Manifest`: ten names, each written out by hand.
None is computed from another, from the lifter's record or from the checker, so that a slip there shows. `inspect`
compares a theorem's type with the statement that these names make.

It is a function of an environment and nothing else. It elaborates nothing, so what a module has in scope can't
change its answer. It reads the kernel's own environment, where a theorem that the kernel rejected is an axiom.

**It is a reading of names, and decides nothing**: `named` doesn't lift refusal G3, and no check calls it. What it
leaves open is in doc/reports/REPORT-V32.md, section 5.
-/

namespace Cleap.Bridge.V32Inspect

open Lean (Name Environment)
open Cleap.Bridge.V32Spine

/-- **A unit of `List.filter`'s class, as a client knows it.** -/
structure Manifest where
  unit : Name
  /-- The fuel function. -/
  fuel : Name
  level : Name
  /-- The matcher's fuel function. -/
  matcher : Name
  table : Name
  term : Name
  thm : Name
  /-- The module that declares the unit's functions. `none` stands for the file at hand. -/
  home : Option Name
  /-- The module that declares the table, the term and the theorem. -/
  proofs : Option Name
  deriving Repr

/-- The class of element types, and the statement's own head. -/
def nonDet : Name := `KicsLean.NonDet
def obl : Name := `Cleap.Bridge.V23Rec.Obl

/-- **The expected statement**: `∀ {α : Type} [NonDet α], Obl L G M table term`, each function and the table at the
statement's own type and instance. -/
def Manifest.stmt (m : Manifest) : Stmt :=
  let (α, inst) := (Tm.var 1, Tm.var 0)
  let at_ (n : Name) : Tm := .app (.app (.const n) α) inst
  { binders := [.type, .app (.const nonDet) (.var 0)]
    body := [α, inst, at_ m.fuel, at_ m.level, at_ m.matcher, at_ m.table, .const m.term].foldl .app (.const obl) }

/-- What each place of the statement is, in the order of `Stmt.parts`. -/
def placeNames : List String := ["the variable for the type", "the variable for the instance", "the obligation",
  "type", "instance", "fuel function", "level", "matcher", "table", "term"]

theorem placeNames_length (m : Manifest) : m.stmt.parts.length = placeNames.length := rfl

/-- The expected statement is in the fragment, so `exact` can be had for every manifest. -/
theorem Manifest.clean (m : Manifest) : m.stmt.clean = true := rfl

/-- The names that a client's manifests tell apart. -/
def known (ms : List Manifest) (n : Name) : Bool :=
  n == nonDet || n == obl || ms.any fun m => [m.fuel, m.level, m.matcher, m.table, m.term].contains n

/-- What an inspection comes to. -/
inductive Report where
  /-- The statement is the expected one, and every name is of the expected module. -/
  | named
  /-- **Demonstrably another**: these parts have other known names. -/
  | different (places : List String)
  /-- The names are right, and this one is declared in another module than the client says. -/
  | elsewhere (n : Name) (home : Option Name)
  /-- These parts have a name that the client doesn't know, or are outside the fragment. -/
  | unknown (places : List String)
  /-- It isn't a theorem with a statement of this form. -/
  | malformed (why : String)
  deriving DecidableEq, Repr

/-- The module of a declaration; `none` for the file at hand. -/
def homeOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind (env.header.moduleNames[·]?)

/-- A statement against the client's manifest `m`, one of `ms`. -/
def compare (ms : List Manifest) (m : Manifest) (type : Lean.Expr) : Report :=
  let at_ (ps : List Nat) : List String := ps.filterMap (placeNames[·]?)
  match verdict (known ms) m.stmt (readStmt type) with
  | .exact => .named
  | .different ps => .different (at_ ps)
  | .unknown ps => .unknown (at_ ps)
  | .malformed => .malformed "the obligation is there with another number of parts"

/-- **What theorem `thm` names**, in the kernel's environment, against what the client expects. -/
def inspectAs (env : Environment) (ms : List Manifest) (m : Manifest) (thm : Name) : Report :=
  match env.toKernelEnv.find? thm with
  | none => .malformed "there is no such declaration"
  | some (.thmInfo v) =>
    if !v.levelParams.isEmpty then .malformed "it is a family over universe levels"
    else match compare ms m v.type with
      | .named =>
        let homes := [m.fuel, m.level, m.matcher].map (·, m.home) ++ [m.table, m.term].map (·, m.proofs)
        match homes.find? fun (n, home) => homeOf env n != home with
        | none => .named
        | some (n, _) => .elsewhere n (homeOf env n)
      | r => r
  | some _ => .malformed "it is not a theorem that the kernel has taken"

/-- The theorem that the client's manifest gives. -/
def inspect (env : Environment) (ms : List Manifest) (m : Manifest) : Report :=
  if homeOf env m.thm == m.proofs || (env.toKernelEnv.find? m.thm).isNone then inspectAs env ms m m.thm
  else .elsewhere m.thm (homeOf env m.thm)

/-- **What `named` establishes of a statement**: it is the manifest's, up to the names of its variables and which of
them are implicit. -/
theorem compare_named {ms : List Manifest} {m : Manifest} {type : Lean.Expr} (h : compare ms m type = .named) :
    plain type = writeStmt m.stmt := by
  unfold compare at h
  split at h
  · exact exact_statement ‹_›
  all_goals cases h

/-- The other way round: the manifest's statement is named, with any names for its variables. -/
theorem named_of_plain {ms : List Manifest} {m : Manifest} {type : Lean.Expr} (h : readStmt type = m.stmt) :
    compare ms m type = .named := by
  unfold compare
  rw [h, verdict_self m.clean]

/-- **Different names make different statements**: one statement is named for two manifests only if they agree on the
five names in it. -/
theorem names_of_stmt {m m' : Manifest} (h : m.stmt = m'.stmt) :
    m.fuel = m'.fuel ∧ m.level = m'.level ∧ m.matcher = m'.matcher ∧ m.table = m'.table ∧ m.term = m'.term := by
  simp only [Manifest.stmt, List.foldl, Stmt.mk.injEq, Tm.app.injEq, Tm.const.injEq, and_true, true_and] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

def Report.text : Report → String
  | .named => "named"
  | .different ps => s!"different: {", ".intercalate ps}"
  | .elsewhere n home => s!"different: `{n}` is declared in {(home.map toString).getD "the file at hand"}"
  | .unknown ps => s!"unknown: {", ".intercalate ps}"
  | .malformed why => s!"malformed: {why}"

/-! ## The four admitted units, written out -/

def filter : Manifest where
  unit := `List.filter
  fuel := `List.filter.L
  level := `List.filter.G
  matcher := `List.filter.M1.L
  table := `List.filter.occOps
  term := `List.filter.occTerm
  thm := `List.filter.occObl
  home := `Cleap.Tests.RegressCore
  proofs := `Cleap.Bridge.V23Fixtures

def reject : Manifest where
  unit := `Cleap.Bridge.V23Lams.reject
  fuel := `Cleap.Bridge.V23Lams.reject.L
  level := `Cleap.Bridge.V23Lams.reject.G
  matcher := `Cleap.Bridge.V23Lams.reject.M1.L
  table := `Cleap.Bridge.V23Lams.reject.occOps
  term := `Cleap.Bridge.V23Lams.reject.occTerm
  thm := `Cleap.Bridge.V23Lams.reject.occObl
  home := `Cleap.Bridge.V23Lams
  proofs := `Cleap.Bridge.V23Fixtures

def inside : Manifest where
  unit := `Cleap.Bridge.V23Lams.inside
  fuel := `Cleap.Bridge.V23Lams.inside.L
  level := `Cleap.Bridge.V23Lams.inside.G
  matcher := `Cleap.Bridge.V23Lams.inside.M1.L
  table := `Cleap.Bridge.V23Lams.inside.occOps
  term := `Cleap.Bridge.V23Lams.inside.occTerm
  thm := `Cleap.Bridge.V23Lams.inside.occObl
  home := `Cleap.Bridge.V23Lams
  proofs := `Cleap.Bridge.V23Fixtures

def redex : Manifest where
  unit := `Cleap.Bridge.V23Lams.redex
  fuel := `Cleap.Bridge.V23Lams.redex.L
  level := `Cleap.Bridge.V23Lams.redex.G
  matcher := `Cleap.Bridge.V23Lams.redex.M1.L
  table := `Cleap.Bridge.V23Lams.redex.occOps
  term := `Cleap.Bridge.V23Lams.redex.occTerm
  thm := `Cleap.Bridge.V23Lams.redex.occObl
  home := `Cleap.Bridge.V23Lams
  proofs := `Cleap.Bridge.V23Fixtures

/-- The admitted units of the tree at b3d20536. `scripts/v32/units.lean` compares them with what is there. -/
def units : List Manifest := [filter, reject, inside, redex]

/-- A client's manifests tell the units apart: no name in two of them. -/
theorem units_apart : (units.flatMap fun m => [m.unit, m.fuel, m.level, m.matcher, m.table, m.term, m.thm]).Nodup := by
  decide

end Cleap.Bridge.V32Inspect
