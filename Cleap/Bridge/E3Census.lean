import Cleap.Meta.PairGen

/-!
# Cleap.Bridge.E3Census: what a client's declarations are, as a record (step E3.4)

doc/TASK-E3.md C3, C4. A client's claims must not depend on what else happens to be imported: an
instance or a registration that an example brings into scope could otherwise be selected. The
census lists, for every declaration a module adds under a namespace (generated or by hand), a hash
of its type, the instances its type and value name, and the axioms it depends on.

* `#e3_record n for m in ns`: computes the census of the declarations module `m` adds under
  namespace `ns`, and adds `def n : String` holding it. Names under `ns` are written `Client.…`.
* `#e3_check n in ns`: computes the census of the current module's declarations under `ns` and
  fails unless it is `n`'s.

`Cleap.Bridge.E3Isolation` records the census of steps V5's and V7's clients, each elaborated in a
module that imports the library only (C3). `Cleap.Bridge.E3Company` elaborates the same sources
again, under other namespaces, in a module that also imports unrelated examples, and checks that
the census is the same (C4).
-/

namespace Cleap.Bridge.E3Census

open Lean Elab Command Meta

/-- A name with the client's namespace `ns` replaced by `Client`, so that the census of a copy of
a client under another namespace can be compared with the original's (generated skeletons live
under `LogicSkel ++ ns`). -/
def norm (ns n : Name) : Name :=
  if ns.isPrefixOf n then n.replacePrefix ns `Client
  else if (`LogicSkel ++ ns).isPrefixOf n then n.replacePrefix (`LogicSkel ++ ns) `LogicSkel.Client
  else n

/-- An expression with every constant named through `norm ns`. -/
def normExpr (ns : Name) (e : Expr) : Expr :=
  e.replace fun
    | .const c us => some (.const (norm ns c) us)
    | _ => none

/-- The census line of one declaration: its name, the hash of its type, the instances its type and
value name (sorted), and its axioms (sorted), every name through `norm ns`. -/
def line (env : Environment) (ns n : Name) (ci : ConstantInfo) : MetaM String := do
  let refs := ci.type.getUsedConstants ++ ((Cleap.Meta.valueOrProof? ci).map (·.getUsedConstants) |>.getD #[])
  let insts := (refs.filter (isInstanceCore env ·)).toList.eraseDups.map (norm ns)
    |>.mergeSort (·.toString < ·.toString)
  let axs := (← collectAxioms n).toList.mergeSort (·.toString < ·.toString)
  return s!"{norm ns n} : {hash (normExpr ns ci.type)}; instances {insts}; axioms {axs}"

/-- The census of the given declarations under namespace `ns` (or under `LogicSkel ++ ns`),
internal names left out, sorted by name. -/
def censusOf (ns : Name) (decls : List (Name × ConstantInfo)) : MetaM String := do
  let env ← getEnv
  let mine := decls.filter fun (n, _) =>
    !n.isInternal && (ns.isPrefixOf n || (`LogicSkel ++ ns).isPrefixOf n)
  let sorted := mine.mergeSort fun a b => (norm ns a.1).toString < (norm ns b.1).toString
  if sorted.isEmpty then throwError "E3 census: no declaration under {ns}"
  let lines ← sorted.mapM fun (n, ci) => line env ns n ci
  return "\n".intercalate lines

/-- The census of the declarations module `m` adds under `ns`. -/
def census (m ns : Name) : MetaM String := do
  let env ← getEnv
  let some idx := env.getModuleIdx? m | throwError "E3 census: the module {m} is not imported"
  censusOf ns (env.constants.map₁.toList.filter fun (n, _) => env.getModuleIdxFor? n == some idx)

/-- The census of the current module's declarations under `ns` (they are in `map₂`). -/
def censusHere (ns : Name) : MetaM String := do
  censusOf ns (← getEnv).constants.map₂.toList

/-- `#e3_record n for m in ns`: add `def n : String` holding the census of module `m` under `ns`. -/
elab "#e3_record " n:ident " for " m:ident " in " ns:ident : command => do
  let s ← liftTermElabM (census m.getId ns.getId)
  let lit := Syntax.mkStrLit s
  elabCommand (← `(command| def $n : String := $lit))
  logInfo m!"E3 census of {m.getId} under {ns.getId}: {(s.splitOn "\n").length} declarations"

/-- `#e3_check n in ns`: fail unless the census of this module's declarations under `ns` is `n`'s. -/
elab "#e3_check " n:ident " in " ns:ident : command => do
  let s ← liftTermElabM (censusHere ns.getId)
  let c ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo n)
  let some (.defnInfo d) := (← getEnv).find? c | throwError "E3 census: {c} is not a definition"
  let .lit (.strVal r) := d.value | throwError "E3 census: {c} is not a string literal"
  unless s == r do
    let rl := r.splitOn "\n"
    let sl := s.splitOn "\n"
    let diff := (sl.filter (!rl.contains ·)) ++ (rl.filter (!sl.contains ·)).map ("recorded: " ++ ·)
    throwError "E3 census under {ns.getId} differs from {c}:\n{"\n".intercalate diff}"
  logInfo m!"E3 census under {ns.getId}: {(s.splitOn "\n").length} declarations, as recorded in {c}"

end Cleap.Bridge.E3Census
