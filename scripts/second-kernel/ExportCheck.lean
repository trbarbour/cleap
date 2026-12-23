import Cleap.Meta.Body
import LeanExport.Parse

/-!
# Is the export what was compiled? (step I21.4, doc/TASK-I21.md R5 and T3; doc/CHECKS.md SK1)

    lake exe export-check FILE.ndjson COVERAGE.tsv ROOTS.txt DECLINED.txt LEFTOUT.txt MODULE...

A checker of export files accepts an empty one, one without the theorem in question, and one that states something else
under the theorem's name. So before its verdict counts, this program reads the export back, with the reader that comes
with Lean, and compares it with the compiled modules `MODULE...` and all they import, constant by constant: kind,
universe parameters, type and body or proof, and for a type its constructors, for a recursor its rules. It fails for

* a safe constant of the modules with a name of its own that the export lacks, and one of the export that the modules lack;
* a constant that differs;
* a constant named in `ROOTS.txt`, one on a line, that isn't there, or that is an axiom: these roots are written by
  hand, so that a wrong list of modules can't pass, and an empty list fails;
* an axiom other than Lean's three (`standardAxioms`) that `DECLINED.txt` doesn't list;
* an entry of `DECLINED.txt` that isn't of that kind in the export, and a root that depends on one;
* an export of another version of Lean than this program's.

`DECLINED.txt` lists the inductive types and axioms that `con-ron` isn't asked to judge, as `type NAME` or `axiom NAME`. `LEFTOUT.txt` gets the exported constants that
depend on one of them, the type itself included, so that the rest can be given to it. That list needn't be trusted: with
a name too few the checker meets a constant that isn't there, and refuses.

`COVERAGE.tsv` says for each module of this repository how many constants the export has, and names those it hasn't.
`leanexport` leaves out the unsafe ones, which nothing in the logic can use, and Lean's own auxiliaries (`Name.isInternal`)
that no exported constant uses. If one that is used were left out, the checkers would refuse the export.

Three things that mean nothing to a kernel are ignored, since `leanexport` drops them or writes equal terms once:
annotations (`mdata`), whether a `let` was written as `have`, and the names and brackets of bound variables.
-/

open Lean

namespace ExportCheck

/-- What has been compared already in one constant, so that a shared part is compared once. -/
abbrev Seen := Std.HashSet (Expr × Expr)

/-- Whether the compiled `a` is the exported `b`, but for annotations, `have`, and the names and brackets of binders. -/
partial def same (a b : Expr) : StateM Seen Bool := do
  match a, b with
  | .mdata _ a, b => same a b
  | a, .mdata _ b => same a b
  | .bvar i, .bvar j => return i == j
  | .sort u, .sort v => return u == v
  | .const c us, .const d vs => return c == d && us == vs
  | .lit x, .lit y => return x == y
  | a, b =>
    if (← get).contains (a, b) then return true
    let ok ← match a, b with
      | .app f x, .app g y => same f g <&&> same x y
      | .lam _ t e _, .lam _ s d _ | .forallE _ t e _, .forallE _ s d _ => same t s <&&> same e d
      | .letE _ t v e _, .letE _ s w d _ => same t s <&&> same v w <&&> same e d
      | .proj S i e, .proj T j d => if S == T && i == j then same e d else return false
      | _, _ => return false
    if ok then modify (·.insert (a, b))
    return ok

def sameExpr (a b : Expr) : Bool := (same a b).run' {}

/-- What differs between the compiled constant `a` and the exported `b`; `none` if nothing does. -/
def difference (a b : ConstantInfo) : Option String :=
  let first (cs : List (Bool × String)) : Option String := (cs.find? (!·.1)).map (·.2)
  let common := first [(a.name == b.name, "name"), (a.levelParams == b.levelParams, "universe parameters"),
    (sameExpr a.type b.type, "type")]
  common <|> match a, b with
  | .axiomInfo _, .axiomInfo _ => none
  | .defnInfo a, .defnInfo b => first [(sameExpr a.value b.value, "body"), (a.safety == b.safety, "safety")]
  | .thmInfo a, .thmInfo b => first [(sameExpr a.value b.value, "proof")]
  | .opaqueInfo a, .opaqueInfo b => first [(sameExpr a.value b.value, "body")]
  | .quotInfo a, .quotInfo b => first [(a.kind == b.kind, "kind of quotient constant")]
  | .inductInfo a, .inductInfo b => first [(a.numParams == b.numParams, "number of parameters"),
      (a.numIndices == b.numIndices, "number of indices"), (a.all == b.all, "group"), (a.ctors == b.ctors, "constructors")]
  | .ctorInfo a, .ctorInfo b => first [(a.induct == b.induct, "type constructed"), (a.cidx == b.cidx, "position"),
      (a.numParams == b.numParams, "number of parameters"), (a.numFields == b.numFields, "number of fields")]
  | .recInfo a, .recInfo b => first [(a.all == b.all, "group"), (a.numParams == b.numParams, "number of parameters"),
      (a.numIndices == b.numIndices, "number of indices"), (a.numMotives == b.numMotives, "number of motives"),
      (a.numMinors == b.numMinors, "number of cases"), (a.k == b.k, "rule K"),
      (a.rules.length == b.rules.length && (a.rules.zip b.rules).all fun (r, s) =>
        r.ctor == s.ctor && r.nfields == s.nfields && sameExpr r.rhs s.rhs, "rules")]
  | _, _ => some "kind"

/-- An entry of `DECLINED.txt`. -/
inductive Declined where
  | type (n : Name)
  | axiom_ (n : Name)

def Declined.name : Declined → Name
  | .type n | .axiom_ n => n

/-- Whether the entry says what the export has. -/
def Declined.fits (found : Std.HashMap Name ConstantInfo) : Declined → Bool
  | .type n => (found[n]? matches some (.inductInfo _))
  | .axiom_ n => (found[n]? matches some (.axiomInfo _))

def standardAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- The constants that `a` stands on: those of its type and body, and for a type, a constructor and a recursor those that
are declared together with it. -/
def standsOn (a : ConstantInfo) : Array Name :=
  a.type.getUsedConstants ++ match a with
    | .defnInfo d => d.value.getUsedConstants
    | .thmInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants
    | .inductInfo d => (d.all ++ d.ctors).toArray
    | .ctorInfo d => #[d.induct]
    | .recInfo d => d.all.toArray ++ d.rules.toArray.flatMap (·.rhs.getUsedConstants)
    | .axiomInfo _ | .quotInfo _ => #[]

/-- The exported constants that depend on one of `declined`, and those themselves. -/
def dependents (found : Std.HashMap Name ConstantInfo) (declined : Array Name) : NameSet := Id.run do
  if declined.isEmpty then return {}
  let mut users : Std.HashMap Name (Array Name) := {}
  for (n, a) in found.toList do
    for d in standsOn a do users := users.alter d fun old => some ((old.getD #[]).push n)
  let mut out : NameSet := {}
  let mut todo := declined
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if out.contains n then continue
    out := out.insert n
    todo := todo ++ users.getD n #[]
  return out

/-- Everything wrong with the exported constants `found`, as a statement about the environment `env`. -/
def faults (env : Environment) (found : Std.HashMap Name ConstantInfo) (roots : Array Name)
    (declined : Array Declined) (left : NameSet) : Array String := Id.run do
  let mut out := #[]
  if roots.isEmpty then out := out.push "no root is required, so nothing would be missed"
  for r in roots do
    match found[r]? with
    | none => out := out.push s!"the required root `{r}` isn't in the export"
    | some (.axiomInfo _) => out := out.push s!"the required root `{r}` is an axiom in the export"
    | some _ => if left.contains r then out := out.push s!"the required root `{r}` depends on what is declined"
  for d in declined do
    unless d.fits found do
      let kind := if d matches .type _ then "an inductive type" else "an axiom"
      out := out.push s!"`{d.name}` is listed as declined, and isn't {kind} of the export"
  let axioms := declined.filterMap fun d => if let .axiom_ n := d then some n else none
  for (n, a) in found.toList do
    if a matches .axiomInfo _ then
      unless standardAxioms.contains n || axioms.contains n do
        out := out.push s!"`{n}` is an axiom that isn't listed"
  for (n, a) in env.constants.map₁.toList do
    match found[n]? with
    | none => unless a.isUnsafe || n.isInternal do out := out.push s!"`{n}` is compiled, and isn't in the export"
    | some b => if let some what := difference a b then out := out.push s!"`{n}` differs from what was compiled: {what}"
  for (n, _) in found.toList do
    unless env.contains n do out := out.push s!"`{n}` is in the export, and isn't compiled"
  return out

/-- One line for each module of this repository: its constants, those in the export, how many of these are in `left`, how
many of the others are unsafe, and the names of the rest. -/
def coverage (env : Environment) (found : Std.HashMap Name ConstantInfo) (left : NameSet) : Array String := Id.run do
  let own (m : Name) := [`KicsLean, `Cleap, `CleapTests, `CleapCompat, `Experiments, `Audit].contains m.getRoot
  let mut out := #["module\tconstants\tin the export\tof these not for con-ron\tunsafe\tauxiliaries that nothing exported uses"]
  let mut all := 0
  let mut inside := 0
  let mut declined := 0
  let mut unsafes := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if own m then
      let missing := d.constNames.filter (!found.contains ·)
      let (bad, rest) := missing.partition fun n => (env.find? n).any (·.isUnsafe)
      let here := d.constNames.size - missing.size
      all := all + d.constNames.size
      inside := inside + here
      let kept := (d.constNames.filter left.contains).size
      declined := declined + kept
      unsafes := unsafes + bad.size
      out := out.push s!"{m}\t{d.constNames.size}\t{here}\t{kept}\t{bad.size}\t{", ".intercalate (rest.toList.map toString)}"
  return out.push s!"these modules together\t{all}\t{inside}\t{declined}\t{unsafes}\t{all - inside - unsafes}"

/-- The lines of a list; `#` begins a comment. -/
def readLines (file : System.FilePath) : IO (Array String) := do
  let lines := (← IO.FS.lines file).map (·.trimAscii.toString) |>.filter fun l => !l.isEmpty && !l.startsWith "#"
  return lines

def readRoots (file : System.FilePath) : IO (Array Name) := return (← readLines file).map (·.toName)

def readDeclined (file : System.FilePath) : IO (Array Declined) := do
  (← readLines file).mapM fun line => match line.splitOn " " with
    | ["type", n] => return .type n.toName
    | ["axiom", n] => return .axiom_ n.toName
    | _ => throw <| .userError s!"{file}: neither `type NAME` nor `axiom NAME`: {line}"

end ExportCheck

open ExportCheck in
def main (args : List String) : IO UInt32 := do
  let file :: table :: rootsFile :: declinedFile :: leftFile :: mods := args
    | IO.eprintln "usage: export-check FILE.ndjson COVERAGE.tsv ROOTS.txt DECLINED.txt LEFTOUT.txt MODULE..."; return 2
  if mods.isEmpty then IO.eprintln "export-check: no module named"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map ({ module := ·.toName })) {}
  if let .error why := Cleap.Meta.requireBodies env then IO.eprintln s!"export-check: {why}"; return 1
  let h ← IO.FS.Handle.mk file .read
  let head ← h.getLine
  unless (head.splitOn s!"\"githash\":\"{Lean.githash}\"").length == 2 do
    IO.eprintln s!"export-check: not an export by Lean {Lean.versionString}: {head.trimAscii}"; return 1
  let read ← LeanExport.parseStream (.ofHandle (← IO.FS.Handle.mk file .read))
  let declined ← readDeclined declinedFile
  let left := dependents read.constMap (declined.map (·.name))
  let wrong := faults env read.constMap (← readRoots rootsFile) declined left
  IO.FS.writeFile leftFile (String.join (left.toList.map fun n => n.toString (escape := false) ++ "\n"))
  IO.FS.writeFile table ("\n".intercalate (coverage env read.constMap left).toList ++ "\n")
  for w in wrong.extract 0 20 do IO.eprintln s!"export-check: {w}"
  if wrong.size > 20 then IO.eprintln s!"export-check: and {wrong.size - 20} more"
  unless wrong.isEmpty do return 1
  IO.println s!"export-check: {read.constMap.size} constants, each as it was compiled"
  return 0
