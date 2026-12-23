import Lean
import LeanExport.Basic
import LeanExport.Parse

/-!
# The replay

    lean --run Translate.lean ROOT STOCK.ndjson REALISATION.ndjson REPORT.tsv > TARGET.ndjson

Run by the *target* version. `STOCK` holds a theorem of the source version with everything it depends on,
as `leanexport` wrote it. Every declaration is interpreted and sent to the kernel of the target version, in
an environment that starts empty. Then the theorem is written, with what it now depends on, in the same
format.

The interpretation (the last three points answer differences between the two kernels, not between the
libraries):

1. the bodies of the three declarations in `swaps` are those of `Realisation.lean`;
2. a recursor that the target makes with one *more* universe parameter (the universe of its motive, where the
   source allows only `Prop`: recursive propositions such as `Acc`) is used at universe 0;
3. a recursor that the target makes with one *fewer* (a structure in `Sort (max u v)`, such as `PSigma`, which
   the source lets eliminate into every universe and the target only into `Prop`) becomes a definition of the
   source's type, by the projections;
4. the quotient, which the source puts in `Sort (max 1 u)` and the target in `Sort u`, becomes the one that
   `Realisation.lean` defines.

Points 2 and 3 are found by looking at the recursors that the target's kernel makes. Point 4 is skipped if
the source has the target's quotient.

Nothing is assumed: a declaration the kernel refuses is left out and reported, and so is all that needs it.
Nobody has to trust this program. `judge.py` compares its output with `STOCK`, and other checkers check it.
-/

open Lean

namespace Replay

def swaps : List (Name × Name) :=
  [(`WellFounded.fixF, `Realisation.fixF),
   (`WellFounded.fixGraph_fixF, `Realisation.fixGraph_fixF),
   (`WellFounded.fixF_eq, `Realisation.fixF_eq)]

/-- The constants of the newer quotient, which `Realisation.lean` defines. -/
def quotients : List Name := [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Quot.sound]

/-- Where the interpretation of a constant is, if not under its own name. -/
def moved (n : Name) : Name := `Realisation ++ n

/-- A type's record in format 3.2, as one of format 3.1. The flags are the kernel's to compute. -/
def oldRecord (t : Json) : Json :=
  match t with
  | .obj o =>
    let drop := ["isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim"]
    let kept := o.toList.filter fun (k, _) => !drop.contains k
    .mkObj (if (o.get? "isReflexive").isSome then kept else ("isReflexive", .bool false) :: kept)
  | j => j

/-- A line of an export, readable by the target's parser. -/
def oldLine (line : String) : Except String String := do
  unless line.startsWith "{\"inductive\"" do return line
  let j ← Json.parse line
  let g ← j.getObjVal? "inductive"
  let ts ← (← g.getObjVal? "types").getArr?
  return (Json.mkObj [("inductive", g.setObjVal! "types" (.arr (ts.map oldRecord)))]).compress

def readExport (file : System.FilePath) : IO LeanExport.ExportedEnv := do
  let lines ← (← IO.FS.lines file).mapM fun l => IO.ofExcept (oldLine l)
  let text := "\n".intercalate lines.toList ++ "\n"
  let ref ← IO.mkRef { data := text.toUTF8, pos := 0 : IO.FS.Stream.Buffer }
  LeanExport.parseStream (IO.FS.Stream.ofBuffer ref)

/-- What is sent to the kernel at once: a constant, a group of types (named by its first), the quotient. -/
def unitOf (find : Name → Option ConstantInfo) (n : Name) : Name :=
  match find n with
  | some (.inductInfo i) => i.all.headD n
  | some (.recInfo r) => r.all.headD n
  | some (.quotInfo _) => ``Quot
  | some (.ctorInfo c) => match find c.induct with
    | some (.inductInfo i) => i.all.headD c.induct
    | _ => c.induct
  | _ => n

/-- What the interpretation does with the constants that it changes. -/
structure Table where
  /-- Recursors that the target makes with one more universe parameter. -/
  widened : NameSet := {}
  /-- Constants read as a definition named `moved`. -/
  moved : NameSet := {}

structure State where
  kenv : Kernel.Environment
  table : Table := {}
  /-- Units left out, each with the reason. -/
  failed : NameMap String := {}
  report : Array String := #[]

/-- The interpretation of an expression of the source version. -/
def interpret (t : Table) (e : Expr) : Expr :=
  if t.widened.isEmpty && t.moved.isEmpty then e else e.replace fun
    | .const n us =>
      if t.widened.contains n then some (.const n (.zero :: us))
      else if t.moved.contains n then some (.const (moved n) us) else none
    | _ => none

/-- The realisation's body, read as one of the stock declaration. -/
def realBody (real : Name → Option ConstantInfo) (stock : ConstantInfo) (r : Name) : Except String Expr := do
  let some ci := real r | throw s!"{r} isn't declared"
  let some body := ci.value? (allowOpaque := true) | throw s!"{r} has no body"
  let read (e : Expr) : Expr :=
    (e.instantiateLevelParams ci.levelParams (stock.levelParams.map .param)).replace fun
      | .const n us => (swaps.find? (·.2 == n)).map fun (s, _) => .const s us
      | _ => none
  unless read ci.type == stock.type do throw s!"{r} has another type than {stock.name}"
  return read body

/-- The unit `u` of `find`, as a declaration of the target version, and the names it declares. -/
def declaration (find : Name → Option ConstantInfo) (int : Expr → Expr)
    (body : ConstantInfo → Expr → Except String Expr) (u : Name) : Except String (Declaration × List Name) := do
  let some ci := find u | throw "not declared"
  if ci.isUnsafe || ci.isPartial then throw "unsafe or partial"
  match ci with
  | .axiomInfo a => return (.axiomDecl { a with type := int a.type }, [u])
  | .defnInfo d => return (.defnDecl { d with type := int d.type, value := ← body ci d.value }, [u])
  | .thmInfo t => return (.thmDecl { t with type := int t.type, value := ← body ci t.value }, [u])
  | .opaqueInfo o => return (.opaqueDecl { o with type := int o.type, value := int o.value }, [u])
  | .quotInfo _ => return (.quotDecl, [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind])
  | .inductInfo i =>
    let types ← i.all.mapM fun t => do
      let some (.inductInfo t) := find t | throw s!"{t} is missing from its group"
      let ctors ← t.ctors.mapM fun c => do
        let some ci := find c | throw s!"constructor {c} is missing"
        return { name := c, type := int ci.type : Constructor }
      return { name := t.name, type := int t.type, ctors : InductiveType }
    return (.inductDecl i.levelParams i.numParams types false, i.all)
  | _ => throw "not a unit"

/-- The constants that a declaration mentions. -/
def uses (d : Declaration) : Array Name :=
  match d with
  | .axiomDecl a => a.type.getUsedConstants
  | .defnDecl d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .thmDecl t => t.type.getUsedConstants ++ t.value.getUsedConstants
  | .opaqueDecl o => o.type.getUsedConstants ++ o.value.getUsedConstants
  | .inductDecl _ _ ts _ => (ts.flatMap fun t => t.type.getUsedConstants.toList ++
      t.ctors.flatMap (·.type.getUsedConstants.toList)).toArray.filter fun n => !ts.any fun t =>
        t.name == n || t.ctors.any (·.name == n)
  | _ => #[``Eq]

def State.note (s : State) (kind : String) (n : Name) (why : String := "") : State :=
  { s with report := s.report.push s!"{kind}\t{n}\t{(why.replace "\n" " ").replace "\t" " "}" }

/-- Sends a declaration to the kernel. The first error says why it isn't there. -/
def State.add (s : State) (d : Declaration) : IO (Except String State) := do
  match s.kenv.addDeclCore 0 0 d (cancelTk? := none) with
  | .ok kenv => return .ok { s with kenv }
  | .error e => return .error (← (e.toMessageData {}).toString)

/-- Adds a declaration of `Realisation.lean`, after those of the same file that it needs. -/
partial def State.addReal (s : State) (real : Name → Option ConstantInfo) (n : Name) :
    IO (Except String State) := do
  let u := unitOf real n
  if (s.kenv.find? u).isSome then return .ok s
  match declaration real id (fun _ b => .ok b) u with
  | .error e => return .error s!"{u}: {e}"
  | .ok (d, _) =>
    let mut s := s
    for m in uses d do
      if m.getRoot == `Realisation then
        match ← s.addReal real m with
        | .error e => return .error e
        | .ok s' => s := s'
    return (← s.add d).mapError (s!"{u}: {·}")

/-- The source's recursor of a structure, by the projections. -/
def byProjections (rec : RecursorVal) (type : Expr) : Except String Declaration := do
  let (1, 0, 1, [rule]) := (rec.numMotives, rec.numIndices, rec.numMinors, rec.rules)
    | throw "the target gives this recursor to propositions only, and it isn't a structure's"
  let rec go : Expr → Expr
    | .forallE n d b bi => .lam n d (go b) bi
    | _ => mkAppN (.bvar 1) ((Array.range rule.nfields).map fun i => .proj rec.getMajorInduct i (.bvar 0))
  return .defnDecl { name := moved rec.name, levelParams := rec.levelParams, type, value := go type
                     hints := .abbrev, safety := .safe }

def step (stock real : Name → Option ConstantInfo) (newQuot : Bool) (s : State) (u : Name) : IO State := do
  let fail (kind why : String) : State := { s.note kind u why with failed := s.failed.insert u why }
  let isQuot := newQuot && quotients.contains u
  -- The newer quotient: the target's own, then the definitions over it.
  if isQuot then
    let units := if u == ``Quot then quotients.dropLast.map moved else [moved u]
    let mut t := s
    for n in u :: units do
      match ← t.addReal real n with
      | .error e => return fail "refused" e
      | .ok t' => t := t'
    let names := if u == ``Quot then quotients.dropLast else [u]
    return { t.note "moved" u with table.moved := names.foldl (·.insert ·) t.table.moved }
  let body (ci : ConstantInfo) (b : Expr) : Except String Expr := match swaps.find? (·.1 == u) with
    | some (_, r) => realBody real ci r
    | none => .ok (interpret s.table b)
  match declaration stock (interpret s.table) body u with
  | .error e => return fail "refused" e
  | .ok (decl, names) =>
    for n in uses decl do
      if s.failed.contains (unitOf stock n) then return fail "blocked" s!"needs {unitOf stock n}"
    match ← s.add decl with
    | .error e => return fail "refused" e
    | .ok s' =>
      let mut s := s'
      if let .inductDecl .. := decl then
        for t in names do
          let r := mkRecName t
          let (some (.recInfo new), some (.recInfo old)) := (s.kenv.find? r, stock r) | continue
          if new.levelParams.length == old.levelParams.length + 1 then
            s := { s.note "widened" r with table.widened := s.table.widened.insert r }
          else if new.levelParams.length + 1 == old.levelParams.length then
            match byProjections old (interpret s.table old.type) with
            | .error e => return fail "refused" s!"{r}: {e}"
            | .ok d => match ← s.add d with
              | .error e => return fail "refused" s!"{r}: {e}"
              | .ok s' => s := { s'.note "projected" r with table.moved := s'.table.moved.insert r }
      if swaps.any (·.1 == u) then s := s.note "swapped" u
      return s

def run (rootName stockFile realFile reportFile : String) : IO UInt32 := do
  let stock ← readExport stockFile
  let real ← readExport realFile
  let find (n : Name) := stock.constMap[n]?
  let newQuot := match find ``Quot, real.constMap[``Quot]? with
    | some a, some b => a.type != b.type
    | _, _ => false
  let mut s : State := { kenv := (← mkEmptyEnvironment).toKernelEnv }
  let mut done : NameSet := {}
  for n in stock.constOrder do
    let u := unitOf find n
    if done.contains u then continue
    done := done.insert u
    s ← step find (real.constMap[·]?) newQuot s u
  IO.FS.writeFile reportFile ("\n".intercalate s.report.toList ++ "\n")
  let root := rootName.toName
  if (s.kenv.find? root).isNone then return 1
  LeanExport.dumpEnv (.ofKernelEnv s.kenv) (some [root]) []
  return 0

end Replay

def main : List String → IO UInt32
  | [root, stock, real, report] => Replay.run root stock real report
  | _ => do IO.eprintln "usage: Translate ROOT STOCK REALISATION REPORT > TARGET"; return 2
