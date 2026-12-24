import NatRecursion.Inventory

/-!
# Declarations as they are, carried from one version to another

A fingerprint finds a difference cheaply. That two declarations of two versions are the same is decided here on the
declarations themselves (doc/TASK-I17E.md J6): the baseline writes them to a file, each distinct term once, and the
candidate reads them back and compares.

A record has what a statement can depend on. For a definition these are type and body, for a theorem its statement.
A type is recorded as a unit with its constructors in order, their number of fields, and its recursor with its rules
(J3). Binder names and metadata are left out, and universe parameters are numbered.
-/

open Lean

namespace NatRecursion

/-- Whatever a statement can see of a constant. -/
structure Record where
  kind : String
  levels : Nat
  numbers : List Nat := []
  names : List Name := []
  /-- The type first. -/
  terms : List Expr
  deriving Inhabited

/-- Exactly, up to the names of binders, which `Expr` leaves out of its comparison. -/
def Record.same (a b : Record) : Bool :=
  a.kind == b.kind && a.levels == b.levels && a.numbers == b.numbers && a.names == b.names && a.terms == b.terms

partial def strip (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  if let some r := (← get)[e]? then return r
  let r ← match e with
    | .mdata _ b => strip b
    | .app f a => pure (.app (← strip f) (← strip a))
    | .lam n t b i => pure (.lam n (← strip t) (← strip b) i)
    | .forallE n t b i => pure (.forallE n (← strip t) (← strip b) i)
    | .letE n t v b _ => pure (.letE n (← strip t) (← strip v) (← strip b) false)
    | .proj n i b => pure (.proj n i (← strip b))
    | e => pure e
  modify (·.insert e r)
  return r

/-- A term without metadata, its universe parameters numbered. `have` is written as `let`, whose mark for the
elaborator the kernel doesn't read. -/
def normal (ps : List Name) (e : Expr) : Expr :=
  let e := e.instantiateLevelParams ps ((List.range ps.length).map fun i => .param (.num `u i))
  if (e.find? (· matches .mdata .. | .letE (nondep := true) ..)).isSome then ((strip e).run {}).1 else e

def recordOf (c : ConstantInfo) : Record :=
  let term := normal c.levelParams
  let base : Record := { kind := kindOf c, levels := c.levelParams.length, terms := [term c.type] }
  match c with
  | .defnInfo d => { base with terms := base.terms ++ [term d.value] }
  | .opaqueInfo o => { base with terms := base.terms ++ [term o.value] }
  | .inductInfo i => { base with numbers := [i.numParams, i.numIndices, i.all.length], names := i.all ++ i.ctors }
  | .ctorInfo k => { base with numbers := [k.cidx, k.numParams, k.numFields], names := [k.induct] }
  | .recInfo r => { base with
      numbers := [r.numParams, r.numIndices, r.numMotives, r.numMinors, if r.k then 1 else 0] ++ r.rules.map (·.nfields)
      names := r.all ++ r.rules.map (·.ctor), terms := base.terms ++ r.rules.map fun u => term u.rhs }
  | _ => base

/-- The types that are defined together with `n`, a type or one of its constructors or recursors, and all their
constructors. -/
def groupOf (records : Name → Option Record) (n : Name) : List Name :=
  let first := match records n with
    | some r => if r.kind == "constructor" || r.kind == "recursor" then r.names.head? else some n
    | none => none
  match first.bind records with
  | some r => if r.kind != "type" then [] else
    let types := r.names.take (r.numbers.getD 2 1)
    types ++ types.flatMap fun t => ((records t).map (·.names.drop types.length)).getD []
  | none => []

/-- One number for a record. The statement has one of its own in a `Row`, so this is about the rest. -/
def Record.hash (r : Record) : UInt64 :=
  if r.terms.length ≤ 1 && r.names.isEmpty && r.numbers.isEmpty then 0 else
  let h := r.terms.tail.foldl (fun h e => mix h (hashOf ((List.range r.levels).map fun i => .num `u i) e)) 41
  r.names.foldl (fun h n => mix h (hashText (encode n))) (r.numbers.foldl (fun h n => mix h n.toUInt64) h)

/-! ## Writing. Every line defines one thing, numbered from 0 within its kind. -/

structure Writer where
  out : IO.FS.Handle
  names : Std.HashMap Name Nat := {}
  levels : Std.HashMap Level Nat := {}
  exprs : Std.HashMap Expr Nat := {}

abbrev WriterM := StateT Writer IO

def line (parts : List String) : WriterM Unit := do (← get).out.putStrLn (" ".intercalate parts)

/-- Text as code points, so that no character needs an escape. -/
def points (s : String) : String := ".".intercalate (s.toList.map fun c => toString c.toNat)

partial def writeName (n : Name) : WriterM Nat := do
  if let some i := (← get).names[n]? then return i
  match n with
  | .anonymous => line ["N"]
  | .str p s => let p ← writeName p; line ["N", toString p, "s", points s]
  | .num p k => let p ← writeName p; line ["N", toString p, "n", toString k]
  modifyGet fun s => (s.names.size, { s with names := s.names.insert n s.names.size })

partial def writeLevel (l : Level) : WriterM Nat := do
  if let some i := (← get).levels[l]? then return i
  match l with
  | .zero => line ["L", "z"]
  | .succ a => let a ← writeLevel a; line ["L", "s", toString a]
  | .max a b => let a ← writeLevel a; let b ← writeLevel b; line ["L", "m", toString a, toString b]
  | .imax a b => let a ← writeLevel a; let b ← writeLevel b; line ["L", "i", toString a, toString b]
  | .param (.num _ i) => line ["L", "p", toString i]
  | l => throw <| IO.userError s!"records: the level {l} is open"
  modifyGet fun s => (s.levels.size, { s with levels := s.levels.insert l s.levels.size })

partial def writeExpr (e : Expr) : WriterM Nat := do
  if let some i := (← get).exprs[e]? then return i
  let go (e : Expr) := do return toString (← writeExpr e)
  match e with
  | .bvar i => line ["E", "v", toString i]
  | .sort l => let l ← writeLevel l; line ["E", "s", toString l]
  | .const n us =>
    let n ← writeName n
    let us ← us.mapM writeLevel
    line (["E", "c", toString n] ++ us.map toString)
  | .app f a => let f ← go f; let a ← go a; line ["E", "a", f, a]
  | .lam _ t b _ => let t ← go t; let b ← go b; line ["E", "l", t, b]
  | .forallE _ t b _ => let t ← go t; let b ← go b; line ["E", "f", t, b]
  | .letE _ t v b _ => let t ← go t; let v ← go v; let b ← go b; line ["E", "e", t, v, b]
  | .lit (.natVal n) => line ["E", "n", toString n]
  | .lit (.strVal s) => line ["E", "t", points s]
  | .proj n i b => let n ← writeName n; let b ← go b; line ["E", "p", toString n, toString i, b]
  | _ => throw <| IO.userError s!"records: an open term or metadata: {e}"
  modifyGet fun s => (s.exprs.size, { s with exprs := s.exprs.insert e s.exprs.size })

/-- `D name kind levels # numbers # names # terms`. -/
def writeRecord (n : Name) (r : Record) : WriterM Unit := do
  let id ← writeName n
  let names ← r.names.mapM writeName
  let terms ← r.terms.mapM writeExpr
  line <| ["D", toString id, r.kind, toString r.levels, "#"] ++ r.numbers.map toString ++ ["#"] ++ names.map toString
    ++ ["#"] ++ terms.map toString

/-! ## Reading -/

structure Reader where
  names : Array Name := #[]
  levels : Array Level := #[]
  exprs : Array Expr := #[]
  records : Std.HashMap Name Record := {}

def text? (s : String) : Option String :=
  if s.isEmpty then some "" else (s.splitOn ".").mapM (fun (p : String) => p.toNat?.map Char.ofNat) |>.map String.ofList

def Reader.line (r : Reader) (l : String) : Option Reader := do
  let name (s : String) : Option Name := do r.names[← s.toNat?]?
  let level (s : String) : Option Level := do r.levels[← s.toNat?]?
  let expr (s : String) : Option Expr := do r.exprs[← s.toNat?]?
  let withName (n : Name) : Option Reader := some { r with names := r.names.push n }
  let withLevel (l : Level) : Option Reader := some { r with levels := r.levels.push l }
  let withExpr (e : Expr) : Option Reader := some { r with exprs := r.exprs.push e }
  match l.splitOn " " with
  | ["N"] => withName .anonymous
  | ["N", p, "s", s] => withName (.str (← name p) (← text? s))
  | ["N", p, "n", k] => withName (.num (← name p) (← k.toNat?))
  | ["L", "z"] => withLevel .zero
  | ["L", "s", a] => withLevel (.succ (← level a))
  | ["L", "m", a, b] => withLevel (.max (← level a) (← level b))
  | ["L", "i", a, b] => withLevel (.imax (← level a) (← level b))
  | ["L", "p", i] => withLevel (.param (.num `u (← i.toNat?)))
  | ["E", "v", i] => withExpr (.bvar (← i.toNat?))
  | ["E", "s", l] => withExpr (.sort (← level l))
  | "E" :: "c" :: n :: us => withExpr (.const (← name n) (← us.mapM level))
  | ["E", "a", f, a] => withExpr (.app (← expr f) (← expr a))
  | ["E", "l", t, b] => withExpr (.lam `x (← expr t) (← expr b) .default)
  | ["E", "f", t, b] => withExpr (.forallE `x (← expr t) (← expr b) .default)
  | ["E", "e", t, v, b] => withExpr (.letE `x (← expr t) (← expr v) (← expr b) false)
  | ["E", "n", n] => withExpr (.lit (.natVal (← n.toNat?)))
  | ["E", "t", s] => withExpr (.lit (.strVal (← text? s)))
  | ["E", "p", n, i, b] => withExpr (.proj (← name n) (← i.toNat?) (← expr b))
  | "D" :: n :: kind :: levels :: "#" :: rest =>
    let [numbers, names, terms] := rest.splitOn "#" | none
    let record : Record := { kind, levels := ← levels.toNat?, numbers := ← numbers.mapM String.toNat?
                             names := ← names.mapM name, terms := ← terms.mapM expr }
    let n ← name n
    guard (!record.terms.isEmpty && !r.records.contains n)
    return { r with records := r.records.insert n record }
  | _ => none

/-- The records in a file. A line that can't be read, or a name that is there twice, is an error. -/
def readRecords (file : System.FilePath) : IO (Std.HashMap Name Record) := do
  let h ← IO.FS.Handle.mk file .read
  let mut r : Reader := {}
  let mut k := 0
  repeat
    let l ← h.getLine
    if l.isEmpty then break
    k := k + 1
    let some r' := r.line (l.dropEndWhile (· == '\n')).toString
      | throw <| IO.userError s!"{file}: line {k} isn't one of a record: {l}"
    r := r'
  return r.records

end NatRecursion
