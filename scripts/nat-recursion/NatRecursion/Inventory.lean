import Lean

/-!
# What a built tree declares

Reads the compiled files of a tree. The modules are found on disk, and those left out must be named with a reason, so
a module can't be missed by not being asked for. The constants come from the modules' own data. Two modules may each
hold a lemma of the same name with another proof; an environment shows the first, and `copies` has the others.

The same file is compiled by the baseline version and by the candidate. Lean's own hashes differ between versions, so
the hash here is by structure, without binder names and metadata. Names are written with their components apart, since
`a.b` with one component and with two print alike.
-/

open Lean

namespace NatRecursion

/-- A name as text, without a collision: each component quoted, a numeric one bare. -/
def encode (n : Name) : String :=
  " ".intercalate <| n.components.map fun
    | .str _ s => s.quote
    | .num _ k => toString k
    | .anonymous => "_"

def coreRoots : List Name := [`Init, `Std, `Lean, `Lake]
def isCore (m : Name) : Bool := coreRoots.contains m.getRoot

/-- What a run leaves out: the modules and constants of this study itself. -/
def ownRoot : Name := `NatRecursion

/-- The modules with a compiled file under `dir`, by name. -/
partial def modulesUnder (dir : System.FilePath) (at_ : Name := .anonymous) : IO (Array Name) := do
  let mut out := #[]
  for e in (← dir.readDir).qsort (·.fileName < ·.fileName) do
    if ← e.path.isDir then out := out ++ (← modulesUnder e.path (.str at_ e.fileName))
    else if e.fileName.endsWith ".olean" then out := out.push (.str at_ (e.fileName.dropEnd 6).toString)
  return out

/-- Lines `module<TAB>reason`. A reason is required. A module stands for all below it, too. -/
def readExcluded (file : System.FilePath) : IO (Except String (Array Name)) := do
  let mut out := #[]
  for l in ← IO.FS.lines file do
    if l.isEmpty || l.startsWith "#" then continue
    let [m, reason] := (l.splitOn "\t") | return .error s!"{file}: `{l}` has no reason"
    if reason.trimAscii.isEmpty then return .error s!"{file}: `{m}` has no reason"
    out := out.push m.toName
  return .ok out

structure Tree where
  env : Environment
  /-- Everything that isn't core's, with its module. -/
  roots : Array (Name × Name)
  /-- Further proofs of a lemma that is a root already. -/
  copies : Array (ConstantInfo × Name)

def safe (c : ConstantInfo) : Bool := !(c.isUnsafe || c.isPartial)

def moduleOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?).getD .anonymous

/-- Whether the source has a place where `n` is declared. What the compiler makes beside a declaration, a matcher or
an equation, has none; what somebody wrote has one, whatever its name looks like. -/
def isWritten (env : Environment) (n : Name) : Bool :=
  [OLeanLevel.exported, .server, .private].any fun level => (declRangeExt.find? (level := level) env n).isSome

def bodyOf? : ConstantInfo → Option Expr
  | .defnInfo d => some d.value
  | .thmInfo t => some t.value
  | .opaqueInfo o => some o.value
  | _ => none

/-- Loads `modules` and lists what they declare. -/
def load (modules : Array Name) : IO Tree := do
  let env ← importModules (modules.map fun m => { module := m }) {} (loadExts := false)
  let mut roots := #[]
  let mut copies := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isCore m || m.getRoot == ownRoot then continue
    for c in d.constants do
      unless safe c do continue
      if moduleOf env c.name == m then roots := roots.push (c.name, m)
      else if let (some a, some b) := (bodyOf? c, (env.find? c.name).bind bodyOf?) then
        if a != b then copies := copies.push (c, m)
  return { env, roots, copies }

/-- The further proofs that core's own modules have of a lemma. Which of them an environment shows depends on what was
imported, so a tree may show another one than the whole release does. -/
def furtherOfCore (env : Environment) : NameMap (List ConstantInfo) := Id.run do
  let mut out : NameMap (List ConstantInfo) := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless isCore m do continue
    for c in d.constants do
      if moduleOf env c.name != m && c matches .thmInfo _ then out := out.insert c.name (c :: (out.find? c.name).getD [])
  return out

/-- The modules under `dir`, without the excluded ones and what is below them. What is in a module named like one of
core's or of this study would be taken for theirs, so a tree with one is refused. -/
def discover (dir : System.FilePath) (excluded : Array Name) : IO (Array Name) := do
  let all ← modulesUnder dir
  if let some m := all.find? fun m => isCore m || m.getRoot == ownRoot then
    throw <| IO.userError s!"{dir}: the module {m} has a name that is reserved for Lean or for this study"
  return all.filter fun m => !excluded.any (·.isPrefixOf m)

/-! ## Hashes -/

def mix (a b : UInt64) : UInt64 := let x := (a ^^^ b) * 1099511628211; x ^^^ (x >>> 29)
def hashText (s : String) : UInt64 := s.toUTF8.foldl (fun h b => mix h b.toUInt64) 14695981039346656037

def hashLevel (ps : List Name) : Level → UInt64
  | .zero => 11
  | .succ l => mix 12 (hashLevel ps l)
  | .max a b => mix 13 (mix (hashLevel ps a) (hashLevel ps b * 31))
  | .imax a b => mix 14 (mix (hashLevel ps a) (hashLevel ps b * 31))
  | .param n => mix 15 (ps.idxOf n).toUInt64
  | .mvar _ => 16

abbrev Cache := Std.HashMap Expr UInt64

partial def hashTerm (ps : List Name) (e : Expr) : StateM Cache UInt64 := do
  if let some h := (← get)[e]? then return h
  let go := hashTerm ps
  let h ← match e with
    | .bvar i => pure (mix 21 i.toUInt64)
    | .sort l => pure (mix 22 (hashLevel ps l))
    | .const n us => pure (us.foldl (fun h l => mix h (hashLevel ps l)) (mix 23 (hashText (encode n))))
    | .app f a => pure (mix 24 (mix (← go f) ((← go a) * 31)))
    | .lam _ t b _ => pure (mix 25 (mix (← go t) ((← go b) * 31)))
    | .forallE _ t b _ => pure (mix 26 (mix (← go t) ((← go b) * 31)))
    | .letE _ t v b _ => pure (mix (mix 27 (← go t)) (mix (← go v) ((← go b) * 31)))
    | .lit (.natVal n) => pure (mix 28 (hashText (toString n)))
    | .lit l => pure (mix 29 (hashText (reprStr l)))  -- 4.38 has byte arrays beside strings
    | .mdata _ b => go b
    | .proj n i b => pure (mix (mix 30 (hashText (encode n))) (mix i.toUInt64 ((← go b) * 31)))
    | .fvar _ | .mvar _ => pure 31
  modify (·.insert e h)
  return h

/-- The hash of a closed term, with the universe parameters by position. -/
def hashOf (ps : List Name) (e : Expr) : UInt64 := ((hashTerm ps e).run {}).1

/-! ## Axioms -/

abbrev Source := Name → Option ConstantInfo

/-- What a constant mentions. A type, its constructors and its recursor count as one. -/
def mentions (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((bodyOf? ci).map (·.getUsedConstants)).getD #[] ++ match ci with
    | .inductInfo i => (i.ctors ++ i.all).toArray ++ i.all.toArray.map mkRecName
    | .ctorInfo c => #[c.induct]
    | .recInfo r => r.all.toArray ++ r.rules.toArray.flatMap (·.rhs.getUsedConstants)
    | _ => #[]

/-- Everything reached from the roots, and who mentions it. -/
partial def graph (find? : Source) (roots : Array Name) : Std.HashMap Name (Array Name) × Array ConstantInfo := Id.run do
  let mut users : Std.HashMap Name (Array Name) := {}
  let mut seen : NameSet := {}
  let mut found := #[]
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := find? n | continue
    found := found.push ci
    for m in mentions ci do
      users := users.alter m fun | none => some #[n] | some a => some (a.push n)
      todo := todo.push m
  return (users, found)

/-- Everything from which one of `targets` is reached, themselves included. -/
partial def dependents (users : Std.HashMap Name (Array Name)) (targets : Array Name) : NameSet := Id.run do
  let mut out : NameSet := {}
  let mut todo := targets
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if out.contains n then continue
    out := out.insert n
    todo := todo ++ users.getD n #[]
  return out

abbrev Reach := Array (Name × NameSet)

/-- For each axiom reached from the roots, all that reaches it. -/
def reaching (find? : Source) (roots : Array Name) : Reach := Id.run do
  let (users, found) := graph find? roots
  let axs := found.filterMap fun | .axiomInfo a => some a.name | _ => none
  return (axs.qsort Name.lt).map fun a => (a, dependents users #[a])

def axiomsOf (r : Reach) (n : Name) : List Name := (r.filter (·.2.contains n)).toList.map (·.1)

/-! ## The table -/

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom"
  | .inductInfo _ => "type" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .quotInfo _ => "quotient"

/-- One line of an inventory. `body` is for all that a statement can depend on beside the type; 0 where that is nothing,
as for a theorem. -/
structure Row where
  name : String
  module : String
  kind : String
  axioms : List String
  statement : UInt64
  body : UInt64
  /-- `isWritten`. -/
  written : Bool
  deriving Inhabited

def Row.text (r : Row) : String :=
  "\t".intercalate [r.name, r.module, r.kind, ",".intercalate r.axioms, toString r.statement, toString r.body,
    if r.written then "written" else ""]

def Row.parse (l : String) : Except String Row := do
  let [name, module, kind, axs, s, b, w] := l.splitOn "\t" | throw s!"not a line of an inventory: {l}"
  let (some s, some b) := (s.toNat?, b.toNat?) | throw s!"not a line of an inventory: {l}"
  unless w.isEmpty || w == "written" do throw s!"not a line of an inventory: {l}"
  return { name, module, kind, axioms := if axs.isEmpty then [] else axs.splitOn ",", statement := s.toUInt64
           body := b.toUInt64, written := !w.isEmpty }

/-- `rest`: the hash of what isn't the statement, `Record.hash`, or 0. -/
def rowOf (c : ConstantInfo) (rest : UInt64) (module : Name) (axioms : List Name) (written : Bool) : Row :=
  { name := encode c.name, module := encode module, kind := kindOf c, axioms := axioms.map encode
    statement := hashOf c.levelParams c.type, body := rest, written }

end NatRecursion
