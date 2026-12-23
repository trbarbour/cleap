import Lean

/-!
Step I20.2 (doc/TASK-I20.md N1, N4): who needs the body of a definition. By hand, after `lake build`:

  `lake env lean --run scripts/body-needs.lean MODULE ROOT...`

For each definition of `MODULE` it asks Lean's kernel to check the constants of every other module that `ROOT...`
import, once more, **with that body withheld**: the definition is an axiom there, as it is for a client that is a
Lean module when the body is not exposed. What then fails needs the body. It is found by the kernel and not read
from the text, so `rfl`, `decide` and an unfolding inside a type are seen; `scripts/closures.lean` sees none of them.

One line for each finding, `definition | how | module | constant`, where `how` is
* `type`: a definition or an instance whose own typing needs the body: the client computes with it in a type;
* `runs`: a theorem that needs it and whose proof holds a decision that the kernel runs (`decide`), or a part of one;
* `proof`: another theorem that needs it, by `rfl` or by a step that unfolds;
* `equation`: a theorem whose proof uses an equation lemma of the definition (`simp`, `rw`, `unfold`): it needs the
  lemma's statement and not the body. The lemma itself isn't listed.

To withhold a body it writes the compiled module again, with an axiom, to a directory of its own, and a process of its
own imports that and asks the kernel: an environment is given back to the system only when its process ends. A first
run withholds all the bodies at once: only what fails there can fail when one is withheld.
-/

open Lean

/-- The definition that an equation lemma is about. -/
def lemmaOf? (n : Name) : Option Name :=
  match privateToUserName n with
  | .str f s => if s == "eq_def" || s == "eq_unfold" || (s.startsWith "eq_" && (s.drop 3).isNat) then some f else none
  | _ => none

/-- The compiled module with the definitions of `hidden` as axioms. -/
def withhold (hidden : NameSet) (data : ModuleData) : ModuleData :=
  { data with constants := data.constants.map fun c => match c with
    | .defnInfo d => if hidden.contains d.name then .axiomInfo { d.toConstantVal with isUnsafe := false } else c
    | _ => c }

/-- The parts of a compiled module that exist: one of a legacy file, up to three of a module's. -/
def parts (file : System.FilePath) : IO (Array System.FilePath) :=
  #[file, file.addExtension "server", file.addExtension "private"].filterM (·.pathExists)

/-- Makes the new directory `dir`: the compiled files of `lib`, as links, but the module `m` with the bodies of `hidden`
withheld. -/
def copyWithout (lib dir : System.FilePath) (m : Name) (hidden : NameSet) : IO Unit := do
  let mut links : System.FilePath := dir
  let mut source : System.FilePath := lib
  let comps := m.components
  IO.FS.createDirAll dir
  -- A link to each neighbour of the directories on the way to the module, and copies of those directories.
  for c in comps do
    let mut others : Array String := #[]
    for e in ← source.readDir do
      let isWay := e.fileName == c.toString
      let isFile := e.fileName.startsWith (c.toString ++ ".olean") && c == comps.getLast!
      unless isWay || isFile do
        others := others.push e.path.toString
    unless others.isEmpty do
      discard <| IO.Process.run { cmd := "ln", args := #["-s", "-t", links.toString] ++ others }
    source := source / c.toString
    links := links / c.toString
    if ← source.isDir then
      if c == comps.getLast! then
        discard <| IO.Process.run { cmd := "ln", args := #["-s", source.toString, links.toString] }
      else IO.FS.createDirAll links
  let files ← parts (modToFilePath lib m "olean")
  let read ← readModuleDataParts files
  let out := files.map fun f => (modToFilePath dir m "olean").withFileName f.fileName.get!
  saveModuleDataParts m ((read.zip out).map fun ((data, _), file) => (file, withhold hidden data))

/-- The environment of `roots`, whose compiled files are in `dir`. -/
def load (dir : System.FilePath) (roots : Array Name) : IO Environment := do
  searchPathRef.set [dir, (← findSysroot) / "lib" / "lean"]
  importModules (roots.map ({ module := · })) {} (loadExts := false)

/-- The heartbeats that one constant may take. Without a body the kernel can search long before it gives up; with every
body each of the constants found passes under this limit, and that is checked. -/
def limit : USize := 20000000

/-- Whether the kernel accepts the constant in `env`, under another name. -/
def accepted (env : Environment) (c : ConstantInfo) : Bool :=
  let n := `BodyNeeds.copy
  let decl? : Option Declaration := match c with
    | .thmInfo t => some (.thmDecl { t with name := n, all := [n] })
    | .defnInfo d => if d.safety matches .safe then some (.defnDecl { d with name := n, all := [n] }) else none
    | .opaqueInfo o => if o.isUnsafe then none else some (.opaqueDecl { o with name := n, all := [n] })
    | _ => none
  match decl? with
  | none => true
  | some d => (env.addDeclCore limit 100000 d none).toBool

/-- A name on one line, so that a process can hand it to another: `toString` loses which parts are numbers. -/
def encode : Name → String
  | .anonymous => ""
  | .str p s => encode p ++ "\ts" ++ s
  | .num p n => encode p ++ "\tn" ++ toString n

def decode (line : String) : Name :=
  ((line.splitOn "\t").drop 1).foldl (init := .anonymous) fun p part =>
    let rest := (part.drop 1).toString
    if part.startsWith "n" then .num p rest.toNat! else .str p rest

/-- The other process: writes the lines of its input whose constants the kernel refuses in the environment of `dir`. -/
def refuse (dir : System.FilePath) (roots : Array Name) : IO UInt32 := do
  let env ← load dir roots
  for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    unless line.isEmpty do
      let some c := env.find? (decode line) | throw (.userError s!"no constant {decode line}")
      unless accepted env c do IO.println line
  return 0

/-- The constants of `candidates` that the kernel refuses in the environment of `dir`, by a process of its own. -/
def refused (dir : System.FilePath) (roots : Array Name) (candidates : Array ConstantInfo) :
    IO (Array ConstantInfo) := do
  let args := #["--run", "scripts/body-needs.lean", "--refuse", dir.toString] ++ roots.map (·.toString)
  let lines := "\n".intercalate (candidates.map (encode ·.name)).toList
  let out ← IO.Process.run { cmd := (← IO.appPath).toString, args } (input? := lines)
  let names : Std.HashSet String := .ofList (out.splitOn "\n")
  let found := candidates.filter fun c => names.contains (encode c.name)
  -- What the process wrote is what was read: no name is lost on the way.
  unless found.size + 1 == (out.splitOn "\n").length do throw (.userError s!"{dir}: an answer that wasn't asked for")
  IO.eprint (if found.isEmpty then "." else "+")
  return found

/-- Runs the actions, four at a time, and gives their results in order. -/
def inFours {α : Type} (actions : Array (IO α)) : IO (Array α) := do
  let mut out := #[]
  for i in [0:actions.size:4] do
    let tasks ← (actions.extract i (i + 4)).mapM (IO.asTask · .dedicated)
    for t in tasks do out := out.push (← IO.ofExcept t.get)
  return out

def usesOf (c : ConstantInfo) : NameSet :=
  let ofType := c.type.getUsedConstantsAsSet
  match c.value? (allowOpaque := true) with
  | some v => ofType.append v.getUsedConstantsAsSet
  | none => ofType

/-- The constant that a file wrote, of which `n` is a part that Lean made: a proof set apart, the body of a recursion
or a `match` (`f._proof_1`, `f._f`, `f.match_1_1`). -/
def written (env : Environment) : Name → Name
  | n@(.str p s) =>
    if (s.startsWith "_" || s.startsWith "match_") && env.contains (privateToUserName p) then written env p else n
  | n@(.num p _) => if env.contains p then written env p else n
  | n => n

/-- How `c`, a part of the constant `owner`, needs the body. The recursion of a proof is a definition to Lean. -/
def how (owner c : ConstantInfo) : String :=
  if !(owner matches .thmInfo _) && !(c matches .thmInfo _) then "type"
  else if (usesOf c).toList.any fun u => u == ``of_decide_eq_true || u == ``of_decide_eq_false then "runs"
  else "proof"

/-- The constants of `candidates` that the kernel refuses when the bodies of `hidden` are withheld. -/
def refusedWithout (lib dir : System.FilePath) (m : Name) (roots : Array Name) (hidden : NameSet)
    (candidates : Array ConstantInfo) : IO (Array ConstantInfo) := do
  copyWithout lib dir m hidden
  refused dir roots candidates

def main (args : List String) : IO UInt32 := do
  if let "--refuse" :: dir :: roots := args then return ← refuse dir (roots.map (·.toName)).toArray
  let m :: roots := args | IO.eprintln "usage: body-needs.lean MODULE ROOT..."; return 2
  let m := m.toName
  let roots := (roots.map (·.toName)).toArray
  let lib ← IO.FS.realPath ".lake/build/lib/lean"
  let tmp ← IO.FS.createTempDir
  try
    let out ← IO.getStdout
    let full ← load lib roots
    let some subject := full.getModuleIdx? m | IO.eprintln s!"{m} isn't imported by {roots}"; return 2
    let moduleOf (n : Name) : Option Name := (full.getModuleIdxFor? n).map fun i => full.header.moduleNames[i.toNat]!
    let ours (f : Name) : Bool := (roots.any fun r => r.getRoot == f.getRoot) || f.getRoot == m.getRoot
    -- Not what Lean makes for its own use: a matcher, a recursor's helper, a lemma for a constructor;
    -- nor an `abbrev`, which is exposed by its nature.
    let source := full.header.moduleData[subject.toNat]!.constants.filter fun c =>
      (c matches .defnInfo { hints := .regular _, .. }) && !c.name.isInternalDetail
        && (full.find? (c.name ++ `rec)).isNone
        && !(c.name matches .str _ "casesOn" | .str _ "recOn" | .str _ "below" | .str _ "brecOn" | .str _ "noConfusion"
          | .str _ "noConfusionType" | .str _ "ctorIdx" | .str _ "ctorElim" | .str _ "ctorElimType")
    let clients : Array ConstantInfo := full.constants.map₁.fold (init := #[]) fun s n c =>
      if (moduleOf n).any (fun f => f != m && ours f) then s.push c else s
    copyWithout lib (tmp / "all") m (source.foldl (·.insert ·.name) {})
    let part := clients.size / 4 + 1
    let candidates := (← inFours <| (Array.range 4).map fun i =>
      refused (tmp / "all") roots (clients.extract (i * part) ((i + 1) * part))).flatten
    IO.eprintln s!"{clients.size} constants above, {candidates.size} need one of the {source.size} bodies"
    unless (← refused lib roots candidates).isEmpty do
      IO.eprintln "the kernel refuses one of them with every body too"; return 2
    let answers ← inFours <| source.mapIdx fun i f =>
      refusedWithout lib (tmp / toString i) m roots (NameSet.empty.insert f.name) candidates
    for f in source, needs in answers do
      let ofPart (c : ConstantInfo) (how : ConstantInfo → String) : String :=
        let owner := (full.find? (written full c.name)).getD c
        s!"{f.name} | {how owner} | {(moduleOf c.name).get!} | {owner.name}"
      let found := needs.filterMap (fun c => if (lemmaOf? c.name).isSome then none else some (ofPart c (how · c)))
        ++ clients.filterMap fun c =>
          if (usesOf c).toList.any (lemmaOf? · == some f.name) then some (ofPart c fun _ => "equation") else none
      for line in found.toList.eraseDups do out.putStrLn line
      out.putStrLn s!"{f.name} | end"
      out.flush
    return 0
  finally IO.FS.removeDirAll tmp
