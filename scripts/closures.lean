import Lean

/-!
Step I18.5 (doc/TASK-I18.md N8): what each file of `KicsLean` really uses, to choose the next files to convert to
Lean modules. By hand, after `lake build KicsLean`: `lake env lean --run scripts/closures.lean`.

One row for each file, `file | lines | reaches | not modules | unfolded`:
* **reaches**: the files of `KicsLean` where the types and the values of its constants, and of what these use, are
  declared. Its import lines may name more. A notation, an attribute, an instance that was erased, a tactic and a
  name that is only mentioned aren't seen. The files it reaches need their own: read their rows too;
* **not modules**: how many of those have no `module` header, with their lines: what must be converted first;
* **unfolded**: its definitions that a file of `KicsLean` above it names in a `simp`, `dsimp`, `rw` or `unfold`. Each
  needs `@[expose]` or a law when that file is converted. Read from the text, by the end of the name, so two
  definitions with one ending count twice; a client that unfolds by `rfl` isn't seen.
-/

open Lean

def ours (m : Name) : Bool := (`KicsLean).isPrefixOf m && m != `KicsLean

/-- The definition that an equation lemma is about. -/
def lemmaOf? (n : Name) : Option Name :=
  match privateToUserName n with
  | .str f s => if s == "eq_def" || s == "eq_unfold" || (s.startsWith "eq_" && (s.drop 3).isNat) then some f else none
  | _ => none

/-- The names in the lists of `simp`, `dsimp` and `rw`, and after `unfold`. -/
def unfoldedIn (text : String) : NameSet := Id.run do
  let mut out : NameSet := {}
  for (word, close) in [("simp", ']'), ("rw", ']'), ("unfold", '\n')] do
    for part in (text.splitOn (word ++ " ")).drop 1 do
      let part := if part.startsWith "only " then (part.drop 5).toString else part
      if close == ']' && !part.startsWith "[" then continue
      let list := (part.takeWhile (· != close)).toString
      for t in list.splitToList fun c => !(c.isAlphanum || c == '.' || c == '_' || c == '\'' || c.toNat > 127) do
        if !t.toName.isAnonymous then out := out.insert t.toName
  return out

def uses (c : ConstantInfo) : NameSet :=
  let ofType := c.type.getUsedConstantsAsSet
  match c.value? (allowOpaque := true) with
  | some v => ofType.append v.getUsedConstantsAsSet
  | none => match c with
    | .inductInfo i => i.ctors.foldl (·.insert ·) ofType
    | _ => ofType

def main : IO Unit := do
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let env ← importModules #[{ module := `KicsLean }] {} (loadExts := false)
  -- An equation lemma is made where it is first needed, perhaps in several files: it counts as its definition's.
  let moduleOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? (((lemmaOf? n).filter env.contains).getD n)).map fun i => env.header.moduleNames[i.toNat]!
  let mut direct : NameMap NameSet := {}        -- by constant of ours: the constants of ours it uses
  for (n, c) in env.constants.map₁.toList do
    let some m := moduleOf n | continue
    unless ours m do continue
    let us := (uses c).toList
    direct := direct.insert n (us.foldl (fun s u => if (moduleOf u).any ours then s.insert u else s) {})
  let mut mentioned : NameMap NameSet := {}     -- by file: the names its tactics unfold or rewrite with
  for m in env.header.moduleNames do
    if ours m then mentioned := mentioned.insert m (unfoldedIn (← IO.FS.readFile (modToFilePath "." m "lean")))
  let mut rows : Array (Nat × String) := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless ours m do continue
    let mut seen : NameSet := {}
    let mut todo := data.constNames.toList
    let mut files : NameSet := {}
    while !todo.isEmpty do
      let n :: rest := todo | break
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some f := moduleOf n then if ours f && f != m then files := files.insert f
      todo := ((direct.find? n).getD {}).toList ++ todo
    let source (f : Name) : IO (Array String) := IO.FS.lines (modToFilePath "." f "lean")
    let lines (f : Name) : IO Nat := return (← source f).size
    let converted (f : Name) : IO Bool := return (← source f)[0]? == some "module"
    let old ← files.toList.filterM fun f => return !(← converted f)
    let oldLines ← old.foldlM (fun s f => return s + (← lines f)) 0
    let text ← IO.FS.readFile (modToFilePath "." m "lean")
    -- Those that the file writes; not the ones that Lean adds to an inductive type.
    let written := ((text.splitOn "def ").drop 1).map fun part => (part.takeWhile fun c => !c.isWhitespace).toString.toName
    let defs := data.constNames.filter fun n =>
      (env.find? n) matches some (.defnInfo _) && written.any (fun w => !w.isAnonymous && w.isSuffixOf (privateToUserName n))
    let unfolded := defs.filter fun n => mentioned.toList.any fun (m', names) =>
      m' != m && names.toList.any (·.isSuffixOf n)
    let state := if ← converted m then " (module)" else ""
    let which := if old.isEmpty || old.length > 5 then "" else
      ": " ++ ", ".intercalate (old.map fun f => (f.replacePrefix `KicsLean .anonymous).toString)
    rows := rows.push (oldLines, s!"{m}{state} | {← lines m} | {files.toList.length} | {old.length} ({oldLines} lines{which}) | {unfolded.size} of {defs.size}")
  for (_, r) in rows.qsort (fun a b => a.1 < b.1) do IO.println r
