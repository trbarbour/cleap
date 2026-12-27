import Cleap
import Cleap.Bridge.LU5Scope

/-! # Every logic definition of the repository, read by the rule (step LU5)

`lake env lean --run Count.lean FILES`: for each `@[logic]` declaration that parses, one line of JSON: its place, its choices, and the places that the rule reports. Nothing is elaborated. The logic syntax is
active in such a declaration wherever it stands, so its text is enough. -/

open Lean Parser
open Cleap.Bridge.LU5Scope

/-- The declaration that starts at `pos`. -/
def declaration (env : Environment) (ctx : InputContext) (pos : String.Pos.Raw) : Except String Syntax :=
  let s := (categoryParser `command 0).fn.run ctx { env, options := {} } (getTokenTable env) { (mkParserState ctx.inputString) with pos }
  if s.hasError then .error (s.toErrorMsg ctx) else .ok s.stxStack.back

unsafe def main (files : List String) : IO Unit := do
  initSearchPath (← findSysroot) [".lake/build/lib/lean", "../../.lake/build/lib/lean", "../../lists/.lake/build/lib/lean"]
  enableInitializersExecution
  let env ← importModules #[{ module := `Cleap }, { module := `Cleap.Bridge.LU5Scope }] {} (loadExts := true)
  for f in files do
    let text ← IO.FS.readFile f
    let ctx := mkInputContext text f
    let mut pos : String.Pos.Raw := 0
    for line in text.splitOn "\n" do
      if line.trimAsciiStart.startsWith "@[logic" && !(line.trimAsciiStart.startsWith "@[logic_") then
        let start : String.Pos.Raw := ⟨pos.byteIdx + (line.utf8ByteSize - line.trimAsciiStart.toString.utf8ByteSize)⟩
        let at? (p : String.Pos.Raw) : Json := toJson (ctx.fileMap.toPosition p).line
        match declaration env ctx start with
        | .error e => IO.println (Json.mkObj [("file", f), ("line", at? start), ("error", e)]).compress
        | .ok s =>
          let choices := (nodes s).filter (choice? · |>.isSome)
          let found := (boundaries s).map fun b => Json.mkObj [("line", at? (b.token.getPos?.getD 0)), ("guards", toJson (b.guards.map written))]
          IO.println (Json.mkObj [("file", f), ("line", at? start), ("choices", toJson choices.length), ("found", toJson found),
            ("text", if found.isEmpty then "" else written s)]).compress
      pos := ⟨pos.byteIdx + line.utf8ByteSize + 1⟩
