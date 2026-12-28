import Cleap.Bridge.Extract

/-!
# Cleap.Bridge.REP145Copy: private copies of the reader of `source%`, each with one change (step REP145, an experiment)

doc/TASK-LEAN-AFTER-1258.md, "REP145"; doc/reports/REPORT-REP145.md. The reader of `source%` can't be extended from outside, and a
copy by hand would soon be out of date. **`reader_copy NS "token% " edits`** makes the copy from the text of
`Cleap/Bridge/Extract.lean` itself, when this module is built: it makes the edits, declares everything in the namespace `NS`, and
`token% q` is then the copy's `source% q`.

* Each edit must fit at exactly one place of the text, or the copy isn't made (`edited`).
* The copy differs in nothing else. Its messages still say `source%`, so they can be compared with the original's.

The public reader is unchanged. **No command, rule or table reads this module.**
-/

namespace Cleap.REP145

open Lean Elab Command

/-- The text of the public reader. -/
def readerText : String := include_str "Extract.lean"

/-- A change of the text: what stands there, and what is put in its place. -/
abbrev Edit := String × String

/-- **The text with the edits**, or the edit that doesn't fit at exactly one place. -/
def edited (text : String) : List Edit → Except String String
  | [] => .ok text
  | (old, new) :: es => match text.splitOn old with
    | [a, b] => edited (a ++ new ++ b) es
    | l => .error s!"the edit fits at {l.length - 1} places:\n{old}"

/-- What makes a copy of the reader: a namespace and a token of its own, without the header and without the hook by which other
commands find the public reader. -/
def renamed (ns token : String) : List Edit :=
  [("namespace Cleap.Bridge.Extract\n", s!"namespace {ns}\n"), ("end Cleap.Bridge.Extract\n", s!"end {ns}\n"),
    ("elab (name := sourceTerm) \"source% \"", s!"elab (name := sourceTerm) \"{token}\""),
    ("initialize Cleap.Meta.sourceReaderHook.set (some readSource)\n", "")]

/-- Elaborates the commands of a text. -/
def elabText (text : String) : CommandElabM Unit := do
  let ctx := Parser.mkInputContext text "<reader copy>"
  let mut state : Parser.ModuleParserState := {}
  for _ in [0:text.length] do
    let scope := (← get).scopes.head!
    let pm := { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (cmd, next, log) := Parser.parseCommand ctx pm state {}
    if log.hasErrors then throwError "reader_copy: {← log.toList.mapM (·.toString)}"
    if Parser.isTerminalCommand cmd then return
    elabCommandTopLevel cmd
    state := next

/-- One edit: `"old" => "new"`. -/
syntax editStx := str " => " str

/-- **`reader_copy NS "token% " [edits]`** declares the copy of the reader with these edits. -/
elab "reader_copy " ns:ident token:str " [" es:sepBy(editStx, ",") "]" : command => do
  let edits ← es.getElems.mapM fun
    | `(editStx| $old:str => $new:str) => pure (old.getString, new.getString)
    | _ => throwUnsupportedSyntax
  -- The header stays away: imports, documentation and the owner's mark.
  let start := "namespace Cleap.Bridge.Extract\n"
  let [_, body] := readerText.splitOn start | throwError "reader_copy: the reader has another shape"
  match edited (start ++ body) (renamed ns.getId.toString token.getString ++ edits.toList) with
  | .ok text => elabText text
  | .error e => throwError "reader_copy: {e}"

/-! ## The copies -/

-- **One case**: the rule for a term looks through an annotation.
reader_copy Case "case% " [
  "  let e ← instantiateMVars e\n  -- The lifter writes" =>
  "  let e ← instantiateMVars e\n  if let .mdata _ e := e then return ← rec' s e\n  -- The lifter writes"]

-- **At the entry**: a definition is read without its annotations, wherever the reader takes one up.
reader_copy Entry "entry% " [
  "/-- The source type of a skeleton type. Structural" =>
  "/-- A definition's value without its annotations, which mean nothing. -/
def bare (e : Expr) : CoreM Expr := Core.transform e (pre := fun
  | .mdata _ e => return .visit e
  | _ => return .continue)

/-- The source type of a skeleton type. Structural",
  "let value := info.value.instantiateLevelParams info.levelParams ls" =>
  "let value ← bare (info.value.instantiateLevelParams info.levelParams ls)",
  "let v := v.instantiateLevelParams ci.levelParams ls" => "let v ← bare (v.instantiateLevelParams ci.levelParams ls)",
  "(tmOf [] v).run #[]" => "(tmOf [] (← bare v)).run #[]",
  "lambdaBoundedTelescope v arity" => "lambdaBoundedTelescope (← bare v) arity"]

-- **No change**, as a control of the copying itself.
reader_copy Same "same% " []

end Cleap.REP145
