
/-!
# Step M216: the parts of an editor's wait, in Lean's own process

`run.sh` puts this after step M176's `Runs.lean` and step M195's `Split.lean`. `PROTOCOL.md` says what is measured. `M216_MODE` is `parts` or `text`.
-/

namespace M216Parts

open M176Runs Lean.Server

/-! ## Layouts -/

/-- A line break after each line of evidence. -/
def lines (s : String) : String := s.replace "⟩, ⟨" "⟩,\n⟨"
/-- And at the first blank behind 100 characters. -/
def narrow (s : String) : String :=
  let (out, _) := s.foldl (init := ("", 0)) fun (out, at_) c => if c == '\n' || (c == ' ' && at_ > 100) then (out.push '\n', 0) else (out.push c, at_ + 1)
  out
def layouts : List (String × (String → String)) := [("one", id), ("lines", lines), ("narrow", narrow ∘ lines)]

/-! ## The search for names, as Lean does it, and with one count -/

/-- Lean's place for each of these positions, in one pass over the text. -/
def placesOf (text : FileMap) (ps : Array String.Pos.Raw) : Std.HashMap String.Pos.Raw Lsp.Position := Id.run do
  let s := text.source
  let mut found := {}
  let mut (p, line, column) := ((0 : String.Pos.Raw), 0, 0)
  for q in ps.qsort (· < ·) do
    while p < q && !p.atEnd s do
      let c := p.get s
      (line, column) := if c == '\n' then (line + 1, 0) else (line, column + c.utf16Size.toNat)
      p := p.next s
    found := found.insert q ⟨line, column⟩
  return found

/-- `findReferences`, with the places counted once. -/
def sharedReferences (text : FileMap) (trees : Array InfoTree) : Array Reference := Id.run do
  let collect : StateT (Array (Lsp.RefIdent × Syntax.Range × ContextInfo × Info × Bool)) Id Unit := do
    for tree in trees do
      tree.visitM' (postNode := fun ci info _ => do
        let some (ident, isBinder) := identOf ci info | return
        let some range := info.range? | return
        if info.stx.getHeadInfo matches .original .. then modify (·.push (ident, range, ci, info, isBinder)))
  let found := (collect.run #[]).2
  let places := placesOf text (found.flatMap fun (_, r, _) => #[r.start, r.stop])
  return found.map fun (ident, r, ci, info, isBinder) =>
    { ident, range := ⟨places.getD r.start default, places.getD r.stop default⟩, stx := info.stx, ci, info, isBinder }

-- Never inlined: the compiler otherwise runs a pure search before the clock starts.
@[noinline] def leanSearch (text : FileMap) (trees : Array InfoTree) : IO (Array Reference) := return findReferences text trees
@[noinline] def sharedSearch (text : FileMap) (trees : Array InfoTree) : IO (Array Reference) := return sharedReferences text trees
@[noinline] def moduleRefs (text : FileMap) (trees : Array InfoTree) : IO ModuleRefs := return findModuleRefs text trees

/-! ## The parts -/

def rounds : CommandElabM Nat := return (← env "M216_RUNS").toNat!

/-- What the reader notes: place, term, and where the notation is defined. -/
def noted (trees : PersistentArray InfoTree) : Array (Option Syntax.Range × Expr × Name) := trees.toArray.filterMap one
where one : InfoTree → Option (Option Syntax.Range × Expr × Name)
  | .context _ t => one t
  | .node (.ofTermInfo i) _ => some (i.stx.getRange?, i.expr, i.elaborator)
  | _ => none

/-- One run of the command on this text, with its parts in microseconds. The state is put back. The notes are returned. -/
def parts (put : String → Nat → CommandElabM Unit) (src : String) : CommandElabM (Array (Option Syntax.Range × Expr × Name)) := do
  let (stx, us) ← timed (parse src)
  put "parsing" us
  let silent : CommandElabM Unit := do
    let s ← get
    let (_, us) ← timed <| liftTermElabM <| withEnableInfoTree false (M176Written.elabEvidence ⟨stx[2][1]⟩)
    put "evidence, without notes" us
    set s
  silent
  let s ← get
  let at_ ← IO.mkRef #[← IO.monoNanosNow]
  modify fun s => { s with infoState := { enabled := true } }
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) <| liftTermElabM do
    discard <| runWith `parts M19Confirm.checked ⟨stx[1]⟩ (some ⟨stx[2][1]⟩) `t (fun _ => do at_.modify (·.push (← IO.monoNanosNow))) M176Written.elabEvidence
  let #[start, request, evidence, checked, rest] ← at_.get | throwError "other parts"
  for (part, a, b) in [("request", start, request), ("evidence, with notes", request, evidence), ("check", evidence, checked), ("statement and message", checked, rest)] do put part ((b - a) / 1000)
  let text := FileMap.ofString src
  let env ← getEnv
  let trees := (← get).infoState.trees.toArray.map fun t => InfoTree.context (.commandCtx { env, fileMap := text, options := {}, currNamespace := .anonymous, openDecls := [], mctx := {}, ngen := {} }) t
  let (theirs, us) ← timed (leanSearch text trees)
  put "findReferences" us
  let (ours, us) ← timed (sharedSearch text trees)
  put "findReferences, shared" us
  let (_, us) ← timed (moduleRefs text trees)
  put "findModuleRefs" us
  unless theirs.size > 0 && theirs.map (fun r => (r.ident, r.range, r.isBinder)) == ours.map (fun r => (r.ident, r.range, r.isBinder)) do throwError "the shared search finds something else"
  put "characters, a count" src.length
  put "notes, a count" trees.size
  put "names, a count" theirs.size
  let notes := noted (← get).infoState.trees
  -- All but the command's own.
  unless notes.size + 2 > trees.size do throwError "{notes.size} of {trees.size} notes were read"
  set s
  return notes

elab "#m216_measured" : command => do
  let some mode ← IO.getEnv "M216_MODE" | return
  let h ← IO.FS.Handle.mk (← env "M216_OUT") .write
  for line in ← IO.FS.lines (← env "M195_FILE") do
    let x ← ofExcept (Asked.read line)
    let s ← get
    withScope (fun s => { s with opts := unlimited s.opts }) do declare x
    match mode with
    | "parts" =>
      let mut first? := none
      for run in [0:(← rounds) + 1] do
        for (layout, f) in turned layouts run do
          let notes ← parts (fun what us => h.putStrLn s!"{x.name}\t{layout}\t{what}\t{run}\t{us}") (f (text (withZeros x.D)))
          match first? with
          | none => first? := some notes
          | some first => unless first == notes do throwError "{x.name}, {layout}: other notes"
    -- The evidence as text, for `editor.py`, with `\n` for a line break.
    | "text" => for (layout, f) in layouts do h.putStrLn s!"{x.name}\t{layout}\t{(f (withZeros x.D)).replace "\n" "\\n"}"
    | _ => throwError "no such mode: {mode}"
    set s
    h.flush

/-! ## For the server -/

/-- The same syntax, but not as the user's own. Hovers look at its place, and Lean's search for names passes over it. -/
partial def hidden : Syntax → Syntax
  | .node i k args => .node (hide i) k (args.map hidden)
  | .atom i v => .atom (hide i) v
  | .ident i r n p => .ident (hide i) r n p
  | .missing => .missing
where hide : SourceInfo → SourceInfo
  | .original _ a _ b => .synthetic a b true
  | i => i

/-- `#logic_neg_confirm` whose notes lie on hidden syntax. A control: uses have to be lost. -/
elab "#hidden " ans:term:max " by " w:term:max " as " name:ident : command =>
  GraphGen.atomically (runWith `hidden M19Confirm.checked ans (some w) name.getId (elabw := fun w => M176Written.elabEvidence ⟨hidden w⟩))

end M216Parts

open M216Parts
#m216_measured
