
/-!
# Step M195: the evidence reader when it hands over to Lean, its parts, and an editor

`run.sh` puts this after step M176's `Runs.lean`, without that file's last line, and runs the two as one file in step M121's package. So the queries, the evidence as text and the comparison of answers are step M176's. `PROTOCOL.md` says what is measured. `M195_MODE` is `cohort`, `parts`, `look`, `text` or `none`. The records have the same columns as step M176's.
-/

namespace M176Runs

/-- The command as it was, the command now, and the command as it was once more. The last is a control: what differs from the first is scatter. -/
def cohortWays : List (String × (Nat → Derivation → String)) := [("before", called), ("now", called), ("again", called)]

/-- How the evidence is elaborated: by Lean, by the reader, or by the reader without anything for an editor. -/
def elaborators : List (String × (Term → TermElabM Expr)) :=
  [("lean", M176Written.elabByLean), ("reader", M176Written.elabEvidence), ("silent", fun w => withEnableInfoTree false (M176Written.elabEvidence w))]

/-- The parts of a confirmation in microseconds: the request, the evidence, the kernel's check, and the rest, which is the statement, the theorem and the message. Only the way to elaborate differs. -/
def split (put : Out) (x : Asked) (what : String) (ev : String) (ways : List (String × (Term → TermElabM Expr))) (runs : Nat) : CommandElabM Unit := do
  let stx ← parse (text ev)
  for run in [0:runs + 1] do
    for (way, elabw) in turned ways run do
      let s ← get
      let at_ ← IO.mkRef #[(← IO.monoNanosNow, ← IO.getNumHeartbeats)]
      withScope (fun s => { s with opts := Elab.async.set s.opts false }) <| liftTermElabM do
        discard <| runWith `parts M19Confirm.checked ⟨stx[1]⟩ (some ⟨stx[2][1]⟩) `t (fun _ => do at_.modify (·.push (← IO.monoNanosNow, ← IO.getNumHeartbeats))) elabw
      set s
      let #[start, request, evidence, checked, rest] ← at_.get | throwError "{x.name}: other parts"
      if run > 0 then
        for (part, from_, to) in [("request", start, request), ("evidence", request, evidence), ("check", evidence, checked), ("rest", checked, rest)] do put s!"{what}, {part}" way (run - 1) ((to.1 - from_.1) / 1000)
        put s!"{what}, evidence, heartbeats" way (run - 1) (evidence.2 - request.2)
        put s!"{what}, check, heartbeats" way (run - 1) (checked.2 - evidence.2)

/-- What the reader does before it hands over: it looks at the syntax up to the last word. In nanoseconds. -/
def handover (put : Out) (x : Asked) (runs : Nat) : CommandElabM Unit := do
  let ev : Term := ⟨(← parse (text (called x.n x.D)))[2][1]⟩
  for run in [0:runs + 1] do
    let start ← IO.monoNanosNow
    if (M176Written.evidence? ev).isSome then throwError "{x.name}: this is written out"
    let ns := (← IO.monoNanosNow) - start
    if run > 0 then put "look" "reader" (run - 1) ns

elab "#m195_measured" : command => do
  let mode := (← IO.getEnv "M195_MODE").getD "none"
  if mode == "none" then return
  let runs := (← env "M195_RUNS").toNat!
  let h ← IO.FS.Handle.mk (← env "M195_OUT") .write
  for line in ← IO.FS.lines (← env "M195_FILE") do
    let x ← ofExcept (Asked.read line)
    let s ← get
    withScope (fun s => { s with opts := unlimited s.opts }) do declare x
    let put := out h x
    match mode with
    | "cohort" => turns (fun what way said => throwError "{x.name}, {what}, {way}: {said}") put x "left to Lean" x.D true runs cohortWays
    | "parts" =>
      split put x "written out" (withZeros x.D) elaborators runs
      split put x "left to Lean" (called x.n x.D) (elaborators.take 2) runs
    | "look" => handover put x runs
    -- The evidence as text, for `editor.py`.
    | "text" => h.putStrLn s!"{x.name}\t{withZeros x.D}"
    | _ => throwError "no such mode: {mode}"
    set s
    h.flush

/-! ## For an editor -/

/-- Declares the request of this name in `M195_FILE`. -/
elab "#asked " name:str : command => do
  for line in ← IO.FS.lines (← env "M195_FILE") do
    let x ← ofExcept (Asked.read line)
    if x.name == name.getString then
      withScope (fun s => { s with opts := unlimited s.opts }) do declare x
      return
  throwError "no such request"

/-- `#logic_neg_confirm` where the reader tells an editor nothing, as in the first version of step M176A. A control: `editor.py` has to see the difference. -/
elab "#blind " ans:term:max " by " w:term:max " as " name:ident : command =>
  GraphGen.atomically (runWith `blind M19Confirm.checked ans (some w) name.getId (elabw := fun w => withEnableInfoTree false (M176Written.elabEvidence w)))

end M176Runs

open M176Runs
#m195_measured
