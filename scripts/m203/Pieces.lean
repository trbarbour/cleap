
/-!
# Step M203: one computation and pieces, against `#logic_neg_confirm`

`run.sh` puts step M176's `Runs.lean` without its last line, step M195's `Split.lean` without its last two, and this into one file, and runs it in step M121's package. So the queries, the evidence as text and the comparison of answers are step M176's. `PROTOCOL.md` says what is measured. `M203_MODE` is `whole`, `wrong`, `parse`, `parts`, `limits`, `memory` or `none`.
-/

namespace M203Runs

open M176Runs

/-- The commands. `today` is the public one as it was in step M203, and `again` the same a second time: what differs from the first is scatter. `now` is the public one since step M203A, with the check of `one`. -/
def commands : List (String × String) :=
  [("today", "#m203_before"), ("again", "#m203_before"), ("now", "#logic_neg_confirm"), ("split", "#m203_split"), ("one", "#m203_one"), ("pieces", "#m203_pieces")]

def answer (s : Said) : String := if s.statement.isSome then "accepted" else (("".intercalate s.messages).splitOn "\n").head!

/-- Commands in turns, from their syntax to their message, after one round that isn't counted. All have to say the same, and to leave the same statement and axioms. -/
def rounds (put : Out) (x : Asked) (what : String) (D : Derivation) (good : Bool) (runs : Nat) (ways : List (String × String)) : CommandElabM Unit := do
  let mut first? : Option Said := none
  for run in [0:runs + 1] do
    for (way, cmd) in turned ways run do
      let (said, us) ← command cmd (← parse s!"{cmd} asked.ans by {withZeros D} as t")
      unless said.statement.isSome == good do throwError "{x.name}, {what}, {way}: {answer said}"
      match first? with
      | none => first? := some said
      | some first => unless first == said do throwError "{x.name}, {what}, {way}: {said.messages}\nand not\n{first.messages}"
      if run > 0 then put what way (run - 1) us

/-- Reading the command's text into syntax, which `rounds` doesn't time. It is the same work for each way: the texts differ in the command's name alone. -/
def parsing (put : Out) (x : Asked) (runs : Nat) : CommandElabM Unit := do
  for run in [0:runs + 1] do
    let text := s!"#logic_neg_confirm asked.ans by {withZeros x.D} as t"
    let start ← IO.monoNanosNow
    discard <| parse text
    let us := ((← IO.monoNanosNow) - start) / 1000
    if run > 0 then put "text to syntax" "all" (run - 1) us

/-- The checks of those commands, without `again`. -/
def checks : List (String × M159Confirm.Check) :=
  [("today", M19Confirm.rowsChecked), ("now", M19Confirm.checked), ("split", M203Pieces.splitCheck), ("one", M203Pieces.oneCheck), ("pieces", M203Pieces.pieceCheck)]

/-- What a new constant is for. -/
def purpose (c : ConstantInfo) : String := Id.run do
  let has (n : Name) : Bool := (c.type.find? (·.isConstOf n)).isSome
  if c.isDefinition then return "tables"
  if has ``M19Cert.AbsentBy then return "theorem"
  if has ``M203Fast.lastF || has ``M203Fast.rowLast then return "last row"
  if has ``M203Fast.linesF || has ``M166Rows.rowFirst then return "following the lines"
  if has ``M150Sparse.thinLines then return "lines without zeros"
  if has ``M203Fast.guardRowsF || has ``M166Rows.thinRows then return "rows of the request"
  return "the whole"

/-- The check alone, as a part of the command, in microseconds and heartbeats. Then **the kernel checks every constant again** that the command added, with nothing of `Meta` between: by what it is for, and together. -/
def parts (put : Out) (x : Asked) (runs : Nat) (checks : List (String × M159Confirm.Check) := checks) : CommandElabM Unit := do
  let stx ← parse (text (withZeros x.D))
  for run in [0:runs + 1] do
    for (way, how) in turned checks run do
      let s ← get
      let at_ ← IO.mkRef #[]
      withScope (fun s => { s with opts := Elab.async.set s.opts false }) <| liftTermElabM do
        discard <| runWith `parts how ⟨stx[1]⟩ (some ⟨stx[2][1]⟩) `t (fun _ => do at_.modify (·.push (← IO.monoNanosNow, ← IO.getNumHeartbeats))) M176Written.elabEvidence
      let after := (← get).env
      set s
      let #[_, evidence, checked, rest] ← at_.get | throwError "{x.name}: other parts"
      let news := after.constants.map₂.foldl (fun out n c => if s.env.contains n then out else out.push c) (#[] : Array ConstantInfo)
      let mut spent : Std.HashMap String Nat := {}
      for c in news do
        let name := `M203Runs.again
        let decl ← match c with
          | .thmInfo t => pure (Declaration.thmDecl { t with name })
          | .defnInfo d => pure (.defnDecl { d with name })
          | _ => throwError "{x.name}: another kind of constant, {c.name}"
        let start ← IO.monoNanosNow
        match ← M132Fresh.checkHere after 0 100000 decl none with
        | .ok _ => pure ()
        | .error _ => throwError "{x.name}: {c.name} isn't accepted again"
        let ns := (← IO.monoNanosNow) - start
        for key in [purpose c, "all"] do spent := spent.insert key (spent.getD key 0 + ns)
      if run > 0 then
        put "check" way (run - 1) ((checked.1 - evidence.1) / 1000)
        put "check, heartbeats" way (run - 1) (checked.2 - evidence.2)
        put "rest" way (run - 1) ((rest.1 - checked.1) / 1000)
        put "constants" way (run - 1) news.size
        for (key, ns) in spent.toList do put s!"again, {key}" way (run - 1) (ns / 1000)

elab "#m203_measured" : command => do
  let mode := (← IO.getEnv "M203_MODE").getD "none"
  if mode == "none" then return
  let xs ← (← IO.FS.lines (← env "M203_FILE")).mapM fun s => ofExcept (Asked.read s)
  if mode == "memory" then
    let (name, way) := (← env "M203_NAME", ← env "M203_WAY")
    for x in xs do if x.name == name then
      withScope (fun s => { s with opts := unlimited s.opts }) do declare x
      if let some (_, cmd) := commands.find? (·.1 == way) then
        unless (← command cmd (← parse s!"{cmd} asked.ans by {withZeros x.D} as t")).1.statement.isSome do throwError "{x.name}: refused"
    return
  let runs := (← env "M203_RUNS").toNat!
  let h ← IO.FS.Handle.mk (← env "M203_OUT") .write
  -- `now` and `one` have the same check, so a run that names no ways leaves `now` out.
  let ways := ((← IO.getEnv "M203_WAYS").getD "today,again,split,one,pieces").splitOn ","
  let commands := commands.filter fun c => ways.contains c.1
  let checks := checks.filter fun c => ways.contains c.1
  let three := commands.filter fun c => c.1 != "again" && c.1 != "split"
  for x in xs do
    let s ← get
    withScope (fun s => { s with opts := unlimited s.opts }) do declare x
    let put := out h x
    match mode with
    | "whole" => rounds put x "whole" x.D true runs commands
    | "wrong" =>
      rounds put x "line 0 wrong" (raised 0 x.D) false runs three
      rounds put x "last line wrong" (raised (x.D.lines.length - 1) x.D) false runs three
    | "parse" => parsing put x runs
    | "parts" => parts put x runs checks
    | "limits" => for (way, cmd) in commands.filter (·.1 != "again") do
        let (said, us) ← command cmd (← parse s!"{cmd} asked.ans by {withZeros x.D} as t")
        h.putStrLn s!"{x.name}\t{x.D.lines.length}\t{way}\t{us}\t{answer said}"
        h.flush
    | _ => throwError "no such mode: {mode}"
    set s
    h.flush

end M203Runs

open M203Runs
#m203_measured
