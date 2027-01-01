
/-!
# Step M215: the mixed check against the one before, at its switch and at the limits

`run.sh` puts this after step M207's `Depth.lean`. `PROTOCOL.md` says what is measured. `M215_MODE` is `command`, `check`, `wrong`, `switch`, `beats` or `days`.
-/

namespace M215Runs

open M176Runs M207Runs

def commands : List (String × String) := [("before", "#m203_one"), ("now", "#logic_neg_confirm"), ("before, again", "#m203_one"), ("now, again", "#logic_neg_confirm")]
def checks : List (String × Name) := [("before", ``M203Fast.okFast), ("now", ``M206Lazy.okMixed), ("before, again", ``M203Fast.okFast), ("now, again", ``M206Lazy.okMixed)]

/-- A Williams square: each of the four once in each place, and once right after each other one. -/
def square : List (List Nat) := [[0, 1, 3, 2], [1, 2, 0, 3], [2, 3, 1, 0], [3, 0, 2, 1]]
def order {α : Type} (xs : List α) (run : Nat) : List α := (square[run % 4]!).filterMap (xs[·]?)

/-- One command, in microseconds, and what it says only if that is asked for. The state is put back. -/
def quick (cmd : String) (stx : Syntax) (full : Bool) : CommandElabM (Option Said × Option Expr × Nat) := do
  if full then
    let (said, us) ← command cmd stx
    return (some said, said.statement, us)
  let s ← get
  let (_, us) ← timed <| withScope (fun s => { s with opts := Elab.async.set s.opts false }) do elabCommand stx
  let st := ((← getEnv).find? `asked.t).map (·.type)
  set s
  return (none, st, us)

/-- Round 0 isn't counted. -/
def inTurns (put : String → String → Nat → Nat → IO Unit) (x : Asked) (what : String) (D : Derivation) (good : Bool) (runs : Nat) : CommandElabM Unit := do
  let mut first? : Option Said := none
  for run in [0:runs + 1] do
    for (way, cmd) in order commands run do
      let (said?, statement, us) ← quick cmd (← parse s!"{cmd} asked.ans by {withZeros D} as t") (run == 0 || run == runs)
      unless statement.isSome == good do throwError "{x.name}, {what}, {way}: not as expected"
      match first?, said? with
      | none, some said => first? := some said
      | some first, some said => unless first == said do throwError "{x.name}, {what}, {way}: {said.messages}\nand not\n{first.messages}"
      | _, none => unless first?.bind (·.statement) == statement do throwError "{x.name}, {what}, {way}: another statement"
      put what way run us

/-- Whether the kernel accepts `b = true` with this limit in heartbeats, 0 for none, and the microseconds. -/
def kernel (b : Expr) (beats : Nat := 0) : MetaM (Bool × Nat) := do
  let decl := .thmDecl { name := `M215Runs.at_, levelParams := [], type := ← mkEq b (mkConst ``Bool.true), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) }
  M128Verdict.countAnew
  let start ← IO.monoNanosNow
  let ok := (← M132Fresh.checkHere (← getEnv) beats.toUSize defaultMaxRecDepth.toUSize decl none) matches .ok _
  return (ok, ((← IO.monoNanosNow) - start) / 1000)

def stated (f : Name) : MetaM Expr := do
  mkAppM f #[mkConst ``input, mkConst `asked.body, ← mkAppOptM ``Cleap.Source.Val.bot #[some (mkConst ``Ty.nat)], ← mkAppM ``M19Cert.Evidence.guards #[mkConst `asked.D]]

/-- The objects that the kernel makes. -/
def objects (b : Expr) : MetaM Nat := do
  let start ← IO.getNumHeartbeats
  discard <| kernel b
  return (← IO.getNumHeartbeats) - start

def kernelTurns (put : String → String → Nat → Nat → IO Unit) (x : Asked) (what : String) (good : Bool) (runs : Nat) : MetaM Unit := do
  let all ← checks.mapM fun (way, f) => return (way, ← stated f)
  for (way, b) in all.take 2 do put s!"{what}, objects" way 0 (← objects b)
  for run in [0:runs + 1] do
    for (way, b) in order all run do
      let (ok, us) ← kernel b
      unless ok == good do throwError "{x.name}, {what}, {way}: not as expected"
      put what way run us

/-- The least limit at which the kernel accepts, to a thousandth. -/
partial def needed (b : Expr) : MetaM Nat := do
  let ok (limit : Nat) : MetaM Bool := return (← kernel b limit).1
  let rec up (limit : Nat) : MetaM Nat := do if ← ok limit then return limit else up (2 * limit)
  let rec between (no yes : Nat) : MetaM Nat := do
    if 1000 * (yes - no) ≤ yes then return yes
    let m := (no + yes) / 2
    if ← ok m then between no m else between m yes
  let limit ← up 1000
  between (limit / 2) limit

/-- `lines` lines, of which line `i` repeats row `7 * i`, and the last one says `1 ≤ 0`. -/
def switch (rows lines : Nat) : Asked :=
  let all := rowsTo 2 (rows - 1)
  let line (i : Nat) : Line := if i + 1 = lines then ⟨.sum [(1, .row (rows - 1))], bad 2⟩ else let k := 7 * i % (rows - 1); ⟨.sum [(1, .row k)], all[k]!⟩
  ⟨s!"{rows} rows, {lines} lines", 2, all, ⟨(List.range lines).map line, .line (lines - 1)⟩⟩

elab "#m215_measured" : command => do
  let mode := (← IO.getEnv "M215_MODE").getD ""
  if mode == "" then return
  let runs := (← env "M215_RUNS").toNat!
  let h ← IO.FS.Handle.mk (← env "M215_OUT") .write
  let xs ← match ← IO.getEnv "M215_FILE" with
    | some file => (← IO.FS.lines file).toList.mapM fun s => ofExcept (Asked.read s)
    | none => pure ([20, 200, 1000].flatMap fun rows => [15, 16, 17, 18, 20, 32].map (switch rows))
  for x in xs do
    let put (what way : String) (run us : Nat) : IO Unit := h.putStrLn s!"{x.name}\t{x.D.lines.length}\t{what}\t{way}\t{run}\t{us}"
    match mode with
    | "command" =>
      let s ← get
      withScope (fun s => { s with opts := unlimited s.opts }) do declare x
      if x.name == "bakery-300" then inTurns put x "right" x.D true runs else inTurns put x "last line wrong" (raised (x.D.lines.length - 1) x.D) false runs
      set s
    | "check" => prepared x do kernelTurns put x "right" true runs
    -- Added after the first runs, for the one request that they left open.
    | "wrong" => prepared { x with D := raised (x.D.lines.length - 1) x.D } do kernelTurns put x "last line wrong" false runs
    | "switch" =>
      if x.D.lines.length == 20 then for i in [14, 15, 16, 17] do prepared { x with D := raised i x.D } do kernelTurns put x s!"line {i} wrong" false runs
      else prepared x do kernelTurns put x "right" true runs
    | "beats" => prepared x do for (way, f) in checks do put "least limit" way 0 (← needed (← stated f))
    | "days" => prepared x do for (way, f) in checks.take 2 do put "at 200 thousand" way 0 (if (← kernel (← stated f) 200000000).1 then 1 else 0)
    | _ => throwError "no such mode: {mode}"
    h.flush

end M215Runs

open M215Runs
#m215_measured
