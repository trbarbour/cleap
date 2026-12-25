import Cleap.Tests.Sharing
import Cleap.Tests.I24Registration
import Cleap.Tests.I25Walk

/-!
Step I25 (doc/TASK-LEAN-AFTER-476.md): the six evidence proofs with and without a lemma for each binding. Run by
`scripts/i25/measure.py`, one process for each case, or by hand after `lake build` and `lake test`:

    I25_CASE="share 8" I25_ARM=trial lake lean scripts/i25/measure.lean

The arm is `production` (the generators as they are), `counted` (the same walk, copied and counted) or `trial`. The
families are those of step I24, and `call k`, which is `share k` over a call: typing, the number of alternatives and
legality are refused for it, by production too. Each line is `phase value`: a time in nanoseconds, a size, a count, or KiB of memory.
Each process runs the command first, and reads its peak memory before anything else is done.
-/

open Lean Meta Elab Command
open Cleap.Tests.I24Registration
open Cleap.Meta
open Cleap.Meta.Atomic (atomically dryRun)

namespace Cleap.I25.Measure

/-! ## The families, as in `scripts/i24/measure.lean` -/

def bit (k : Nat) : String := if k % 2 == 0 then "false" else "true"

def right : Nat → Nat → String
  | 0, i => bit i
  | k + 1, i => s!"({bit i} <|> {right k (i + 1)})"

/-- A complete tree, its sites numbered from `i` on, and the next free number. -/
def full : Nat → Nat → String × Nat
  | 0, i => (bit i, i)
  | k + 1, i =>
    let (q, j) := full k (i + 1)
    let (q', l) := full k j
    (s!"({q} <|> {q'})", l)

/-- `k` nested shared bindings, of which the first is `first`. -/
def share (k : Nat) (first : String := "(false <|> true)") : String :=
  (List.range (k - 1)).foldl (init := s!"let x1 := {first}; ") (fun q i => q ++ s!"let x{i + 2} := (x{i + 1} <|> x{i + 1}); ")
    ++ s!"x{k}"

/-! ## Sizes -/

/-- Nodes of `e` as a tree. A subterm that occurs twice counts twice, and is visited once: the table has every
distinct subterm. -/
partial def treeSize (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
  if let some n := (← get)[e]? then return n
  let n ← match e with
    | .app f a => pure ((← treeSize f) + (← treeSize a) + 1)
    | .lam _ t b _ | .forallE _ t b _ => pure ((← treeSize t) + (← treeSize b) + 1)
    | .letE _ t v b _ => pure ((← treeSize t) + (← treeSize v) + (← treeSize b) + 1)
    | .mdata _ e => treeSize e
    | .proj _ _ e => pure ((← treeSize e) + 1)
    | _ => pure 1
  modify (·.insert e n)
  return n

def emit (phase : String) (value : Nat) : IO Unit := IO.println s!"{phase} {value}"

/-- The size of a term as a tree, and the number of its distinct subterms. -/
def sizes (what : String) (e : Expr) : IO Unit := do
  let (tree, seen) := (treeSize e).run {}
  emit s!"{what}.tree" tree
  emit s!"{what}.distinct" seen.size

/-! ## Running commands -/

def parse (src : String) : CommandElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `command src with
  | .ok s => return s
  | .error e => throwError "{e}\n{src}"

/-- Elaborates a command and stops at its first error. The parser's time isn't counted. -/
def run (stx : Syntax) : CommandElabM Nat := do
  let before ← modifyGet fun s => (s.messages, { s with messages := {} })
  let ((), time) ← timed (withReader ({ · with suppressElabErrors := false }) (elabCommand stx))
  let now ← modifyGet fun s => (s.messages, { s with messages := before })
  for m in now.toList do
    if m.severity == .error then throwError "{← m.data.toString}"
  return time

/-! ## The lift, phase by phase -/

/-- The part of `@[logic] def` before the lift: the source elaborated, and its skeleton declared and recorded. Measured
by the real command, which lifts nothing where the skeleton is recorded as lifted already. -/
def frontTime (q : Name) (stx : Syntax) : CommandElabM Nat := do
  let skel := skelRoot ++ q
  modifyEnv fun env => liftedFunExt.addEntry env
    (skel, { source := skel, lift := q ++ `L, supply := true, groupArity := 0 })
  run stx

/-- **The rest of `@[logic] def`**: a copy of `Cleap.Meta.liftGroup` for one query without a match, with a clock on each
part. The parts don't overlap. From `scripts/i24/measure.lean`, which checks that it leaves what the command leaves. -/
def liftPhases (src : Name) : CommandElabM (Array (String × Nat)) := do
  let ((entries, st), write) ← timed <| liftTermElabM <| (liftGroupM src).run { markCalls := true }
  unless st.mainGroup?.isNone && st.siteGroups.isEmpty do throwError "{src}: only a query without a match is timed"
  let ((), declare) ← timed <| atomically <| atRoot do
    for c in st.out do
      unless (marksIn c).isEmpty do discard <| placeCalls st c
      elabCommand (unmark c)
  let origin : CtxOrigin := match st.noCtx? with | some why => .declined why | none => .generated
  let ((), record) ← timed do
    for e in entries do modifyEnv fun env => liftedFunExt.addEntry env e
    for (d, r) in st.originRecords do modifyEnv fun env => binderOriginExt.insert env d r
    for e in entries do modifyEnv fun env => ctxOriginExt.addEntry env (e.2.lift.getPrefix, origin)
    let reading := readingOf (← getEnv) st.generated
    for e in entries do modifyEnv fun env => readingExt.addEntry env (e.2.lift.getPrefix, reading)
    recordGenerated st.generated
  let lifts := entries.map (·.2.lift)
  let l := lifts[0]!
  let ((), mono) ← timed (emitEvidence #[] l lifts)
  let ((), good) ← timed (emitGoodness #[] l lifts)
  let ((), typed) ← timed (emitTyping l)
  let ((), alts) ← timed (emitAlts l)
  let ((), legal) ← timed (emitLegality #[] l lifts)
  let ((), keys) ← timed (emitKeys #[] l lifts)
  return #[("lift.write", write), ("lift.declare", declare), ("lift.record", record), ("lift.mono", mono),
    ("lift.good", good), ("lift.typed", typed), ("lift.alts", alts), ("lift.legal", legal), ("lift.keys", keys)]

/-- The kernel's own work on a theorem, without Lean's bookkeeping: `Environment.addDeclCore`. -/
def kernelTime (n : Name) (ty val : Expr) : CommandElabM Nat := do
  let env ← getEnv
  let d := Declaration.thmDecl { name := n, levelParams := [], type := ty, value := val }
  let start ← IO.monoNanosNow
  match env.addDeclCore 0 0 d none with
  | .ok _ => return (← IO.monoNanosNow) - start
  | .error e => throwError "the kernel refuses {n}: {e.toMessageData (← getOptions)}"

/-! ## One case -/

/-- The most memory that this process has had, in KiB. -/
def peak : IO Nat := do
  for line in (← IO.FS.readFile "/proc/self/status").splitOn "\n" do
    if line.startsWith "VmHWM:" then return ((String.ofList (line.toList.filter Char.isDigit)).toNat?).getD 0
  return 0

def activate (arm : String) : CommandElabM Unit := do
  match arm with
  | "production" => pure ()
  | "counted" => activateScoped `Cleap.Tests.I25Walk.Counting
  | "trial" => activateScoped `Cleap.Tests.I25Walk.Binding
  | _ => throwError "{arm}: no such arm"

/-- Everything measured of the query `q := src`. -/
def measure (type src : String) : CommandElabM Unit := do
  let define ← parse s!"@[logic] def q : {type} := {src}"
  emit "memory.before" (← peak)
  emit "command" (← dryRun (run define))
  emit "memory.command" (← peak)
  Cleap.Tests.I25Walk.visitsRef.set {}
  Cleap.Tests.I25Walk.walksRef.set #[]
  let front ← frontTime `q define
  emit "lift.front" front
  let some (.defnInfo d) := (← getEnv).find? (skelRoot ++ `q) | throwError "q has no skeleton"
  liftCoreM <| addDecl (.defnDecl { d with name := `copy })
  for (phase, time) in ← liftPhases `copy do emit phase time
  for w in ← Cleap.Tests.I25Walk.walksRef.get do
    emit s!"walk.{w.proof}.time" w.time
    emit s!"walk.{w.proof}.goals" w.goals
    emit s!"walk.{w.proof}.closed" w.closed.toNat
    sizes s!"walk.{w.proof}.goal" w.goal
  let v ← Cleap.Tests.I25Walk.visitsRef.get
  emit "walk.lemmas" v.shared
  emit "walk.frames" v.framed
  emit "walk.reused" v.reused
  emit "walk.copied" v.copied
  emit "walk.returned" v.returned
  let some (.defnInfo d) := (← getEnv).find? `copy.L | throwError "no lift"
  sizes "program" d.value
  for c in [`mono, `good, `typed, `alts, `legal, `keys] do
    let n := if (← getEnv).contains (`copy.L ++ c) then `copy.L ++ c else `copy ++ c
    let some (.thmInfo t) := (← getEnv).find? n | emit s!"refused.{c}" 1; continue
    sizes s!"proof.{c}" t.value
    -- Without the limit on a command's work: on `share 12` production's proof of goodness exceeds it here.
    let unlimited (x : MetaM (Nat × Nat)) : MetaM (Nat × Nat) :=
      withTheReader Core.Context ({ · with maxHeartbeats := 0 }) x
    let (check, statement) ← liftTermElabM (unlimited (metaChecks (n ++ `again) t.type t.value))
    emit s!"meta.{c}" (check + statement)
    emit s!"kernel.{c}" (← kernelTime (n ++ `again) t.type t.value)

run_cmd do
  -- How a match is compiled, and so what the generators write, depends on this option of `lakefile.toml`.
  unless (← getOptions).getBool `backward.match.sparseCases true == false do
    throwError "the project's options are missing: run this file by `lake lean`, which applies them, not by `lake env lean`"
  let some case ← IO.getEnv "I25_CASE" | throwError "set I25_CASE to a family and a size, such as \"share 8\""
  let some arm ← IO.getEnv "I25_ARM" | throwError "set I25_ARM to production, counted or trial"
  let [family, k] := case.splitOn " " | throwError "{case}: a family and a size"
  let some k := k.toNat? | throwError "{case}: no size"
  let (type, src) ← match family with
    | "right" => pure ("Bool", right k 0)
    | "full" => pure ("Bool", (full k 1).1)
    | "share" => pure ("Bool", share k)
    | "call" => pure ("Cleap.Std.N", share k "Cleap.Tests.Sharing.coin")
    | _ => throwError "{case}: no such family"
  withScope (fun sc => { sc with currNamespace := .anonymous }) do
    activate arm
    measure type src

end Cleap.I25.Measure
