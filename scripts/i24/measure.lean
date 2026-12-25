import Cleap.Tests.I24Registration
import Cleap.Tests.GeneratedTrace

/-!
Step I24 (doc/TASK-LEAN-AFTER-451.md): where the time of a proof's registration goes. Run by `scripts/i24/measure.py`,
one process for each case, or by hand after `lake build` and `lake test`:

    I24_CASE="share 8" I24_WARM=3 lake lean scripts/i24/measure.lean

The case is a family and its size. The families `right`, `full` and `share` are those of `scripts/rep2/measure.lean`;
`numeral k` is the control, a number query for `#logic_graph`: `let c := 0 <|> 1; let z := failed;
(c ≤ 0 &> k) <|> (1 ≤ c &> z)`, the shape of `Cleap.Bridge.G12Undef.branch`.

Each line is `kind phase value`, `kind` being `cold` (the first run in the process), `warm` (a repeat) or `size`.
Times are in nanoseconds. What the phases are, and which of them overlap, is said where they are measured.
-/

open Lean Meta Elab Command
open Cleap.Trace Cleap.Tests.TraceCount Cleap.Tests.GeneratedTrace
open Cleap.Tests.I24Registration
open Cleap.Meta
open Cleap.Meta.Atomic (atomically dryRun)

namespace Cleap.I24.Measure

/-! ## The families, as in `scripts/rep2/measure.lean` -/

def bit (k : Nat) : String := if k % 2 == 0 then "false" else "true"

def right : Nat → Nat → String × String
  | 0, i => (bit i, s!"(.lit {bit i})")
  | k + 1, i => let (q, t) := right k (i + 1); (s!"({bit i} <|> {q})", s!"(.choice {i + 1} (.lit {bit i}) {t})")

/-- Sites from `i` on, and the next free one. -/
def full : Nat → Nat → String × String × Nat
  | 0, i => (bit i, s!"(.lit {bit i})", i)
  | k + 1, i =>
    let (q, t, j) := full k (i + 1)
    let (q', t', l) := full k j
    (s!"({q} <|> {q'})", s!"(.choice {i} {t} {t'})", l)

def share (k : Nat) : String × String := Id.run do
  let mut q := "let x1 := (false <|> true); "
  let mut t := "(.choice 1 (.lit false) (.lit true))"
  let mut close := ""
  for i in [2:k + 1] do
    q := q ++ s!"let x{i} := (x{i - 1} <|> x{i - 1}); "
    t := s!"{t} (.letS (.choice {i} (.var .here) (.var .here))"
    close := close ++ ")"
  return (q ++ s!"x{k}", s!".letS {t} (.var .here){close}")

def numeral (k : Nat) : String :=
  let number := k.fold (fun _ _ s => s!"(Cleap.Std.N.succ {s})") "Cleap.Std.N.zero"
  s!"let c : Cleap.Std.N := Cleap.Std.N.zero <|> Cleap.Std.N.succ Cleap.Std.N.zero; let z : Cleap.Std.N := failed\n  \
    (atom!(c ≤ 0) &> {number}) <|> (atom!(1 ≤ c) &> z)"

/-! ## Sizes -/

/-- Nodes of `e` as a tree. A subterm that occurs twice counts twice, and is visited once: the table has every
distinct subterm. (The function of the same name in `scripts/rep2/measure.lean` leaves an application, a binder and a
projection before they are entered, so its count of distinct subterms is only that of the leaves.) -/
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

def emit (kind phase : String) (value : Nat) : IO Unit := IO.println s!"{kind} {phase} {value}"

/-- The size of a term as a tree, and the number of its distinct subterms. -/
def sizes (what : String) (e : Expr) : IO Unit := do
  let (tree, seen) := (treeSize e).run {}
  emit "size" s!"{what}.tree" tree
  emit "size" s!"{what}.distinct" seen.size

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
part. The parts don't overlap. What it leaves is compared with what the command leaves at the end of `bits`. -/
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

/-- The names below `q` in the environment, without `q`. -/
def namesBelow (q : Name) : CommandElabM (Array String) := do
  let names := (← getEnv).constants.map₂.foldl (init := #[]) fun acc n _ =>
    if q.isPrefixOf n && n != q then acc.push (n.replacePrefix q .anonymous).toString else acc
  return names.qsort (· < ·)

/-- The parts of `@[logic] def`, one after the other, from an environment where the command hasn't run: its front, then
the rest on a definition named `copy` that has the skeleton's body. Also the names that this leaves below `copy`. -/
def commandPhases (q : Name) (stx : Syntax) : CommandElabM (Array (String × Nat) × Array String) := do
  let front ← frontTime q stx
  let some (.defnInfo d) := (← getEnv).find? (skelRoot ++ q) | throwError "{q} has no skeleton"
  liftCoreM <| addDecl (.defnDecl { d with name := `copy })
  let phases ← liftPhases `copy
  return (#[("lift.front", front)] ++ phases, ← namesBelow `copy)

/-! ## A registration, phase by phase -/

/-- The kernel's own work on a theorem, without Lean's bookkeeping: `Environment.addDeclCore`. -/
def kernelTime (n : Name) (ty val : Expr) : CommandElabM Nat := do
  let env ← getEnv
  let d := Declaration.thmDecl { name := n, levelParams := [], type := ty, value := val }
  let start ← IO.monoNanosNow
  match env.addDeclCore 0 0 d none with
  | .ok _ => return (← IO.monoNanosNow) - start
  | .error e => throwError "the kernel refuses {n}: {e.toMessageData (← getOptions)}"

/-- Both orders on one theorem, each undone, and the kernel's part alone. `add` holds the kernel's part. -/
def registrations (kind label : String) (n : Name) (ty val : Expr) : CommandElabM Unit := do
  for (tag, order) in [("meta-first", Order.metaFirst), ("kernel-first", .kernelFirst)] do
    let (t, all) ← dryRun <| timed <| liftTermElabM (register order (n ++ `again) ty val)
    emit kind s!"{label}.{tag}.all" all
    emit kind s!"{label}.{tag}.prepare" t.prepare
    emit kind s!"{label}.{tag}.meta-check" t.metaCheck
    emit kind s!"{label}.{tag}.meta-statement" t.metaStatement
    emit kind s!"{label}.{tag}.add" t.add
    emit kind s!"{label}.{tag}.record" t.record
  emit kind s!"{label}.kernel" (← kernelTime (n ++ `again) ty val)

/-! ## `#logic_follows`, phase by phase -/

open Cleap.Bridge.REP2Follows in
/-- The parts of `runFollows` before the registration: the request read; the two sides compared by the kernel, and the
proof written; the statement written. -/
def followsPhases (kind : String) (q : Name) (term : Term) : CommandElabM (Expr × Expr) := do
  let (c, read) ← timed <| liftTermElabM (readRequest q term)
  emit kind "follows.read" read
  let (pf?, compare) ← timed <| liftTermElabM c.prove?
  emit kind "follows.compare" compare
  let some pf := pf? | throwError "no proof"
  let (stmt, state) ← timed <| liftTermElabM <|
    withLocalDeclD `n (mkConst ``Nat) fun n => mkForallFVars #[n] (c.claim n)
  emit kind "follows.statement" state
  return (stmt, pf)

/-! ## One case -/

def theoremOf (n : Name) : CommandElabM (Expr × Expr) := do
  let some (.thmInfo t) := (← getEnv).find? n | throwError "{n} is no theorem"
  return (t.type, t.value)

/-- A family of bits: the command `@[logic] def`, then `#logic_follows`. -/
def bits (kinds : List String) (q term : String) : CommandElabM Unit := do
  let define ← parse s!"@[logic] def q : Bool := {q}"
  let mut left := #[]
  for kind in kinds do
    let (phases, names) ← dryRun (commandPhases `q define)
    for (phase, time) in phases do emit kind phase time
    left := names
  for kind in kinds do emit kind "lift.command" (← dryRun (run define))
  discard <| run define
  unless left == (← namesBelow `q) do throwError "the timed lift leaves {left}, and the command {← namesBelow `q}"
  discard <| run (← parse s!"def term : Tm [] .bit := {term}")
  let follows ← parse "#logic_follows q against term as follows"
  for kind in kinds do emit kind "follows.command" (← dryRun (run follows))
  discard <| run follows
  let (ty, val) ← theoremOf `q.follows
  for kind in kinds do
    let (stmt, pf) ← followsPhases kind `q (mkIdent `term)
    unless stmt == ty && pf == val do throwError "the timed copy writes another theorem than the command"
    registrations kind "follows" `q.follows ty val
  let some (.defnInfo d) := (← getEnv).find? `q.L | throwError "no q.L"
  sizes "program" d.value
  sizes "statement" ty
  sizes "proof" val
  for c in [`mono, `good, `typed, `alts, `legal, `keys] do
    let n := if (← getEnv).contains (`q.L ++ c) then `q.L ++ c else `q ++ c
    sizes s!"evidence.{c}" (← theoremOf n).2

/-- The control: `@[logic] def`, then `#logic_graph`, and the registration of its largest theorem. -/
def control (kinds : List String) (q : String) : CommandElabM Unit := do
  let define ← parse s!"@[logic] def q : Cleap.Std.N := {q}"
  for kind in kinds do emit kind "lift.command" (← dryRun (run define))
  discard <| run define
  let graph ← parse "#logic_graph q"
  for kind in kinds do emit kind "graph.command" (← dryRun (run graph))
  discard <| run graph
  let (ty, val) ← theoremOf `q.graph_iff
  for kind in kinds do registrations kind "graph" `q.graph_iff ty val
  sizes "statement" ty
  sizes "proof" val

run_cmd do
  -- How a match is compiled, and so what the generators write, depends on this option of `lakefile.toml`.
  unless (← getOptions).getBool `backward.match.sparseCases true == false do
    throwError "the project's options are missing: run this file by `lake lean`, which applies them, not by `lake env lean`"
  let some case ← IO.getEnv "I24_CASE" | throwError "set I24_CASE to a family and a size, such as \"share 8\""
  let warm := ((← IO.getEnv "I24_WARM").bind String.toNat?).getD 3
  let kinds := "cold" :: List.replicate warm "warm"
  withScope (fun sc => { sc with currNamespace := .anonymous }) do
    match case.splitOn " " with
    | [family, k] =>
      let some k := k.toNat? | throwError "{case}: no size"
      match family with
      | "right" => let (q, t) := right k 0; bits kinds q t
      | "full" => let (q, t, _) := full k 1; bits kinds q t
      | "share" => let (q, t) := share k; bits kinds q t
      | "numeral" => control kinds (numeral k)
      | _ => throwError "{case}: no such family"
    | _ => throwError "{case}: a family and a size"

end Cleap.I24.Measure
