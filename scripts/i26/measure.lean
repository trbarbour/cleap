import Cleap.Tests.GeneratedTrace
import Cleap.Tests.REP2Follows
import Cleap.Bridge.I26Emit

/-!
Step I26 (doc/TASK-LEAN-AFTER-476.md): the cost of `q.ctx_flat` by production's proof and by the trial's. Run by
`scripts/i26/measure.py`, one process for each case, or by hand after `lake build` and `lake test`:

    I26_CASE="full 5" I26_WARM=2 lake env lean scripts/i26/measure.lean

The families are those of `scripts/i24/measure.lean`. Each line is `kind phase value`: `cold` (the first run in the process), `warm`
(a repeat) or `size`. Times are in nanoseconds. Every run lifts the query anew, because Lean keeps a splitter that it has derived, and
is undone. The routes take turns, and the first one changes from run to run.
-/

open Lean Meta Elab Command
open Cleap.Trace Cleap.Tests.TraceCount Cleap.Tests.GeneratedTrace
open Cleap.Meta.Atomic (dryRun)
open Cleap.Bridge.I26Flat Cleap.Bridge.I26Emit

namespace Cleap.I26.Measure

/-! ## The families, as in `scripts/i24/measure.lean` -/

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

/-! ## Tools -/

def timed {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] {α : Type} (x : m α) : m (α × Nat) := do
  let start ← IO.monoNanosNow
  let a ← x
  return (a, (← IO.monoNanosNow) - start)

/-- Nodes of `e` as a tree; the table has every distinct subterm. -/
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

def sizes (what : String) (e : Expr) : IO Unit := do
  let (tree, seen) := (treeSize e).run {}
  emit "size" s!"{what}.tree" tree
  emit "size" s!"{what}.distinct" seen.size

def parse (src : String) : CommandElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `command src with
  | .ok s => return s
  | .error e => throwError "{e}\n{src}"

/-- Elaborates a command and stops at its first error. The parser's time isn't counted. -/
def run (stx : Syntax) (typing : Bool := true) : CommandElabM Nat := do
  let before ← modifyGet fun s => (s.messages, { s with messages := {} })
  let ((), time) ← timed <| withReader ({ · with suppressElabErrors := false }) <|
    withScope (fun sc => { sc with opts := Cleap.Meta.cleap.typing.set sc.opts typing }) (elabCommand stx)
  let now ← modifyGet fun s => (s.messages, { s with messages := before })
  for m in now.toList do
    if m.severity == .error then throwError "{← m.data.toString}"
  return time

def valueOf (n : Name) : CommandElabM TheoremVal := do
  let some (.thmInfo t) := (← getEnv).find? n | throwError "{n} is no theorem"
  return t

/-- The kernel's own work on a theorem, without Lean's bookkeeping. -/
def kernelTime (t : TheoremVal) : CommandElabM Nat := do
  let env ← getEnv
  let d := Declaration.thmDecl { t with name := t.name ++ `again }
  let start ← IO.monoNanosNow
  match env.addDeclCore 0 0 d none with
  | .ok _ => return (← IO.monoNanosNow) - start
  | .error _ => throwError "the kernel refuses {t.name}"

def label : Route → String
  | .cases => "cases" | .sites => "sites" | .values => "values"

/-- The size of `q.ctx_flat`'s proof, and of all that is in the environment below `q.ctx` and `q.ctxR`: with production's proof, the
splitter and the equations of the match. -/
def proofSizes (l : String) : CommandElabM Unit := do
  sizes s!"{l}.proof" (← valueOf `q.ctx_flat).value
  let size (e : Expr) : Nat := ((treeSize e).run' {}).run
  let below (c : Name) : Bool := let c := (privateToUserName? c).getD c; (`q.ctxR).isPrefixOf c || (`q.ctx).isPrefixOf c
  let (n, tree) := (← getEnv).constants.map₂.foldl (init := (0, 0)) fun (n, tree) c info =>
    if below c then (n + 1, tree + size info.type + ((Cleap.Meta.valueOrProof? info).map size).getD 0) else (n, tree)
  emit "size" s!"{l}.context-constants" n
  emit "size" s!"{l}.context-constants.tree" tree

/-! ## One run of a route -/

/-- From an environment without the query: the query lifted without typing, the typing phase by `route`, and `#logic_follows`. Lean's
limit on work is the default one, as for a user, so production's attempt can fail (`proved` is then 0). `flat.kernel` is the kernel's
check of `q.ctx_flat` once more, and `flat.meta-check` what `Meta.check` would take on it, which neither route calls. Neither is part of
the other times. -/
def oneRun (kind : String) (route : Route) (define follows : Syntax) : CommandElabM Unit := dryRun do
  let l := label route
  let start ← run define (typing := false)
  let (parts, all) ← timed (emitTypingBy route `q.L)
  emit kind s!"{l}.other-phases" start
  emit kind s!"{l}.typed" parts.typed
  emit kind s!"{l}.flat" parts.flat
  emit kind s!"{l}.conserving-and-records" parts.rest
  emit kind s!"{l}.sum" (start + all)
  emit "size" s!"{l}.proved" (if parts.notFlat.isNone then 1 else 0)
  if parts.notFlat.isNone then
    let t ← valueOf `q.ctx_flat
    emit kind s!"{l}.flat.kernel" (← kernelTime t)
    let ((), check) ← timed <| liftTermElabM <| withOptions (maxHeartbeats.set · 0) (Meta.check t.value)
    emit kind s!"{l}.flat.meta-check" check
    unless route == .cases do proofSizes l
  emit kind s!"{l}.follows" (← run follows)

def unlimited {α : Type} (x : CommandElabM α) : CommandElabM α :=
  withScope (fun sc => { sc with opts := maxHeartbeats.set sc.opts 0 }) x

/-- Production's proof without a limit; and, from the same start, its splitter alone and then the proof that finds it there. The splitter
comes with the equations of the match, of which the proof may need fewer, so the two can add up to more than the first. The definition
is lifted without a limit too: Lean derives a splitter under the options that the match was declared with. -/
def withoutLimit (kind : String) (define : Syntax) : CommandElabM Unit := do
  dryRun do
    discard <| unlimited (run define (typing := false))
    let (why, time) ← timed (unlimited (emitFlat .cases `q))
    if let some why := why then throwError why
    emit kind "cases.flat.unlimited" time
    emit kind "cases.flat.unlimited.kernel" (← kernelTime (← valueOf `q.ctx_flat))
    proofSizes "cases"
  dryRun do
    discard <| unlimited (run define (typing := false))
    let some m ← liftTermElabM do
        let .value v := Cleap.Meta.bodyOf (← getEnv) `q.ctxR | return none
        siteMatch? v | throwError "no match"
    let (_, time) ← timed <| unlimited <| liftTermElabM (Match.getEquationsFor m.matcherName)
    emit kind "cases.flat.unlimited.splitter" time
    let (why, rest) ← timed (unlimited (emitFlat .cases `q))
    if let some why := why then throwError why
    emit kind "cases.flat.unlimited.with-splitter" rest

/-- The parts of the trial's proof before its declaration. -/
def trialParts (kind : String) (define : Syntax) : CommandElabM Unit := dryRun do
  discard <| run define (typing := false)
  liftTermElabM do
    let (t, read) ← timed (readTable `q.ctxR)
    let ((), test) ← timed t.require
    let (_, write) ← timed (proofBySites `q.ctxR t)
    emit kind "sites.flat.read" read
    emit kind "sites.flat.test" test
    emit kind "sites.flat.write" write

run_cmd do
  let some case ← IO.getEnv "I26_CASE" | throwError "set I26_CASE to a family and a size, such as \"full 5\""
  let warm := ((← IO.getEnv "I26_WARM").bind String.toNat?).getD 2
  let [family, k] := case.splitOn " " | throwError "{case}: a family and a size"
  let some k := k.toNat? | throwError "{case}: no size"
  let (q, term) ← match family with
    | "right" => pure (right k 0)
    | "full" => let (q, t, _) := full k 1; pure (q, t)
    | "share" => pure (share k)
    | _ => throwError "{case}: no such family"
  withScope (fun sc => { sc with currNamespace := .anonymous }) do
    let define ← parse s!"@[logic] def q : Bool := {q}"
    discard <| run (← parse s!"def term : Tm [] .bit := {term}")
    let follows ← parse "#logic_follows q against term as follows"
    for i in [:warm + 1] do
      let kind := if i == 0 then "cold" else "warm"
      let routes := [Route.cases, .sites, .values]
      for r in routes.drop (i % 3) ++ routes.take (i % 3) do oneRun kind r define follows
      if i == 0 then withoutLimit kind define
      trialParts kind define
      emit kind "production.command" (← dryRun (run define))

end Cleap.I26.Measure
