import Cleap.Bridge.NegFind
import Cleap.Bridge.M135Miss

/-!
# Cleap.Bridge.M144Stops: `#logic_neg_find` with both reasons when the table stops too (step M144, an experiment)

doc/TASK-LEAN-AFTER-1147.md M144; doc/reports/REPORT-M144.md. `#logic_neg_find` asks the table when its fast way has no answer. If the table then reaches one of Lean's limits, Lean's message takes the place of the reason. `#m144_find` is a private version of the command that keeps both. No other command uses it.

* `First`: **how the fast way ended**, as a value that is there before the table is asked: the command's own `Why`, the stage, and every limit of the search that was in the way (step M135's `Barrier`).
* `Stopped`: **where the table stopped**: the stage, the limit, and the cuts of its round if they had been read.
* `resource?`: the only errors that count as a stop are Lean's two limits, and in the kernel its three (`M128Verdict.Limit`). An interruption and every other error are thrown on.
* `Reply.text`: a pure function. **So the message needs none of the budget that has just run out.**

The parts are read in the order of `#logic_neg_find`, by the same functions. `watch` runs at the start of each stage. It does nothing in the command, and the tests use it to interrupt a stage, to use up its budget, or to fail in it.
-/

namespace Cleap.Bridge.M144Stops

open Lean Meta Elab
open Cleap.Bridge.NegFind (Why Found Direct Resource End Known Target)
open Cleap.Bridge.NegShow (Asked Claim Record from? normal)
open Cleap.Bridge.NegTableGen (readDepth showCmd operandNames)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M135Miss (Barrier)

/-! ## Stages and stops -/

/-- The parts of the work, in their order. The first three are the fast way, the others the table's. -/
inductive Stage where
  | request | search | check
  | settle | names | round | reply | seek | evidence | whole | confirm
  deriving DecidableEq, Repr

/-- What was going on, after "while". -/
def Stage.text : Stage → String
  | .request => "the request was read"
  | .search => "the search ran"
  | .check => "what the search found was checked"
  | .settle => "a proof was looked for that its inputs are defined"
  | .names => "the names of the unknowns were read"
  | .round => "its search round was read"
  | .reply => "its reply was read"
  | .seek => "a rule left out was looked for"
  | .evidence => "the parts of its reply were checked"
  | .whole => "its reply was read with the rules beside the table"
  | .confirm => "the kernel checked its reply"

/-- A limit of Lean's that stopped the table, with its value. -/
inductive Limit where
  /-- In thousands, as the option has it. -/
  | heartbeats (max : Nat)
  | depth (max : Nat)
  /-- The kernel stopped, and hasn't decided. -/
  | kernel (limit : M128Verdict.Limit)
  deriving DecidableEq, Repr

/-- **How the fast way ended.** -/
structure First where
  why : Why
  stage : Stage
  /-- The search's own limits that were in the way. -/
  barriers : List Barrier := []
  deriving DecidableEq

/-- **Where the table stopped.** The cuts are read by reduction, and the kernel hasn't checked them. -/
structure Stopped where
  stage : Stage
  limit : Limit
  cuts : Option (List KicsLean.Graph.CutEvent) := none

/-- **The reply**: one of `#logic_neg_find`, whose words it keeps, or both stops. -/
inductive Reply where
  | done (r : NegFind.Reply)
  | both (first : First) (table : Stopped)

/-! ## The message -/

def Barrier.text : Barrier → String
  | .divisor _ => "a divisor wasn't tried"
  | .rounds => "the number of rounds"
  | .steps => "the number of steps"
  | .facts => "the number of facts"
  | .archive => "the number of lines that are kept"
  | .table _ => "the length of the numbers in a table"
  | .sum _ => "the length of a sum in a round"
  | .final b => s!"the length of the last sum, about {b} bits"
  | .replay b => s!"the length of a sum in the search's own check, about {b} bits"
  | .error _ => "a derivation that the search refused itself"

def First.text (f : First) : String :=
  let what := match f.why, f.barriers.map Barrier.text |>.eraseDups with
    | .stopped _, bs@(_ :: _) => s!" ({"; ".intercalate bs})"
    | .spent _, _ => s!", while {f.stage.text}"
    | _, _ => ""
  f.why.text ++ what

def Limit.text : Limit → String
  | .heartbeats n => s!"Lean's heartbeat limit ({n})"
  | .depth n => s!"Lean's recursion depth limit ({n})"
  | .kernel l => s!"{l.text} of the kernel"

/-- What the user can do. The search's own limits have no option. -/
def Limit.remedy : Limit → Option String
  | .heartbeats _ | .kernel .heartbeats => some "`set_option maxHeartbeats <num>`"
  | .depth _ | .kernel .depth => some "`set_option maxRecDepth <num>`"
  | .kernel .memory => none

def Stopped.cutsText (s : Stopped) : String := match s.cuts with
  | some cs => s!"cuts of the round, read but not checked by the kernel: {NegShow.cutsText cs}"
  | none => "cuts of the round: not read"

/-- **Both reasons, and no word about the query.** -/
def bothText (f : First) (s : Stopped) : String :=
  let more := (s.limit.remedy.map fun o => s!"\nUse {o} to raise the limit that stopped the table.").getD ""
  s!"undecided: the query's table was asked, since {f.text},\n\
    and it stopped at {s.limit.text}, while {s.stage.text}.\n\
    {s.cutsText}{more}"

def Reply.text : Reply → String
  | .done r => r.text
  | .both f s => bothText f s

/-! ## The search, with its limits -/

/-- What `NegFind.search` makes of the finder's result. -/
def foundOf {n : Nat} {gs : List Con} (r : M92Joint.Result n gs Unit Unit) : Found := match r.found with
  | .sums (.told (.whole (.replied (.excluded D _)))) => .no (M108Support.trim D)
  | .sums (.told (.whole (.replied (.point y ..)))) => .yes y
  | .sums (.told (.whole (.replied (.stopped .closed)))) => .stopped .closed
  | .sums (.told (.whole (.replied (.stopped (.refused _))))) => .stopped .fault
  | _ => .stopped .limit

/-- The search and the limits that were in its way, from one run. Never inlined, so that it runs where it is asked. -/
@[noinline] def look (n : Nat) (gs : List Con) (lim : M92Joint.Limits) : Unit → Found × List Barrier := fun _ =>
  let r := M113Look.run n gs lim
  (foundOf r, r.barriers)

/-- **It is the command's search.** -/
theorem look_search (n : Nat) (gs : List Con) (lim : M92Joint.Limits) : (look n gs lim ()).1 = NegFind.search n gs lim := rfl

/-! ## Recognised stops -/

/-- **The errors that are stops.** -/
def resource? (e : Exception) : Option Resource :=
  if e.isInterrupt then none else if e.isMaxHeartbeat then some .heartbeats else if e.isMaxRecDepth then some .depth else none

/-- `x`, where a limit of Lean's becomes a value. Any other error, and an interruption, is thrown on. -/
def within {α ε : Type} (stop : Resource → MetaM ε) (x : MetaM α) : ExceptT ε MetaM α :=
  ExceptT.mk <| tryCatchRuntimeEx (.ok <$> x) fun e => match resource? e with
    | some r => return .error (← stop r)
    | none => throw e

/-- `x`, or `none` where a limit of Lean's stopped it. This is for the parts that the command can do without. Any other error, and an interruption, is thrown on. -/
def orNone {α : Type} (x : MetaM (Option α)) : MetaM (Option α) := do
  match ← (within pure x).run with
  | .ok y => return y
  | .error _ => return none

/-- With the value that it has here. -/
def Limit.of : Resource → CoreM Limit
  | .heartbeats => return .heartbeats ((← readThe Core.Context).maxHeartbeats / 1000)
  | .depth => return .depth (← readThe Core.Context).maxRecDepth

/-- Called at the start of each stage. -/
abbrev Watch := Stage → MetaM Unit

/-- Whether the heartbeats are used up already. A pure computation isn't stopped by them, and the next part of the work then is. -/
def over : CoreM Bool := do
  let c ← readThe Core.Context
  return c.maxHeartbeats != 0 && (← IO.getNumHeartbeats) - c.initHeartbeats > c.maxHeartbeats

/-! ## The fast way -/

/-- **`NegFind.direct`, with the stage of each end.** -/
def direct (watch : Watch) (a : Asked) (lim : M92Joint.Limits) : ExceptT First MetaM Direct := do
  let stage {α : Type} (s : Stage) (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, s, []⟩) (do watch s; x)
  let ended {α : Type} (s : Stage) (w : Why) (bs : List Barrier := []) : ExceptT First MetaM α := throwThe First ⟨w, s, bs⟩
  let read : Except Why (Target × Known × Nat × List Con × List String) ← stage .request do
    let t ← Target.of a
    let k ← t.known
    let some w ← NegFind.read? (Option NegFind.Outside) (← mkAppM ``NegFind.outside #[t.supplied, t.listing, k.total, k.nums, t.body, t.ask, k.value]) | return .error (.unread "request")
    if let some w := w then return .error (.outside w)
    let some (n, gs) ← NegFind.read? (Nat × List Con) (← mkAppM ``NegFind.rows #[k.nums, t.body, k.value]) | return .error (.unread "guards")
    return .ok (t, k, n, gs, NegFind.privateNames n (← operandNames a.type.getAppArgs))
  let (t, k, n, gs, names) ← match read with
    | .ok parts => pure parts
    | .error w => ended .request w
  let ((found, barriers), spent) ← stage .search do
    let r := look n gs lim ()
    return (r, ← over)
  -- What the search used up is noticed only here.
  let check {α : Type} (x : MetaM α) : ExceptT First MetaM α := within (fun r => return ⟨.spent r, if spent && r = .heartbeats then .search else .check, []⟩) x
  let found ← match found with
    | .stopped why => ended .search (.stopped why) barriers
    | .no D =>
      check (watch .check)
      let some m ← check (NegFind.read? (Option Nat) k.value) | ended .check (.unread "requested value")
      pure (Direct.no names gs m D)
    | .yes y =>
      check (watch .check)
      let us := y.reverse
      let some (some r) ← check do NegFind.read? (Option Nat) (← mkAppM ``NegFind.numberOf #[toExpr us, k.nums, t.body]) | ended .check (.unread "result")
      pure (Direct.yes names us r)
  match ← check do NegFind.confirms? (← found.claim t k) with
  | none => return found
  | some w => ended .check w

/-! ## The table -/

/-- The kernel's verdict on a claim about the table's reply, as `NegShow.confirms` asks for it. An interruption is thrown on. -/
def confirms (c : Claim) : MetaM (Except Kernel.Exception Unit) := do
  let opts ← getOptions
  let decl := .thmDecl { name := `_m144Find, levelParams := [], type := c.statement, value := c.proof }
  match (← getEnv).addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl (← readThe Core.Context).cancelTk? with
  | .error .interrupted => throwInterruptException
  | .error x => return .error x
  | .ok _ => return .ok ()

/-- A limit of the kernel, by the constructor. -/
def kernelLimit? : Kernel.Exception → Option M128Verdict.Limit
  | .deepRecursion => some .depth
  | .deterministicTimeout => some .heartbeats
  | .excessiveMemory => some .memory
  | _ => none

/-- The table's work. The state is **the stage that used up the heartbeats**, once one has: a later stage may be the one in which Lean notices it. -/
abbrev TableM : Type → Type := StateT (Option Stage) (ExceptT Stopped MetaM)

/-- `x` as this stage. -/
def TableM.stage {α : Type} (s : Stage) (cuts : Option (List KicsLean.Graph.CutEvent)) (x : MetaM α) : TableM α := fun late => do
  let y ← within (fun r => return ⟨if r = .heartbeats then late.getD s else s, ← Limit.of r, cuts⟩) x
  return (y, late <|> if ← over then some s else none)

/-- **`Asked.record` after the names, with the stage of each stop.** The first parts of the reply are read one after the other, as `normal` does, so the cuts are known before the answer is.
Two parts may stop and the command goes on without them, `settle` and `seek`. So does this. -/
def table (watch : Watch) (a : Asked) : TableM (List String × Record) := do
  let stage {α : Type} (s : Stage) (cuts : Option (List KicsLean.Graph.CutEvent)) (x : MetaM α) : TableM α := .stage s cuts (do watch s; x)
  let optional {α : Type} (s : Stage) (cuts : Option (List KicsLean.Graph.CutEvent)) (x : MetaM (Option α)) : TableM (Option α) := .stage s cuts (orNone (do watch s; x))
  let settled ← optional .settle none do if let some s ← a.settle? then return some s else M115Parts.mix? a
  let ops ← stage .names none (operandNames a.type.getAppArgs)
  let reduced (x : Expr) : MetaM Expr := do
    try withTransparency .all (normal readDepth x) catch x => throwError m!"{showCmd}: the reply does not reduce to data: {x.toMessageData}"
  let (own, shown, core, head, lits, cuts) ← stage .round none do
    let own ← try a.shown catch _ => throwError m!"{showCmd}: the table's roots do not reduce"
    let shown := match settled with
      | some (reply, _) => mkApp own.appFn! reply
      | none => own
    let core ← NegShow.coreOf shown
    let args := core.getAppArgs
    -- The round, the names and the cuts come before the status and its detail, and no rule left out.
    let lits ← (args.extract (args.size - 6) (args.size - 3)).mapM reduced
    return (own, shown, core, args.extract 0 (args.size - 6), lits, (from? readDepth lits[2]! : Option (List KicsLean.Graph.CutEvent)))
  let about (c : Claim) : MetaM Claim := match settled with
    | some (_, same) => c.about own same
    | none => return c
  let decode (lit : Expr) : MetaM Record := do
    let unread {α : Type} : MetaM α := throwError m!"{showCmd}: the reply isn't of the form that is read: {lit}"
    if a.isValue then
      let some r := (from? readDepth lit : Option M65Reply.ValueReply) | unread
      return .value r
    let some b := (from? readDepth (← reduced (← whnf a.type).getAppArgs[1]!) : Option Source.Ty) | unread
    let some r := (from? readDepth lit : Option (M65Reply.AnyReply b)) | unread
    return .any r
  let (lit, r) ← stage .reply cuts do
    let rest ← (core.getAppArgs.extract (core.getAppNumArgs - 3) core.getAppNumArgs).mapM reduced
    let lit := mkAppN core.getAppFn (head ++ lits ++ rest)
    return (lit, ← decode lit)
  let left ← if r.looks then optional .seek cuts (NegShow.seek a) else pure (some (.fractions []))
  let accepted ← stage .evidence cuts do
    let some w := left | return false
    return (← confirms (← about (← NegShow.evidenceClaim a shown lit w))) matches .ok _
  if accepted then return (ops, r)
  let (lit, r) ← stage .whole cuts do
    let lit ← reduced shown
    return (lit, ← decode lit)
  match ← stage .confirm cuts do confirms (← about (← NegShow.wholeClaim shown lit)) with
  | .ok _ => return (ops, r)
  | .error x =>
    if let some l := kernelLimit? x then throwThe Stopped ⟨.confirm, .kernel l, cuts⟩
    throwError m!"{showCmd}: the kernel does not confirm the reply read by reduction: {x.toMessageData (← getOptions)}"

/-! ## The command -/

/-- **The rest of the reply, when the fast way has ended.** How it ended is a value here, so nothing that the table does can lose it. -/
def after (watch : Watch) (a : Asked) (ended : Except First Direct) : MetaM Reply := do
  match ended with
  | .ok d => return .done (.direct d)
  | .error first =>
    match ← ((table watch a).run none).run with
    | .ok ((ops, r), _) => return .done (.table first.why ops r)
    | .error s => return .both first s

/-- **`NegFind.reply`, and both stops where the table stops too.** -/
def reply (a : Asked) (lim : M92Joint.Limits := NegFind.limits) (part : Nat := 4) (watch : Watch := fun _ => pure ()) : MetaM Reply := do
  after watch a (← NegFind.withShare part (direct watch a lim).run)

def findCmd : Name := .mkSimple "#m144_find"

/-- **Both stops are an error, as a stop is today**, and one that Lean's own `isRuntime` still knows, unless the kernel stopped. -/
def Reply.say : Reply → MetaM Unit
  | .done r => logInfo r.text
  | .both f s => do
    let m := m!"{findCmd}: {bothText f s}"
    throw <| .error (← getRef) <| match s.limit with
      | .heartbeats _ => .tagged `runtime.maxHeartbeats m
      | .depth _ => .tagged `runtime.maxRecDepth m
      | .kernel _ => m

/-- `#m144_find e`: `#logic_neg_find e`, with both reasons where the table stops too. Experimental (step M144). -/
syntax (name := m144Find) "#m144_find " term : command

@[command_elab m144Find] def elabM144Find : Command.CommandElab := fun stx => do
  Command.withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    Command.liftTermElabM do (← reply (← NegShow.ask ⟨stx[1]⟩ findCmd)).say

end Cleap.Bridge.M144Stops
