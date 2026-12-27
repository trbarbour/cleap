import Cleap.Bridge.M146Names
import Cleap.Bridge.NegTableGen

/-!
# `#logic_neg_show` with its names read earlier, and what measures the three orders (doc/TASK-LEAN-AFTER-1147.md, M146)

`#m146_show_record` and `#m146_show_settle` are private variants of the library's `#logic_neg_show`, which isn't changed. The body of each is that of `elabLogicNegShow`, except for the order.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegShow
open Cleap.Bridge.M146Names

namespace M146

/-- `ask` first, as in `NegShow.answerText`. -/
def show_ (o : Order) (e : Term) : CommandElabM Unit :=
  withScope (fun s => { s with opts := options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    logInfo (← liftTermElabM do text o (← ask e))

end M146

elab "#m146_show_record " e:term : command => M146.show_ .record e
elab "#m146_show_settle " e:term : command => M146.show_ .settle e

namespace M146

/-- Microseconds, and thousands of heartbeats. -/
structure Cost where
  micros : Nat
  beats : Nat
  deriving ToJson

def timed {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] {α : Type} (x : m α) : m (α × Cost) := do
  let (t0, h0) := (← (IO.monoNanosNow : BaseIO Nat), ← (IO.getNumHeartbeats : BaseIO Nat))
  let a ← x
  let (t1, h1) := (← (IO.monoNanosNow : BaseIO Nat), ← (IO.getNumHeartbeats : BaseIO Nat))
  return (a, ⟨(t1 - t0) / 1000, (h1 - h0) / 1000⟩)

@[noinline] def force {α : Type} (f : Unit → α) : MetaM α := pure (f ())

/-- The parts of the command in today's order. -/
structure Trace where
  ask : Cost
  settle : Cost
  settled : Bool
  record : Cost
  /-- The record met the usual limit. Then nothing is rendered. -/
  stopped : Bool
  names : Cost
  /-- How many names there are. -/
  count : Nat
  render : Cost
  length : Nat
  deriving ToJson

def trace (e : Term) : TermElabM Trace := do
  let (a, ask) ← timed (ask e)
  let (s, settle) ← timed (settled a)
  -- The table has the usual limit here, since some requests don't end without one.
  let usual := 200000
  let (r?, record) ← timed <| tryCatchRuntimeEx (withOptions (maxHeartbeats.set · usual) <| withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := usual * 1000 }) do return some (← a.record s))
    fun e => if e.isMaxHeartbeat then return none else throw e
  let (ops, names) ← timed (NegTableGen.operandNames a.type.getAppArgs)
  let (length, render) ← timed (force fun _ => r?.elim 0 fun r => (r.text ops).length)
  return { ask, settle, settled := s.isSome, record, stopped := r?.isNone, names, count := ops.length, render, length }

/-- `x` on a thread of its own, without what it does to the state. **The kernel counts its heartbeats for each thread, and goes on counting from check to check** (step M116). So on the thread of the file, a check would depend on the commands before it. -/
def alone {α : Type} (x : CommandElabM α) : CommandElabM α := do
  let (ctx, s) := (← read, ← get)
  let job : IO α := ((x ctx).run' s).toIO fun e => .userError s!"{ctx.fileName}: {match e with | .error _ _ => "an error outside the command" | .internal .. => "an internal exception"}"
  match ← IO.wait (← IO.asTask job (prio := .dedicated)) with
  | .ok a => return a
  | .error e => throwError e.toString

/-- The messages of a command under a limit, with what it cost. The state is as before. -/
def said (c : TSyntax `command) (limit : Nat) : CommandElabM (Cost × List (Bool × String)) := alone do
  modify fun s => { s with messages := {} }
  let (_, cost) ← timed (withScope (fun s => { s with opts := maxHeartbeats.set s.opts limit }) (elabCommand c))
  return (cost, ← (← get).messages.toList.mapM fun m => return (m.severity matches .error, ← m.data.toString))

/-- The least limit at most `high` at which `good`, if it is so from some limit on. -/
def least (good : Nat → CommandElabM Bool) (low high : Nat) : CommandElabM Nat := do
  let mut (low, high) := (low, high)  -- not at `low`, but at `high`
  while low + 1 < high do
    let middle := (low + high) / 2
    if ← good middle then high := middle else low := middle
  return high

def order (word : String) (e : Term) : CommandElabM (TSyntax `command) := match word with
  | "now" => `(command| #logic_neg_show $e)
  | "record" => `(command| #m146_show_record $e)
  | "settle" => `(command| #m146_show_settle $e)
  | _ => throwError "an order"

def orders : List String := ["now", "record", "settle"]

end M146

/-- `m146_trace KEY e`: one line with the parts. Only the record has a heartbeat limit, the usual one. Nothing where the request itself has an error. -/
elab "m146_trace " key:str e:term : command =>
  withScope (fun s => { s with opts := maxHeartbeats.set (options s.opts) 0 }) do
    let done ← M146.alone do
      let t ← liftTermElabM (tryCatchRuntimeEx (some <$> M146.trace e) fun _ => return none)
      return if (← get).messages.hasErrors then none else t
    if let some t := done then IO.println s!"TRACE\t{key.getString}\t{(toJson t).compress}"

/-- `m146_time KEY ORDER LIMIT e`: one line with the microseconds, the thousands of heartbeats and the messages. -/
elab "m146_time " key:str word:str limit:num e:term : command => do
  let (cost, texts) ← M146.said (← M146.order word.getString e) limit.getNat
  let texts := texts.map fun (error, text) => Json.mkObj [("error", error), ("text", text)]
  IO.println s!"TIME\t{key.getString}\t{word.getString}\t{limit.getNat}\t{(Json.mkObj [("us", toJson cost.micros), ("beats", toJson cost.beats), ("said", Json.arr texts.toArray)]).compress}"

/-- `m146_edge KEY HIGH e`: for each order the least limit up to `HIGH` at which it has a reply, and then what every order says at each of these limits, at one less, and at one more. -/
elab "m146_edge " key:str high:num e:term : command => do
  let commands ← M146.orders.mapM fun w => return (w, ← M146.order w e)
  let replies (c : TSyntax `command) (limit : Nat) : CommandElabM Bool := return !(← M146.said c limit).2.any (·.1)
  let edges ← commands.mapM fun (w, c) => return (w, ← M146.least (replies c) 0 high.getNat)
  for limit in (edges.flatMap fun (_, k) => [k - 1, k, k + 1]).eraseDups.mergeSort do
    for (w, c) in commands do
      let (cost, texts) ← M146.said c limit
      let texts := texts.map fun (error, text) => Json.mkObj [("error", error), ("text", text)]
      IO.println s!"EDGE\t{key.getString}\t{w}\t{limit}\t{(Json.mkObj [("least", toJson (edges.lookup w)), ("beats", toJson cost.beats), ("said", Json.arr texts.toArray)]).compress}"
