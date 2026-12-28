import Cleap.Bridge.M155Again
import Cleap.Bridge.NegFind

/-!
# `#logic_neg_find` with other limits for its sums (doc/TASK-LEAN-AFTER-1201.md, M155)

`#m155_last` allows 1,024 bits for the last sum, `#m155_all` for every sum, and `#m155_again` is `M155Again.again`: the first of the two, and the other one only after a refused sum. The library's command isn't changed. Reading, checking, shares and texts are its own functions.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegFind
open Cleap.Bridge.NegShow (Asked)
open Cleap.Bridge.LeastPoint (Con)

namespace M155

/-- The settings. The first is today's. -/
inductive Way where | now | last | all | again
  deriving DecidableEq, Repr

def Way.limits : Way → M92Joint.Limits
  | .now => NegFind.limits
  | .all => M145Equal.wider NegFind.limits 1024 1024
  | .last | .again => M145Equal.wider NegFind.limits NegFind.limits.caps.rounds 1024

/-- `NegFind.search`, for a result that is there. -/
def found {n : Nat} {gs : List LeastPoint.Con} (x : M92Joint.Result n gs Unit Unit) : Found := match x.found with
  | .sums (.told (.whole (.replied (.excluded D _)))) => .no (M108Support.trim D)
  | .sums (.told (.whole (.replied (.point y ..)))) => .yes y
  | .sums (.told (.whole (.replied (.stopped .closed)))) => .stopped .closed
  | .sums (.told (.whole (.replied (.stopped (.refused _))))) => .stopped .fault
  | _ => .stopped .limit

/-- For one search it is the library's. -/
example (n : Nat) (gs : List LeastPoint.Con) (lim : M92Joint.Limits) : found (M113Look.run n gs lim) = NegFind.search n gs lim := by
  unfold found NegFind.search; split <;> simp_all

def Way.search (w : Way) (n : Nat) (gs : List LeastPoint.Con) : Found := match w with
  | .again => found (M155Again.again n gs w.limits 1024).result
  | _ => NegFind.search n gs w.limits

/-- `NegFind.direct` with another search. -/
def direct (way : Way) (a : Asked) : MetaM (Except Why Direct) := do
  let t ← Target.of a
  let k ← t.known
  let some w ← read? (Option Outside) (← mkAppM ``outside #[t.supplied, t.listing, k.total, k.nums, t.body, t.ask, k.value]) | return .error (.unread "request")
  if let some w := w then return .error (.outside w)
  let some (n, gs) ← read? (Nat × List Con) (← mkAppM ``rows #[k.nums, t.body, k.value]) | return .error (.unread "guards")
  let names := privateNames n (← NegTableGen.operandNames a.type.getAppArgs)
  let found ← match way.search n gs with
    | .stopped why => return .error (.stopped why)
    | .no D =>
      let some m ← read? (Option Nat) k.value | return .error (.unread "requested value")
      pure (Direct.no names gs m D)
    | .yes y =>
      let us := y.reverse
      let some (some r) ← read? (Option Nat) (← mkAppM ``numberOf #[toExpr us, k.nums, t.body]) | return .error (.unread "result")
      pure (Direct.yes names us r)
  match ← confirms? (← found.claim t k) with
  | none => return .ok found
  | some w => return .error w

/-- `NegFind.reply` with it. -/
def reply (way : Way) (a : Asked) (part : Nat := 4) : MetaM Reply := do
  match ← limited (withShare part (direct way a)) with
  | .ok d => return .direct d
  | .error w =>
    let settled ← tryCatchRuntimeEx (do if let some s ← a.settle? then return some s else M115Parts.mix? a) fun _ => return none
    return .table w (← NegTableGen.operandNames a.type.getAppArgs) (← a.record settled)

/-- The body is that of `elabLogicNegFind`. -/
def show_ (way : Way) (e : Term) : CommandElabM Unit :=
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
  Cleap.Meta.Atomic.atomically do
    logInfo (← liftTermElabM do return (← reply way (← NegShow.ask e findCmd)).text)

end M155

elab "#m155_last " e:term : command => M155.show_ .last e
elab "#m155_all " e:term : command => M155.show_ .all e
elab "#m155_again " e:term : command => M155.show_ .again e

namespace M155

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

/-- `x` on a thread of its own, without what it does to the state: the kernel counts its heartbeats for each thread (step M146). -/
def alone {α : Type} (x : CommandElabM α) : CommandElabM α := do
  let (ctx, s) := (← read, ← get)
  let job : IO α := ((x ctx).run' s).toIO fun e => .userError s!"{ctx.fileName}: {match e with | .error _ _ => "an error outside the command" | .internal .. => "an internal exception"}"
  match ← IO.wait (← IO.asTask job (prio := .dedicated)) with
  | .ok a => return a
  | .error e => throwError e.toString

def Way.named (s : String) : CommandElabM Way :=
  match ([("now", .now), ("last", .last), ("all", .all), ("again", .again)] : List (String × Way)).lookup s with
  | some w => return w
  | none => throwError "a setting"

end M155

/-- `m155_time KEY WAY e`: one line with the cost and the messages of the whole command at Lean's usual limit. `now` is the library's own command. -/
elab "m155_time " key:str way:str e:term : command => do
  let w ← M155.Way.named way.getString
  let c ← match w with
    | .now => `(command| #logic_neg_find $e) | .last => `(command| #m155_last $e) | .all => `(command| #m155_all $e) | .again => `(command| #m155_again $e)
  let (cost, said) ← M155.alone do
    modify fun s => { s with messages := {} }
    let (_, cost) ← M155.timed (withScope (fun s => { s with opts := maxHeartbeats.set s.opts 200000 }) (elabCommand c))
    return (cost, ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)])
  IO.println s!"TIME\t{key.getString}\t{way.getString}\t{(Json.mkObj [("us", toJson cost.micros), ("beats", toJson cost.beats), ("said", Json.arr said.toArray)]).compress}"

/-- `m155_fast KEY WAY e`: one line with the cost of the fast way alone, with its quarter of the heartbeats: reading the request, the search or both, and the kernel's check. Nothing where the request has an error of its own. -/
elab "m155_fast " key:str way:str e:term : command =>
  withScope (fun s => { s with opts := maxHeartbeats.set (NegShow.options s.opts) 200000 }) do
    let w ← M155.Way.named way.getString
    let done ← M155.alone do
      let c ← liftTermElabM (tryCatchRuntimeEx (some <$> do return (← M155.timed (do limited (withShare 4 (M155.direct w (← NegShow.ask e findCmd))))).2) fun _ => return none)
      return if (← get).messages.hasErrors then none else c
    if let some c := done then IO.println s!"FAST\t{key.getString}\t{way.getString}\t{(toJson c).compress}"
