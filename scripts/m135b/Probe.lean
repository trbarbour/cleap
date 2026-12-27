import Cleap.Bridge.NegFind

/-! # The parts of `#logic_neg_find` one by one, and whole commands, with the clock and Lean's heartbeats (step M135, second part)

`m135_stages` runs the same functions as `NegFind.direct`, in the same order, and stops the clock between them. `m135_time` runs a command as it is. The kernel's check has a thread and a count of its own, so its heartbeats aren't in these numbers, only its time. -/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegFind
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Derivation)

namespace M135Probe

/-- Microseconds, and thousands of heartbeats. -/
structure Cost where
  micros : Nat
  beats : Nat
  deriving ToJson

def timed {α : Type} (x : MetaM α) : MetaM (α × Cost) := do
  let (t0, h0) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  let a ← x
  let (t1, h1) := (← IO.monoNanosNow, ← IO.getNumHeartbeats)
  return (a, ⟨(t1 - t0) / 1000, (h1 - h0) / 1000⟩)

@[noinline] def force {α : Type} (f : Unit → α) : MetaM α := pure (f ())

/-- The limits of the runs. `usual` is the command's own. -/
def settings : List (String × M92Joint.Limits) := [
  ("usual", limits),
  ("long", { limits with caps := { limits.caps with rounds := 1024, final := 1024 } }),
  ("steps=10", { limits with pivots := 10 }),
  ("divisors=0", { limits with divisors := 0 }),
  ("facts=15", { limits with facts := 15 }),
  ("table=128", { limits with caps := { limits.caps with table := 128 } })]

def bits (k : Int) : Nat := if k = 0 then 0 else k.natAbs.log2 + 1

/-- The longest number in a derivation's lines. -/
def longest (D : Derivation) : Nat := (D.lines.flatMap fun l => l.says.2 :: l.says.1).foldl (fun b k => max b (bits k)) 0

/-- `x` with Lean's usual heartbeat limit, counted from here. -/
def usualLimit (x : MetaM String) : MetaM String :=
  tryCatchRuntimeEx (withOptions (maxHeartbeats.set · 200000) <| withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 200000 * 1000 }) x) fun e =>
    if e.isMaxHeartbeat then return "limit" else throw e

structure Way where
  setting : String
  /-- `yes`, `no`, or the reason to ask the table. -/
  outcome : String
  search : Cost
  /-- Building the statement and its proof. -/
  claim : Cost
  kernel : Cost
  lines : Nat
  bits : Nat
  deriving ToJson

structure Stages where
  read : Cost
  unknowns : Nat
  rows : Nat
  ways : List Way
  /-- The table's reply, as `NegFind.reply` gets it. -/
  table : Cost
  said : String
  deriving ToJson

def way (t : Target) (k : Known) (n : Nat) (gs : List Con) (names : List String) (setting : String) (lim : M92Joint.Limits) : MetaM Way := do
  let (found, search) ← timed (force fun _ => NegFind.search n gs lim)
  let none : Cost := ⟨0, 0⟩
  let judged (word : String) (D? : Option Derivation) (make : MetaM Direct) : MetaM Way := do
    let (c, claim) ← timed (do (← make).claim t k)
    let (w, kernel) ← timed (confirms? c)
    return { setting, search, claim, kernel, outcome := w.elim word fun w => s!"{repr w}", lines := D?.elim 0 (·.lines.length), bits := D?.elim 0 longest }
  match found with
  | .stopped why => return { setting, search, claim := none, kernel := none, outcome := s!"{repr why}", lines := 0, bits := 0 }
  | .no D => judged "no" (some D) do
    let some m ← read? (Option Nat) k.value | throwError "the requested value"
    return .no names gs m D
  | .yes y => judged "yes" .none do
    let some (some r) ← read? (Option Nat) (← mkAppM ``numberOf #[toExpr y.reverse, k.nums, t.body]) | throwError "the result"
    return .yes names y.reverse r

def stages (a : NegShow.Asked) : MetaM Stages := do
  let ((t, k, n, gs), read) ← timed do
    let t ← Target.of a
    let k ← t.known
    let total ← if k.written then pure (mkConst ``true) else mkDecide (← mkAppM ``NegTable.Inp.Total #[t.input])
    let some none ← read? (Option Outside) (← mkAppM ``outside #[t.supplied, t.listing, total, k.nums, t.body, t.ask, k.value]) | throwError "outside"
    let some (n, gs) ← read? (Nat × List Con) (← mkAppM ``rows #[k.nums, t.body, k.value]) | throwError "the rows"
    return (t, k, n, gs)
  let names := privateNames n (← NegTableGen.operandNames a.type.getAppArgs)
  let ways ← settings.mapM fun (s, lim) => way t k n gs names s lim
  let (r, table) ← timed <| usualLimit do
    let settled ← tryCatchRuntimeEx a.settle? fun _ => return .none
    return (← a.record settled).text names
  return { read, unknowns := n, rows := gs.length, ways, table, said := r }

end M135Probe

/-- `m135_stages KEY e`: one line. There is no heartbeat limit for the parts of the fast way, and the usual one for the table. -/
elab "m135_stages " key:str e:term : command =>
  withScope (fun s => { s with opts := maxHeartbeats.set (NegShow.options s.opts) 0 }) do
    let s ← liftTermElabM do M135Probe.stages (← NegShow.ask e findCmd)
    IO.println s!"STAGES\t{key.getString}\t{(toJson s).compress}"

/-- `m135_time KEY LIMIT COMMAND`: the command as it is, with `LIMIT` for `maxHeartbeats`: one line with its microseconds and messages. -/
elab "m135_time " key:str limit:num c:command : command => do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  let t0 ← IO.monoNanosNow
  withScope (fun s => { s with opts := maxHeartbeats.set s.opts limit.getNat }) (elabCommand c)
  let t1 ← IO.monoNanosNow
  let texts ← (← get).messages.toList.mapM fun m => return Json.mkObj [("error", m.severity matches .error), ("text", ← m.data.toString)]
  modify fun s => { s with messages := before }
  IO.println s!"TIME\t{key.getString}\t{limit.getNat}\t{(Json.mkObj [("us", toJson ((t1 - t0) / 1000)), ("said", Json.arr texts.toArray)]).compress}"

/-- `#logic_neg_find` with a search that may do nothing, so the table is asked with nearly the whole limit left. -/
elab "m135_table " e:term : command =>
  withScope (fun s => { s with opts := NegShow.options s.opts }) do
    logInfo (← liftTermElabM do return (← NegFind.reply (← NegShow.ask e findCmd) { limits with rounds := 0 }).text)
