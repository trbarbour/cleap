import Cleap.Bridge.M167Seek

/-!
# Repairs of one chosen input, for the count (step M167; PROTOCOL.md)

`m167_ask KEY e` prints one JSON line for the request `e`: every input in both directions. `m167_time KEY I e` prints the times of the plain command's fast way and of one repair of input `I`, alternating.
-/

open Lean Meta Elab Command
open Cleap.Bridge Cleap.Bridge.NegFind Cleap.Bridge.M148Short Cleap.Bridge.M167Repair Cleap.Bridge.M167Seek
open Cleap.Bridge.NegShow (FromExpr from? fieldsOf)
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Source (Side)

namespace M167

/-- Step M157's limits: 1,024 bits for every sum. -/
def wide : M92Joint.Limits := { limits with caps := { table := 1024, rounds := 1024, final := 1024 } }

instance : FromExpr Side := ⟨fun _ e => [(``Side.atLeast, Side.atLeast), (``Side.atMost, .atMost)].lookup (e.constName?.getD .anonymous)⟩
instance : FromExpr Bound := ⟨fun k e => do
  let fs ← fieldsOf e ``Bound.mk 0 3
  return ⟨← from? k fs[0]!, ← from? k fs[1]!, ← from? k fs[2]!⟩⟩
instance : FromExpr Shortfall := ⟨fun k e => do
  let fs ← fieldsOf e ``Shortfall.mk 0 2
  return ⟨← from? k fs[0]!, ← from? k fs[1]!⟩⟩

structure Ending where
  input : Nat
  /-- Whether numbers above today's were looked at, or below. -/
  up : Bool
  /-- `exactly`, `atLeast`, `never`, `today`, `stopped: …` or `fault: …`. -/
  how : String
  number : Nat := 0
  /-- The nearest plan that was seen, where a search stopped. -/
  seen : Option Nat := none
  searches : Nat
  ms : Nat
  deriving ToJson

/-- Step M157's bound for an input: whether it is at least, and the number. -/
structure Old where
  input : Nat
  atLeast : Bool
  number : Int
  deriving ToJson

structure Reply where
  said : String
  value : Bool
  /-- Whether the derivation is another one with step M157's limits. -/
  differs : Bool := false
  derivation : String := ""
  /-- Step M157's bounds from the derivation with the command's limits. Only where the two differ. -/
  old : List Old := []
  endings : List Ending := []
  deriving ToJson

def ending (a : NegShow.Asked) (i : Nat) (side : Side) : MetaM Ending := do
  let t0 ← IO.monoMsNow
  let (searches, r) ← repair a i side
  let base : Ending := { input := i, up := side == .atLeast, how := "", searches, ms := (← IO.monoMsNow) - t0 }
  let said : Answer → String × Nat
    | .exactly n => ("exactly", n)
    | .atLeast n => ("atLeast", n)
    | .never => ("never", 0)
  return match r with
  | .answer x => { base with how := (said x).1, number := (said x).2 }
  | .today => { base with how := "today" }
  | .stopped w x seen => { base with how := s!"stopped: {(Why.stopped w).text}", number := (x.map (said · |>.2)).getD 0, seen }
  | .fault w => { base with how := s!"fault: {w}" }

def old (a : NegShow.Asked) (D : Derivation) (i : Nat) : MetaM (List Old) := do
  let got ← mkAppM ``explain? #[← a.env, ← a.body, mkRawNatLit i, toExpr D]
  let some found ← read? (Option (List Bound × Shortfall)) (← mkAppM ``Except.toOption #[got]) | throwError "input {i} can't be read"
  return (found.map fun (_, s) => (⟨i, s.bound.side == .atLeast, s.bound.number⟩ : Old)).toList

def reply (a : NegShow.Asked) : MetaM Reply := do
  let value := a.isValue
  match ← limited (direct a limits) with
  | .error w => return { said := w.text, value }
  | .ok (.yes ..) => return { said := "yes", value }
  | .ok (.no _ _ _ D) =>
    let base : Reply := { said := "no", value, derivation := (repr D).pretty (width := 100000) }
    if value then return base
    let some n ← read? Nat (← mkAppM ``List.length #[← mkAppM ``inputs #[← a.env]]) | throwError "the number of inputs"
    let differs := match ← limited (direct a wide) with
      | .ok (.no _ _ _ E) => reprStr D != reprStr E
      | _ => true
    let old ← if differs then List.flatten <$> (List.range n).mapM (old a D) else pure []
    let endings ← (List.range n).flatMapM fun i => [Side.atLeast, .atMost].mapM (ending a i)
    return { base with differs, old, endings }

/-- Nanoseconds for one run. -/
def nanos (x : MetaM Unit) : MetaM Nat := do
  let t0 ← IO.monoNanosNow
  x
  return (← IO.monoNanosNow) - t0

structure Times where
  /-- The request's own reply: reading, search and the kernel's check. -/
  plain : List Nat
  up : List Nat
  down : List Nat
  deriving ToJson

/-- Five rounds of the three, in turn. The first round is left out. -/
def times (e : Term) (i : Nat) : TermElabM Times := do
  let a ← NegShow.ask e findCmd
  let mut out : Times := ⟨[], [], []⟩
  for k in List.range 6 do
    let plain ← nanos do discard <| limited (direct a limits)
    let up ← nanos do discard <| repair a i .atLeast
    let down ← nanos do discard <| repair a i .atMost
    if k > 0 then out := ⟨out.plain ++ [plain], out.up ++ [up], out.down ++ [down]⟩
  return out

end M167

/-- One line for the request, or for the error that it stops with. The heartbeat limit is off. -/
def printed (what : String) (key : TSyntax `str) (x : CommandElabM Json) : CommandElabM Unit :=
  withScope (fun s => { s with opts := maxHeartbeats.set (NegShow.options s.opts) 0 }) do
    let before := (← get).messages
    let line ← try x catch err => pure (Json.mkObj [("said", s!"error: {← err.toMessageData.toString}")])
    modify fun s => { s with messages := before }
    IO.println s!"{what}\t{(Json.mkObj [("key", key.getString), ("reply", line)]).compress}"

elab "m167_ask " key:str e:term : command => printed "M167" key do return toJson (← liftTermElabM do M167.reply (← NegShow.ask e findCmd))
elab "m167_time " key:str i:num e:term : command => printed "M167" key do return toJson (← liftTermElabM do M167.times e i.getNat)
