import Cleap.Bridge.M21Client
import Cleap.Bridge.M62Choose

/-!
# The measurement of step M62 (doc/TASK-LEAN-AFTER-692.md, M62)

The rows are built by Lean from the original term. Only requests that step M30's finder leaves open are taken. PROTOCOL.md names the ways.

* `m62 replay FILE`: for each request one line for each way: the name, the way, the plan, the proposal, whose numbers they are, the first search's numbers
  tried and steps, the second one's, what the term says, and the numbers.
* `m62 time FILE REPEATS`: for the same requests, nanoseconds from the term to the answer of the check on the term, for each way in turn. The order turns
  round with each repeat, and each number is the median of the repeats.
-/

open Cleap.Source (Ty Tm)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round (Row)
open Cleap.Bridge.M40Point
open Cleap.Bridge.M62Choose

namespace M62Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

structure Request where
  name : String
  /-- Without a number, any value is asked for. -/
  value : Option Nat
  unknowns : Nat
  guards : Guards

def readRequest (s : String) : Except String Request := do
  let [name, value, n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← if value == "any" then pure none else some <$> number value, ← number n, ← (rows.splitOn ";").mapM readRow⟩

def Request.term (r : Request) : Tm [] .nat := query r.unknowns r.guards

/-- The rows as Lean reads them off the term. They must be those of the text. -/
def Request.rows (r : Request) : Except String (List Con) :=
  let (n, gs) := match r.value with
    | some v => valueSystem .nil r.term (.ofNat v)
    | none => system (numIx .nil) 0 r.term
  let text := match r.value with
    | some v => textRows r.unknowns r.guards v
    | none => r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩
  if n = r.unknowns ∧ gs = text then .ok gs else .error s!"{r.name}: other rows"

/-- **What the original term says of a proposal.** -/
def Request.judge (r : Request) (p : Proposal) : String :=
  let search : Proposer := fun _ _ => (p, {})
  match r.value with
  | some v => match recoverValue search .nil r.term (.ofNat v) with
    | .found m => s!"result {v} at {m.unknowns.reverse}"
    | .refused _ why => said (reprStr why)
    | .open _ => "-"
  | none => match recoverAny search .nil r.term with
    | .found x => s!"result {(x.value.num?).getD 0} at {x.member.unknowns.reverse}"
    | .refused _ why => said (reprStr why)
    | .open _ => "-"
where
  said (s : String) : String := s!"refused {(s.splitOn "Refusal.").getLast?.getD s}"

/-- Whether step M30's finder leaves the rows open. -/
def left (n : Nat) (gs : List Con) : Bool :=
  match (splits { splits := 0 } n gs).1 with
  | .numbers _ => false
  | _ => match (Cleap.Bridge.M34Find.find { splits := 0 } n gs).1 with
    | .excluded .. => false
    | _ => true

/-- The sides of step M40. -/
def sides : List Nat := (List.range 17).map (2 ^ · - 1)

inductive Way where
  | fixed (plan : Plan)
  | choose (policy : Policy)

instance : Inhabited Way := ⟨.fixed (.boxes 0)⟩

def allWays : Array (String × Way) :=
  let near := Plan.boxes 2000
  #[("boxes-0", .fixed (.boxes 0)), ("boxes-20", .fixed (.boxes 20)), ("boxes-200", .fixed (.boxes 200)), ("boxes-2000", .fixed (.boxes 2000)),
    ("dive-1500", .fixed (.dive 1500)), ("constant-40", .choose ⟨.constant, 40, near, .boxes 20⟩), ("ratio-8", .choose ⟨.ratio, 8, near, .boxes 20⟩),
    ("reach-8", .choose ⟨.reach, 8, near, .boxes 20⟩), ("reach-8-dive", .choose ⟨.reach, 8, near, .dive 1500⟩)]

def Way.plan (gs : List Con) : Way → Plan
  | .fixed p => p
  | .choose p => p.plan gs

def Way.run (n : Nat) (gs : List Con) : Way → Run
  | .fixed p => follow {} sides ({} : Budget).total p n gs
  | .choose p => Cleap.Bridge.M62Choose.choose {} sides p n gs

@[noinline] def Way.proposer : Way → Proposer
  | .fixed p => Cleap.Bridge.M62Choose.fixed {} sides p
  | .choose p => Cleap.Bridge.M62Choose.proposer {} sides p

def open_ (file : String) : IO (Array (Request × List Con)) := do
  let mut out := #[]
  for s in ← IO.FS.lines file do
    let r ← IO.ofExcept (readRequest s)
    let gs ← IO.ofExcept r.rows
    if left r.unknowns gs then out := out.push (r, gs)
  return out

def showPlan : Plan → String
  | .boxes k => s!"boxes {k}"
  | .dive k => s!"dive {k}"

def showOrigin : Option Origin → String
  | some .boxes => "boxes"
  | some .dive => "dive"
  | none => "-"

def replay (file : String) : IO Unit := do
  for (r, gs) in ← open_ file do
    for (name, w) in allWays do
      let x := w.run r.unknowns gs
      let (word, ys) := match x.proposal with
        | .numbers y => ("numbers", ",".intercalate (y.map toString))
        | .ended => ("ended", "-")
        | .spent => ("spent", "-")
      IO.println ("\t".intercalate [r.name, name, showPlan (w.plan gs), word, showOrigin x.origin, toString x.first.tried, toString x.first.steps,
        toString x.second.tried, toString x.second.steps, r.judge x.proposal, ys])

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

@[noinline] def timed {α : Type} (f : Unit → α) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let _ ← force f
  let t1 ← IO.monoNanosNow
  return t1 - t0

def median (xs : Array Nat) : Nat := (xs.qsort (· < ·))[xs.size / 2]!

/-- **From the term to a checked result**: the rows are read off, looked at and searched, and the term checks the numbers. -/
def Request.answered (r : Request) (p : Proposer) : Bool :=
  match r.value with
  | some v => (recoverValue p .nil r.term (.ofNat v)).isFound
  | none => (recoverAny p .nil r.term).isFound

def time (file : String) (repeats : Nat) : IO Unit := do
  for (r, _) in ← open_ file do
    let mut all := allWays.map fun _ => (#[] : Array Nat)
    for k in List.range repeats do
      for i in if k % 2 = 0 then List.range allWays.size else (List.range allWays.size).reverse do
        let t ← timed fun _ => r.answered allWays[i]!.2.proposer
        all := all.modify i (·.push t)
    IO.println ("\t".intercalate (r.name :: all.toList.map fun xs => toString (median xs)))

end M62Measure

open M62Measure in
def main (args : List String) : IO Unit := do
  match args with
  | ["replay", file] => replay file
  | ["time", file, repeats] => time file (← IO.ofExcept (number repeats))
  | ["ways"] => for (name, _) in allWays do IO.println name
  | _ => throw (.userError "m62 replay FILE | m62 time FILE REPEATS | m62 ways")
