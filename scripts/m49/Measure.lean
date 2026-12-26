import Cleap.Bridge.M21Client
import Cleap.Bridge.M49Turns

/-!
# The measurement of step M49 (doc/TASK-LEAN-AFTER-654.md, M49)

The requests are those of step M40, and the rows are built by Lean from the original term. Only requests that step M30's finder leaves open are taken.

* `m49 replay FILE`: for each request one line for each way. The fields are the name, the value, the way, the proposal, whose numbers they are, numbers
  tried, simplex steps, splits, what the term says, and the numbers. The ways are named in `allWays`.
* `m49 time FILE REPEATS`: for the same requests, nanoseconds from the term to the answer of the check on the term, for each way in turn. The order turns
  round with each repeat, and each number is the median of the repeats.
* `m49 supplied FILE`: numbers from outside, one request with its numbers in a line. The term checks them, and they are no way of this program.
-/

open Cleap.Bridge
open Cleap.Source (Ty Tm)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round (Row)
open Cleap.Bridge.M40Point
open Cleap.Bridge.M49Turns

namespace M49Measure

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

def stops (r : Request) (gs : List Con) : Option Nat :=
  match splits { splits := 0 } r.unknowns gs with
  | (.numbers _, _) => none
  | (_, w) => match (Cleap.Bridge.M34Find.find { splits := 0 } r.unknowns gs).1 with
    | .excluded .. => none
    | _ => some w.steps

/-- The sides of step M40. -/
def sides : List Nat := (List.range 17).map (2 ^ · - 1)

/-- One of the ways, with what it does. The baseline of step M34 begins with step M30's finder again, so its steps before the stop come on top. -/
inductive Way where
  | turns (b : Budget) (pre : Nat)
  | boxes (total : Nat)
  /-- Step M34's 20 splits, with this many simplex steps after step M30's stop. -/
  | splits (steps : Nat)
  /-- Step M34's 20 splits with 2,000 steps in all. -/
  | full
  /-- Step M30's finder, whose time and steps are taken away from those of the last two. -/
  | stop
  deriving Inhabited

def Way.name : Way → String
  | .turns b pre => s!"turns-{pre}-{b.total}"
  | .boxes total => s!"boxes-{total}"
  | .splits steps => s!"splits-{steps}"
  | .full => "full"
  | .stop => "stop"

/-- A number tried costs 1. A step of `dive` costs 15 and one of step M34's finder 36, the ratios of the times in step M40. -/
def allWays : Array Way :=
  ([30000, 3000].flatMap fun total => ([0, 20, 200, 2000].map fun pre => Way.turns { total } pre) ++ [.boxes total, .splits (total / 36)]).toArray ++ #[.full, .stop]

@[noinline] def Way.proposer (before : Nat) : Way → Proposer
  | .turns b pre => M49Turns.proposer b sides pre
  | .boxes total => M40Point.boxes sides total
  | .splits steps => M40Point.splits { pivots := before + steps }
  | .full => M40Point.splits {}
  | .stop => M40Point.splits { splits := 0 }

def Way.origin (r : Request) (gs : List Con) (p : Proposal) : Way → String
  | .turns b pre => match (M49Turns.turns b sides pre r.unknowns gs).origin with
    | some .boxes => "boxes"
    | some .dive => "dive"
    | none => "-"
  | w => match p with
    | .numbers _ => (match w with | .boxes _ => "boxes" | _ => "splits")
    | _ => "-"

def open_ (file : String) : IO (Array (Request × List Con × Nat)) := do
  let mut out := #[]
  for s in ← IO.FS.lines file do
    let r ← IO.ofExcept (readRequest s)
    let gs ← IO.ofExcept r.rows
    if let some steps := stops r gs then out := out.push (r, gs, steps)
  return out

def list (y : List Nat) : String := ",".intercalate (y.map toString)

def replay (file : String) : IO Unit := do
  for (r, gs, before) in ← open_ file do
    for w in allWays do
      let (p, e) := w.proposer before r.unknowns gs
      let (word, ys) := match p with
        | .numbers y => ("numbers", list y)
        | .ended => ("ended", "-")
        | .spent => ("spent", "-")
      IO.println ("\t".intercalate [r.name, (r.value.map toString).getD "any", w.name, word, w.origin r gs p, toString e.tried, toString e.steps,
        toString e.splits, r.judge p, ys])

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

@[noinline] def timed {α : Type} (f : Unit → α) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let _ ← force f
  let t1 ← IO.monoNanosNow
  return t1 - t0

def median (xs : Array Nat) : Nat := (xs.qsort (· < ·))[xs.size / 2]!

/-- **From the term to a checked result**: the rows are read off, the search runs, and the term checks its numbers. -/
def Request.answered (r : Request) (p : Proposer) : Bool :=
  match r.value with
  | some v => (recoverValue p .nil r.term (.ofNat v)).isFound
  | none => (recoverAny p .nil r.term).isFound

def time (file : String) (repeats : Nat) : IO Unit := do
  for (r, _, before) in ← open_ file do
    let mut all := allWays.map fun _ => (#[] : Array Nat)
    for k in List.range repeats do
      for i in if k % 2 = 0 then List.range allWays.size else (List.range allWays.size).reverse do
        let t ← timed fun _ => r.answered (allWays[i]!.proposer before)
        all := all.modify i (·.push t)
    IO.println ("\t".intercalate ([r.name, (r.value.map toString).getD "any"] ++ all.toList.map fun xs => toString (median xs)))

/-- Numbers from outside. -/
def supplied (file : String) : IO Unit := do
  for s in ← IO.FS.lines file do
    let [name, value, n, rows, ys] := s.splitOn "\t" | throw (.userError s)
    let r ← IO.ofExcept (readRequest ("\t".intercalate [name, value, n, rows]))
    let y ← IO.ofExcept ((ys.splitOn ",").mapM number)
    IO.println s!"{name}\tsupplied\t{r.judge (.numbers y)}"

end M49Measure

open M49Measure in
def main (args : List String) : IO Unit := do
  match args with
  | ["replay", file] => replay file
  | ["time", file, repeats] => time file (← IO.ofExcept (number repeats))
  | ["supplied", file] => supplied file
  | ["ways"] => for w in allWays do IO.println w.name
  | _ => throw (.userError "m49 replay FILE | m49 time FILE REPEATS | m49 supplied FILE | m49 ways")
