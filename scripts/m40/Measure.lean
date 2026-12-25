import Cleap.Bridge.M21Client
import Cleap.Bridge.M40Point

/-!
# The measurement of step M40 (doc/TASK-LEAN-AFTER-625.md, M40)

The requests are those of step M34, and the rows are built by Lean from the original term.

* `m40 replay FILE`: for each request that step M30's finder leaves open, one line for each search. The fields are the name, the value, the search, the
  proposal, splits, simplex steps, numbers tried, what the term says, and the numbers proposed. The searches: `split0`, `split1` and `split20` (step M34's
  finder, and `split0` is step M30's), `dive` (up to 20 splits, the simplex method alone), `boxes` (no splits, up to 100,000 numbers), `turns` (the boxes
  for 200 numbers, then `split20`), and the boxes with as much work as a search with splits: `equal1` and `equal36` for the steps of `split20` after step
  M30's stop, `equal15` for those of `dive`.
* `m40 dropped FILE`: for each of those requests and each guard, `dive` on the rows without that guard, and what the original term says of its numbers.
* `m40 time FILE REPEATS`: for the same requests, microseconds of step M30's finder, of each search after it, and of the check on the term. The order of
  the searches turns round with each repeat. Each number is the median of the repeats, in nanoseconds.
  The check has the first numbers that `split20`, `dive` or `boxes` finds, and `-` where none of them finds any.
-/

open Cleap.Source (Ty Tm)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round (Row)
open Cleap.Bridge.M40Point

namespace M40Measure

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

/-- The sides of step M21, and on to 65,535. So the boxes end by their work, and not because a solution is far away. -/
def sides : List Nat := (List.range 17).map (2 ^ · - 1)
def limit : Nat := 100000

def line (r : Request) (search : String) (p : Proposal) (w : Effort) : String :=
  let (word, ys) := match p with
    | .numbers y => ("numbers", ",".intercalate (y.map toString))
    | .ended => ("ended", "-")
    | .spent => ("spent", "-")
  "\t".intercalate [r.name, (r.value.map toString).getD "any", search, word, toString w.splits, toString w.steps, toString w.tried, r.judge p, ys]

def open_ (file : String) : IO (Array (Request × List Con × Nat)) := do
  let mut out := #[]
  for s in ← IO.FS.lines file do
    let r ← IO.ofExcept (readRequest s)
    let gs ← IO.ofExcept r.rows
    if let some steps := stops r gs then out := out.push (r, gs, steps)
  return out

/-- **The boxes for a few numbers, then the splits**, each with its own budget. -/
def turns : Proposer := orThen (boxes sides 200) (splits {})

/-- The rates of `equal1`, `equal36` and `equal15`. The first counts a simplex step as one number tried, which is less than its share: both visit every row
once. The others are the ratios of the times on the sets of step M34 (`summary.py times`). -/
def replay (file : String) : IO Unit := do
  for (r, gs, before) in ← open_ file do
    let n := r.unknowns
    let put := fun (name : String) (p : Proposer) => do
      let (q, w) := p n gs
      IO.println (line r name q w)
      return w.steps
    let _ ← put "split0" (splits { splits := 0 })
    let _ ← put "split1" (splits { splits := 1 })
    let all ← put "split20" (splits {})
    let _ ← put "dive" (dive 20 2000)
    let _ ← put "boxes" (boxes sides limit)
    let _ ← put "turns" turns
    let _ ← put "equal1" (boxes sides (all - before))
    let _ ← put "equal36" (boxes sides (36 * (all - before)))
    let _ ← put "equal15" (matched 15 sides (dive 20 2000))

def dropped (file : String) : IO Unit := do
  for (r, gs, _) in ← open_ file do
    for i in List.range r.guards.length do
      let (q, w) := dive 20 2000 r.unknowns (gs.eraseIdx i)
      IO.println (line r s!"without {i + 1}" q w)

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

@[noinline] def timed {α : Type} (f : Unit → α) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let _ ← force f
  let t1 ← IO.monoNanosNow
  return t1 - t0

def median (xs : Array Nat) : Nat := (xs.qsort (· < ·))[xs.size / 2]!

/-- The check on the term alone, so that the time is that of the check. -/
def Request.check (r : Request) (y : List Nat) : Bool :=
  match r.value with
  | some v => (recoverValue (given y) .nil r.term (.ofNat v)).isFound
  | none => (recoverAny (given y) .nil r.term).isFound

/-- The searches that are timed. The number comes from a loop, so that the compiler can't use one result for two of them. -/
@[noinline] def timedSearch (which : Nat) : Proposer :=
  match which with
  | 0 => splits { splits := 0 }
  | 1 => splits { splits := 1 }
  | 2 => splits {}
  | 3 => dive 20 2000
  | 4 => boxes sides limit
  | _ => turns

def time (file : String) (repeats : Nat) : IO Unit := do
  for (r, gs, _) in ← open_ file do
    let n := r.unknowns
    -- the first numbers that a search finds and the term accepts, so that no refusal is among the times of the check
    let y := [2, 3, 4].findSome? fun i => match (timedSearch i n gs).1 with
      | .numbers y => if r.check y then some y else none
      | _ => none
    let mut all := (Array.range 7).map fun _ => (#[] : Array Nat)
    for k in List.range repeats do
      for i in if k % 2 = 0 then List.range 7 else (List.range 7).reverse do
        if i < 6 then
          let t ← timed fun _ => timedSearch i n gs
          all := all.modify i (·.push t)
        else if let some y := y then
          let t ← timed fun _ => r.check y
          all := all.modify i (·.push t)
    IO.println ("\t".intercalate ([r.name, (r.value.map toString).getD "any"] ++ all.toList.map fun xs => if xs.isEmpty then "-" else toString (median xs)))

end M40Measure

open M40Measure in
def main (args : List String) : IO Unit := do
  match args with
  | ["replay", file] => replay file
  | ["dropped", file] => dropped file
  | ["time", file, repeats] => time file (← IO.ofExcept (number repeats))
  | _ => throw (.userError "m40 replay FILE | m40 dropped FILE | m40 time FILE REPEATS")
