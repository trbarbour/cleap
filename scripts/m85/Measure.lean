import Cleap.Bridge.M21Client
import Cleap.Bridge.M85Work

/-!
# The measurement of step M85 (doc/TASK-LEAN-AFTER-811.md, M85)

`m85 FILE WAY FACTS DIVISORS [ROUNDS PIVOTS ARCHIVE]` runs one finder on each request of FILE (the form of `scripts/m30/cases.py`, any value), on the rows that
Lean builds from the original term. DIVISORS is an allowance for each of the two parts. WAY is

- `m63`, the finder of `M63Joined`,
- `m75` and `m51`, the finders of `M75Once` and `M51Retire`, which have no limit for divisors,
- `model`, the twin of `M85Work`, whose bill is printed as well.

A line of the output: the name, nanoseconds, the reply, the reported rounds, simplex steps and divisors (or `-`), why a divisor was left out in each part (or
`-`), and for `model` the eight counts of each part. **`mark` is called before each request**, so that a tool which looks at the compiled program from outside
can tell the requests apart.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply)
open Cleap.Bridge

namespace M85Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

structure Request where
  name : String
  unknowns : Nat
  guards : Guards

def readRequest (s : String) : Except String Request := do
  let [name, "any", n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

inductive Way where
  | m63 | m75 | m51 | model

def Way.read : String → Except String Way
  | "m63" => .ok .m63
  | "m75" => .ok .m75
  | "m51" => .ok .m51
  | "model" => .ok .model
  | s => .error s!"not a way: {s}"

def showReply {n : Nat} {gs : List Con} : M51Retire.Found n gs → String
  | .replied (.excluded D _) => s!"excluded {D.lines.length}"
  | .replied (.point y ..) => s!"point {y}"
  | .replied (.stopped (.refused _)) => "stopped refused"
  | .replied (.stopped .rounds) => "stopped rounds"
  | .replied (.stopped .pivots) => "stopped pivots"
  | .replied (.stopped .facts) => "stopped facts"
  | .replied (.stopped .closed) => "stopped closed"
  | .archive => "stopped archive"

def showLeft : Option M63Joined.Left → String
  | some ⟨.exhausted, _⟩ => "exhausted"
  | some ⟨.skipped, _⟩ => "skipped"
  | none => "-"

def showCost (c : M85Work.Cost) : String :=
  ",".intercalate ([c.tables, c.pivots, c.cells, c.points, c.offers, c.divisors, c.replays, c.lines].map toString)

/-- What is printed of a run, all but the time. -/
def shown (n : Nat) (gs : List Con) (r : M63Joined.Found n gs × M63Joined.Used × Option (M63Joined.Done (M51Retire.Found n gs) M51Retire.State)) : List String :=
  let (found, u, last) := r
  let (reply, left) := match found, last with
    | .whole f, some e => (showReply f, showLeft e.left)
    | .whole f, none => (showReply f, "-")
    | .short _ (some why), some e => (showReply (n := n) (gs := gs) (.replied (.stopped why)), showLeft e.left)
    | .short _ (some why), none => (showReply (n := n) (gs := gs) (.replied (.stopped why)), "-")
    | .short _ none, some e => ("stopped archive", showLeft e.left)
    | .short _ none, none => ("stopped archive", "-")
  [reply, s!"{u.rounds},{u.pivots},{u.divisors}", if last.isSome then "second" else "first", left]

def shown₅₁ (n : Nat) (gs : List Con) (r : M75Once.Result n gs) : List String :=
  [showReply r.1, s!"{r.2.1.rounds},{r.2.1.pivots},-", if r.2.2.isSome then "second" else "first", "-"]

/-- One mark in the compiled program for each request. -/
@[noinline] def mark (r : Request) : IO Unit := do
  if r.guards.length = 1000000 then IO.println "a million guards"

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

def timed {α : Type} (r : Request) (f : Unit → α) : IO (α × Nat) := do
  mark r
  let t0 ← IO.monoNanosNow
  let x ← force f
  let t1 ← IO.monoNanosNow
  mark r
  return (x, t1 - t0)

def run (way : Way) (lim : M63Joined.Limits) (r : Request) : IO Unit := do
  let (n, gs) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let (fields, t) ← match way with
    | .m63 => let (x, t) ← timed r fun _ => M63Joined.find n gs lim; pure (shown n gs x, t)
    | .m75 => let (x, t) ← timed r fun _ => M75Once.find lim.toLimits n gs; pure (shown₅₁ n gs x, t)
    | .m51 => let (x, t) ← timed r fun _ => M51Retire.find lim.toLimits n gs; pure (shown₅₁ n gs x, t)
    | .model =>
      let ((x, b), t) ← timed r fun _ => M85Work.find n gs lim
      pure (shown n gs x ++ [showCost b.first, (b.second.map showCost).getD "-"], t)
  IO.println ("\t".intercalate (r.name :: toString t :: fields))

end M85Measure

open M85Measure in
def main (args : List String) : IO Unit := do
  let file :: way :: facts :: divisors :: more := args | throw (.userError "FILE m63|m75|m51|model FACTS DIVISORS [ROUNDS PIVOTS ARCHIVE]")
  let way ← IO.ofExcept (Way.read way)
  let facts ← IO.ofExcept (number facts)
  let divisors ← IO.ofExcept (number divisors)
  let lim : M63Joined.Limits := { facts, divisors, second := some divisors }
  let lim ← match ← IO.ofExcept (more.mapM number) with
    | [] => pure lim
    | [rounds, pivots, archive] => pure { lim with rounds, pivots, archive }
    | _ => throw (.userError "three more limits")
  for s in ← IO.FS.lines file do run way lim (← IO.ofExcept (readRequest s))
