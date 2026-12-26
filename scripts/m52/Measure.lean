import Cleap.Bridge.M21Client
import Cleap.Bridge.M52Norm

/-!
# The measurement of step M52 (doc/TASK-LEAN-AFTER-654.md, M52)

`m52 replies FILE LIMIT` takes out all unknowns of each request of FILE but the first, in every order, on the rows that Lean builds from the original term, in five
ways: step M35's driver (`plain`), step M42's rules `simple` and `pointwise`, and step M52's `normal` and `around` with `pointwise`. FILE, LIMIT and the lines of the
output are as in step M42 (`scripts/m42/Measure.lean`).

`m52 times FILE LIMIT TIMES` makes the same runs without output and prints how long each way took.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M52Norm

namespace M52Measure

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
  let [name, n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

/-- Every order of the list, in the order of the dictionary. -/
def orders : (fuel : Nat) → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _, [] => [[]]
  | fuel + 1, xs => xs.flatMap fun x => (orders fuel (xs.erase x)).map (x :: ·)

def commas {α : Type} [ToString α] (xs : List α) : String := ",".intercalate (xs.map toString)

def showRow (r : Row) : String := s!"{commas r.1}:{r.2}"

def showStop : Cleap.Bridge.M35Chain.Stop → List String
  | .unsupported x after w => ["unsupported", commas [x, after, w.row], toString w.coefficient]
  | .rows x after needed => ["rows", commas [x, after], toString needed]
  | .absent x after => ["absent", commas [x, after]]

def showDone (counts : List (Nat × Nat)) (out : List Row) (lift : List Nat → List Nat) : List String :=
  let point := (List.range 61).find? fun v => out.all fun row => decide (Cleap.Bridge.M29Range.value row [v] ≤ 0)
  ["done", commas (counts.map fun c => s!"{c.1}/{c.2}"), ";".intercalate (out.map showRow), point.elim "-" fun v => commas (lift [v])]

/-- Step M35's driver, and step M52's with four cleaners. The first two of these are step M42's rules. -/
def cleaners : List (String × Cleaner) := [("simple", ofRule Cleap.Bridge.M42Thin.simple), ("pointwise", ofRule Cleap.Bridge.M42Thin.pointwise), ("normal", normal Cleap.Bridge.M42Thin.pointwise),
  ("around", around Cleap.Bridge.M42Thin.pointwise)]

def rowsOfRequest (r : Request) : IO (Nat × List Row) := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  return (n, rows)

def replies (limit : Nat) (r : Request) : IO Unit := do
  let (n, rows) ← rowsOfRequest r
  for order in orders n ((List.range n).drop 1) do
    let say (rule : String) (reply : List String) : IO Unit := IO.println ("\t".intercalate ([r.name, commas order, rule] ++ reply))
    say "plain" (match Cleap.Bridge.M35Chain.run limit n order rows with
      | .ok r => showDone ((rows.length :: r.chain.counts).map fun k => (k, k)) r.out r.chain.lift
      | .error s => showStop s)
    for (name, c) in cleaners do
      say name (match Cleap.Bridge.M52Norm.run c limit n order rows with
        | .ok r => showDone r.counts r.out r.chain.lift
        | .error s => showStop s)

/-- What a run ends with, small enough to add up. So nothing of the run can be left out by the compiler. -/
def size (reply : Except Cleap.Bridge.M35Chain.Stop (List Row)) : Nat := match reply with
  | .ok out => out.length + 1
  | .error _ => 0

/-- Nanoseconds for all orders of all requests in one way, and the sum of the sizes. -/
def timed (all : Array (Nat × List Row × List (List Nat))) (f : Nat → List Nat → List Row → Nat) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  let mut sum := 0
  for (n, rows, os) in all do
    for order in os do sum := sum + f n order rows
  return ((← IO.monoNanosNow) - start, sum)

/-- Each way in turn, `times` times. A line: the way, the runs, the sum, and the nanoseconds of each time. -/
def times (limit times : Nat) (rs : List Request) : IO Unit := do
  let all ← rs.toArray.mapM fun r => do
    let (n, rows) ← rowsOfRequest r
    return (n, rows, orders n ((List.range n).drop 1))
  let runs := all.foldl (fun k x => k + x.2.2.length) 0
  let ways : List (String × (Nat → List Nat → List Row → Nat)) :=
    ("plain", fun n order rows => size ((Cleap.Bridge.M35Chain.run limit n order rows).map (·.out))) ::
    cleaners.map fun (name, c) => (name, fun n order rows => size ((Cleap.Bridge.M52Norm.run c limit n order rows).map (·.out)))
  let mut found := ways.map fun _ => (0, ([] : List Nat))
  for _ in List.range times do
    let now ← ways.mapM fun w => timed all w.2
    found := (found.zip now).map fun ((_, ts), (t, s)) => (s, t :: ts)
  for ((name, _), (sum, ts)) in ways.zip found do
    IO.println ("\t".intercalate ([name, toString runs, toString sum] ++ ts.reverse.map toString))

end M52Measure

def main (args : List String) : IO Unit := do
  let (mode, file, limit, rest) ← match args with
    | mode :: file :: limit :: rest => pure (mode, file, ← IO.ofExcept (M52Measure.number limit), rest)
    | _ => throw (.userError "m52 replies FILE LIMIT, or m52 times FILE LIMIT TIMES")
  let rs ← (← IO.FS.lines file).toList.mapM fun s => IO.ofExcept (M52Measure.readRequest s)
  match mode, rest with
  | "replies", [] => rs.forM (M52Measure.replies limit)
  | "times", [k] => M52Measure.times limit (← IO.ofExcept (M52Measure.number k)) rs
  | _, _ => throw (.userError "m52 replies FILE LIMIT, or m52 times FILE LIMIT TIMES")
