import Cleap.Bridge.M21Client
import Cleap.Bridge.M89Stop

/-!
# The measurement of step M89 (doc/TASK-LEAN-AFTER-811.md, M89)

    m89 replies DRIVER FILE LIMIT        one line for each request and order
    m89 times DRIVER FILE LIMIT TIMES    one line for each request and way: the nanoseconds of each time, for all orders together

DRIVER is `m52`, with the cleaner `around` and step M42's `pointwise`, or `m53`. All unknowns but the first are taken out, in every order, on the rows that Lean
builds from the original term. A line of FILE is a name, the number of unknowns and the rows. A line of `replies` has the name, the order, and what each way says
(see `Way`): `complete`, `residual`, `rows:NEEDED`, `coefficient`, or `impossible:LINKS`.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M52Norm (Cleaner around)
open Cleap.Bridge.M89Stop

namespace M89Measure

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
  let [name, n, rows] := s.trimAscii.toString.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

/-- Every order of the list, in the order of the dictionary. -/
def orders : (fuel : Nat) → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _, [] => [[]]
  | fuel + 1, xs => xs.flatMap fun x => (orders fuel (xs.erase x)).map (x :: ·)

def rowsOfRequest (r : Request) : IO (Nat × List Row) := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  return (n, rows)

/-- What is printed of a reply. -/
inductive Shown where
  | complete
  | residual
  | rows (needed : Nat)
  | coefficient
  | absent
  | impossible (links : Nat)

def Shown.text : Shown → String
  | .complete => "complete"
  | .residual => "residual"
  | .rows k => s!"rows:{k}"
  | .coefficient => "coefficient"
  | .absent => "absent"
  | .impossible k => s!"impossible:{k}"

/-- So that no run can be left out by the compiler. -/
def Shown.size : Shown → Nat
  | .complete => 1
  | .residual => 2
  | .rows k => k
  | .coefficient => 3
  | .absent => 4
  | .impossible k => k + 5

def ofStop : Cleap.Bridge.M35Chain.Stop → Shown
  | .unsupported .. => .coefficient
  | .rows _ _ needed => .rows needed
  | .absent .. => .absent

def cleaner : Cleaner := around Cleap.Bridge.M42Thin.pointwise

/-- A way: its name, and what it says for a limit, the number of unknowns, an order and the rows. -/
abbrev Way : Type := String × (Nat → Nat → List Nat → List Row → Shown)

def ofReply {R : Cleaner} {n : Nat} {rows : List Row} : Reply R n rows → Shown
  | .complete _ => .complete
  | .impossible d => .impossible d.links
  | .stopped s => ofStop s

/-- `driver` is step M52's. `end` also looks at the rows that are left at the end. `made` and `cleaned` are this step's. -/
def ways52 : List Way := [
  ("driver", fun limit n order rows => match Cleap.Bridge.M52Norm.run cleaner limit n order rows with
    | .ok _ => .complete
    | .error s => ofStop s),
  ("end", fun limit n order rows => match Cleap.Bridge.M52Norm.run cleaner limit n order rows with
    | .ok r => if (look r.out).isSome then .impossible order.length else .complete
    | .error s => ofStop s),
  ("made", fun limit n order rows => ofReply (run .made cleaner limit n order rows)),
  ("cleaned", fun limit n order rows => ofReply (run .cleaned cleaner limit n order rows))]

def ofEnd {m : Nat} {rows : List Row} : Cleap.Bridge.M53Mixed.End m rows → Shown
  | .complete => .complete
  | .residual .. => .residual
  | .wide _ needed => .rows needed
  | .absent _ => .absent

/-- `end` looks at the rows that are left, whatever the end is. `made` is this step's driver. -/
def ways53 : List Way := [
  ("driver", fun limit n order rows => ofEnd (Cleap.Bridge.M53Mixed.run limit n order rows).fin),
  ("end", fun limit n order rows =>
    let o := Cleap.Bridge.M53Mixed.run limit n order rows
    match o.fin with
    | .residual _ _ l _ _ => if (Mixed.lookNeeds l.needs).isSome then .impossible o.taken.length else .residual
    | e => if (look o.out).isSome then .impossible o.taken.length else ofEnd e),
  ("made", fun limit n order rows => match Mixed.run limit n order rows with
    | .reached o => ofEnd o.fin
    | .impossible d => .impossible d.links)]

def replies (ways : List Way) (limit : Nat) (r : Request) : IO Unit := do
  let (n, rows) ← rowsOfRequest r
  for order in orders n ((List.range n).drop 1) do
    IO.println ("\t".intercalate (r.name :: ",".intercalate (order.map toString) :: ways.map fun w => (w.2 limit n order rows).text))

/-- All orders of one request in one way: nanoseconds, and a sum. -/
def timed (limit n : Nat) (rows : List Row) (os : List (List Nat)) (f : Nat → Nat → List Nat → List Row → Shown) : IO (Nat × Nat) := do
  let start ← IO.monoNanosNow
  let mut sum := 0
  for order in os do sum := sum + (f limit n order rows).size
  let stop ← IO.monoNanosNow
  return (stop - start, sum)

/-- Each time goes through all requests, and every second time through the ways in the reverse order. -/
def times (ways : List Way) (limit times : Nat) (rs : List Request) : IO Unit := do
  let all ← rs.toArray.mapM fun r => do
    let (n, rows) ← rowsOfRequest r
    return (r.name, n, rows, orders n ((List.range n).drop 1))
  let mut found : Array (List (Nat × List Nat)) := all.map fun _ => ways.map fun _ => (0, [])
  for t in List.range times do
    for h : i in [0:all.size] do
      let (_, n, rows, os) := all[i]
      let mine := if t % 2 = 0 then ways else ways.reverse
      let now ← mine.mapM fun w => timed limit n rows os w.2
      let now := if t % 2 = 0 then now else now.reverse
      found := found.modify i fun old => (old.zip now).map fun ((_, ts), (ns, s)) => (s, ts ++ [ns])
  for (r, f) in all.toList.zip found.toList do
    for (w, (sum, ts)) in ways.zip f do
      IO.println ("\t".intercalate ([r.1, w.1, toString sum] ++ ts.map toString))

end M89Measure

def usage : String := "m89 replies m52|m53 FILE LIMIT, or m89 times m52|m53 FILE LIMIT TIMES"

def main (args : List String) : IO Unit := do
  let (mode, driver, file, limit, rest) ← match args with
    | mode :: driver :: file :: limit :: rest => pure (mode, driver, file, ← IO.ofExcept (M89Measure.number limit), rest)
    | _ => throw (.userError usage)
  let ways ← match driver with
    | "m52" => pure M89Measure.ways52
    | "m53" => pure M89Measure.ways53
    | _ => throw (.userError usage)
  let rs ← (← IO.FS.lines file).toList.mapM fun s => IO.ofExcept (M89Measure.readRequest s)
  match mode, rest with
  | "replies", [] => rs.forM (M89Measure.replies ways limit)
  | "times", [k] => M89Measure.times ways limit (← IO.ofExcept (M89Measure.number k)) rs
  | _, _ => throw (.userError usage)
