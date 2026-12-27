import Cleap.Bridge.M142Edits

/-!
# The measurement of step M142 (doc/TASK-LEAN-AFTER-1033.md, M142)

`m142 FILE LIMIT TIMES` answers each stream of FILE in all ways of `PROTOCOL.md`, and prints a line for each stream and rate. `m142 trace FILE LIMIT` prints what happens at each moment.
`m142 hold FILE WAY COPIES` keeps the states of all requests at their start and prints how much the process grew.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (check)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge.M53Mixed (run)
open Cleap.Bridge.M125Lazy (Edit)
open Cleap.Bridge.M142Edits

namespace M142Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

structure Stream where
  name : String
  unknowns : Nat
  start : List Row
  edits : List (String × Edit)

def readEdit (s : String) : Except String (String × Edit) := do
  match s.splitOn "@" with
  | [kind, "add", r] => return (kind, .add (← readRow r))
  | [kind, "drop", i] => return (kind, .drop (← number i))
  | [kind, "put", i, r] => return (kind, .put (← number i) (← readRow r))
  | _ => throw s

def readStream (s : String) : Except String Stream := do
  let name :: n :: start :: edits := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (start.splitOn ";").mapM readRow, ← edits.mapM readEdit⟩

def order (n : Nat) : List Nat := List.range' 1 (n - 1)

def ways : Array (String × Keep) := #[("fresh", .fresh), ("names", .names), ("how", .how), ("both", .both)]

/-- Someone asks at one moment in so many, 0 for never. The start is moment 0. -/
def rates : List (String × Nat) := [("0", 0), ("10", 10), ("100", 1)]

/-- The number of the stream moves the moments, so that all moments are asked for about equally often. -/
def asks (every j i : Nat) : Bool := every != 0 && (j + i) % every == 0

variable {limit n : Nat} {order : List Nat} {rows : List Row}

/-- **What the one who asks does with a derivation**: step M23's check, on the rows of the moment. -/
def replays (d : Option (Cleap.Bridge.M114Keep.Good n rows)) : Nat := match d with
  | some g => if check n (consOf rows) g.1 = none then 1 else 0
  | none => 0

/-- The replies of a stream, folded into a number, so that nothing is left out. -/
def go (keep : Keep) (every j : Nat) : List (String × Edit) → Nat → {rows : List Row} → State limit n order rows → Nat → Nat
  | [], _, _, _, sum => sum
  | (_, e) :: es, i, _, st, sum =>
    let (st, d) := turn keep (asks every j i) e st
    go keep every j es (i + 1) st (sum + st.gone.toNat + replays d)

def whole (keep : Keep) (every limit j : Nat) (s : Stream) : Nat :=
  let (st, d) := start keep (asks every j 0) limit s.unknowns (M142Measure.order s.unknowns) s.start
  go keep every j s.edits 1 st (st.gone.toNat + replays d)

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

def timed {α : Type} (f : Unit → α) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let _ ← force f
  return (← IO.monoNanosNow) - t0

def counted {α : Type} (f : Unit → α) : IO Nat := do
  let t0 ← IO.getNumHeartbeats
  let _ ← force f
  return (← IO.getNumHeartbeats) - t0

def median (xs : List Nat) : Nat := (xs.toArray.qsort (· < ·))[xs.length / 2]?.getD 0

def measure (limit times j : Nat) (s : Stream) : IO Unit := do
  for (rate, every) in rates do
    let mut ts : Array (List Nat) := ways.map fun _ => []
    for turn in List.range times do
      for k in List.range ways.size do
        let at_ := (k + turn) % ways.size
        if h : at_ < ways.size then
          let t ← timed fun _ => whole ways[at_].2 every limit j s
          ts := ts.modify at_ (t :: ·)
    let objects ← ways.toList.mapM fun w => counted fun _ => whole w.2 every limit j s
    IO.println ("\t".intercalate ([s.name, rate] ++ ts.toList.map (toString ∘ median) ++ objects.map toString))

/-! ## What happens -/

/-- What is known: nothing, a contradiction without evidence, names, a derivation, or both. -/
def known : State limit n order rows → String
  | .quiet _ => "."
  | .bare _ => "b"
  | .known (.names _) => "n"
  | .known (.how _) => "h"
  | .known (.both ..) => "2"

/-- The reply to the one who asks: nobody asks, there is no contradiction, a derivation, or none although there is a contradiction. -/
def answer (asked : Bool) (st : State limit n order rows) (d : Option (Cleap.Bridge.M114Keep.Good n rows)) : IO String := do
  unless asked do
    if d.isSome then throw (.userError "a derivation that nobody asked for")
    return "-"
  match st.gone, d with
  | false, none => return "."
  | false, some _ => throw (.userError "a derivation without a contradiction")
  | true, none => return "x"
  | true, some g => if check n (consOf rows) g.1 = none then return s!"p{g.1.lines.length}" else throw (.userError "a derivation is refused")

/-- Whether step M53 runs on all rows for the reply without a derivation. -/
def runs (st : State limit n order rows) (e : Edit) : Bool := match st with
  | .known k => (k.turn e).isNone
  | _ => true

/-- A line for each stream, rate and way. For each moment: what is known, `r` for a run on all rows or `k` for a kept one, and the answer. Then the classes of the edits. -/
def trace (limit j : Nat) (s : Stream) : IO Unit := do
  for (rate, every) in rates do
    for (name, keep) in ways do
      let rec loop {limit n : Nat} {order : List Nat} {rows : List Row} (es : List (String × Edit)) (i : Nat) (st : State limit n order rows) (out : List String) : IO (List String) := do
        match es with
        | [] => return out.reverse
        | (_, e) :: es =>
          let r := runs st e
          let (st, d) := turn keep (asks every j i) e st
          loop es (i + 1) st (s!"{known st}{if r then "r" else "k"}{← answer (asks every j i) st d}" :: out)
      let (st, d) := start keep (asks every j 0) limit s.unknowns (M142Measure.order s.unknowns) s.start
      let out ← loop s.edits 1 st [s!"{known st}r{← answer (asks every j 0) st d}"]
      IO.println ("\t".intercalate [s.name, rate, name, " ".intercalate out, " ".intercalate (s.edits.map (·.1))])

/-! ## Memory -/

structure Held where
  {limit n : Nat}
  {order : List Nat}
  {rows : List Row}
  st : State limit n order rows

def resident : IO Nat := do
  let text ← IO.FS.readFile "/proc/self/statm"
  let some pages := (text.splitOn " ")[1]?.bind (·.toNat?) | throw (.userError "statm")
  return pages * 4096

/-- The numbers in rows and lines that are kept. -/
def numbers : State limit n order rows → Nat
  | .known k => match k with
    | .names a => named a
    | .how s => shape s
    | .both a s => named a + shape s
  | _ => 0
where
  named (a : Cleap.Bridge.M125Lazy.Asked n rows) : Nat := (a.needed.map fun p => p.2.1.length + 2).sum
  shape (s : Short n rows) : Nat := s.places.length + (s.kept.rows.map fun c => c.cs.length + 1).sum + (s.kept.how.lines.map fun l => l.says.1.length + 1).sum

/-- `WAY` is one of `ways`, or `nothing` to do the same and keep nothing. `both` keeps both from the start here, as if someone had asked. -/
def hold (streams : Array Stream) (way : String) (copies : Nat) : IO Unit := do
  let keep ← if way == "nothing" then pure Keep.both else match ways.find? (·.1 == way) with
    | some w => pure w.2
    | none => throw (.userError s!"no way: {way}")
  let before ← resident
  let mut held : Array Held := #[]
  let mut gone := 0
  let mut size := 0
  for _ in List.range copies do
    for s in streams do
      let st ← force fun _ => (start keep (keep == .both) 200 s.unknowns (M142Measure.order s.unknowns) s.start).1
      if st.gone then
        gone := gone + 1
        if way != "nothing" then held := held.push ⟨st⟩; size := size + numbers st
  let after ← resident
  IO.println s!"{way}\t{gone}\t{after - before}\t{size}\t{held.size}"

def main (args : List String) : IO Unit := do
  let streams := fun (file : String) => do (← IO.FS.lines file).mapM fun t => IO.ofExcept (readStream t)
  let numeral := fun (s : String) => IO.ofExcept (number s)
  match args with
  | ["trace", file, limit] => for (s, j) in (← streams file).zipIdx do trace (← numeral limit) j s
  | ["hold", file, way, copies] => hold (← streams file) way (← numeral copies)
  | [file, limit, times] => for (s, j) in (← streams file).zipIdx do measure (← numeral limit) (← numeral times) j s
  | _ => throw (.userError "m142 FILE LIMIT TIMES | m142 trace FILE LIMIT | m142 hold FILE WAY COPIES")

end M142Measure

def main := M142Measure.main
