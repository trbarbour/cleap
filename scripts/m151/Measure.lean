import Cleap.Bridge.M151Names

/-!
# The measurement of step M151 (doc/TASK-LEAN-AFTER-1147.md, M151)

`m151 FILE LIMIT TIMES` answers each stream of FILE in all ways of `PROTOCOL.md`, and prints a line for each stream and rate. `m151 trace FILE LIMIT` prints what happens at each moment.
`m151 hold FILE WAY 0|1 COPIES` keeps the states of all requests at their start and prints how much the process grew.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (check Rule)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge.M53Mixed (run)
open Cleap.Bridge.M125Lazy (Edit Asked)
open Cleap.Bridge.M114Keep (Good)
open Cleap.Bridge.M142Edits (Keep Short)
open Cleap.Bridge

namespace M151Measure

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

/-- **A way to go through edits.** The states are its own, but the type of a derivation is the same for all: step M23's check accepts it for the rows of the moment. -/
structure Way where
  name : String
  State : (limit n : Nat) → (order : List Nat) → (rows : List Row) → Type
  start : (wanted : Bool) → (limit n : Nat) → (order : List Nat) → (rows : List Row) → State limit n order rows × Option (Good n rows)
  turn : {limit n : Nat} → {order : List Nat} → {rows : List Row} → (wanted : Bool) → (e : Edit) → State limit n order rows → State limit n order (e.on rows) × Option (Good n (e.on rows))
  gone : {limit n : Nat} → {order : List Nat} → {rows : List Row} → State limit n order rows → Bool
  /-- What is known: nothing (`.`), a contradiction (`b`), an outcome (`o`), names (`n`), a derivation (`h`), or both (`2`). -/
  known : {limit n : Nat} → {order : List Nat} → {rows : List Row} → State limit n order rows → String
  /-- Whether step M53 runs on all rows for the reply without a derivation. -/
  runs : {limit n : Nat} → {order : List Nat} → {rows : List Row} → State limit n order rows → Edit → Bool
  /-- Whether the derivation that is kept is still one after the edit. Otherwise the next one is new. -/
  carries : {limit n : Nat} → {order : List Nat} → {rows : List Row} → State limit n order rows → Edit → Bool
  /-- The names and the derivation that are kept. -/
  names : {limit n : Nat} → {order : List Nat} → {rows : List Row} → State limit n order rows → Option (Asked n rows)
  short : {limit n : Nat} → {order : List Nat} → {rows : List Row} → State limit n order rows → Option (Short n rows)

/-- Step M142's ways. -/
def old (name : String) (keep : Keep) : Way where
  name
  State := M142Edits.State
  start := M142Edits.start keep
  turn := M142Edits.turn keep
  gone := M142Edits.State.gone
  known
    | .quiet _ => "."
    | .bare _ => "b"
    | .known (.names _) => "n"
    | .known (.how _) => "h"
    | .known (.both ..) => "2"
  runs st e := match st with
    | .known k => (k.turn e).isNone
    | _ => true
  carries st e := match st with
    | .known (.how s) | .known (.both _ s) => (s.turn e).isSome
    | _ => false
  names
    | .known (.names a) | .known (.both a _) => some a
    | _ => none
  short
    | .known (.how s) | .known (.both _ s) => some s
    | _ => none

/-- Those of this step. -/
def new (name : String) (way : M151Names.Way) : Way where
  name
  State := M151Names.State
  start := M151Names.start way
  turn := M151Names.turn way
  gone := M151Names.State.gone
  known
    | .quiet _ => "."
    | .known (.outcome _) => "o"
    | .known (.names _) => "n"
    | .known (.both ..) => "2"
  runs st e := match st with
    | .known k => (k.turn e).isNone
    | _ => true
  carries st e := match st with
    | .known (.both _ s) => (s.turn e).isSome
    | _ => false
  names
    | .known (.names a) | .known (.both a _) => some a
    | _ => none
  short
    | .known (.both _ s) => some s
    | _ => none

def ways : Array Way :=
  #[old "fresh" .fresh, old "names" .names, old "how" .how, old "both" .both, new "regain" ⟨false, false⟩, new "shared" ⟨false, true⟩, new "late" ⟨true, false⟩]

/-- Someone asks at one moment in so many, 0 for never. The start is moment 0. -/
def rates : List (String × Nat) := [("0", 0), ("10", 10), ("100", 1)]

/-- The number of the stream moves the moments, so that all moments are asked for about equally often. -/
def asks (every j i : Nat) : Bool := every != 0 && (j + i) % every == 0

variable {limit n : Nat} {order : List Nat} {rows : List Row}

/-- **What the one who asks does with a derivation**: step M23's check, on the rows of the moment. -/
def replays (d : Option (Good n rows)) : Nat := match d with
  | some g => if check n (consOf rows) g.1 = none then 1 else 0
  | none => 0

/-- The replies of a stream, folded into a number, so that nothing is left out. -/
def go (w : Way) (every j : Nat) : List (String × Edit) → Nat → {rows : List Row} → w.State limit n order rows → Nat → Nat
  | [], _, _, _, sum => sum
  | (_, e) :: es, i, _, st, sum =>
    let (st, d) := w.turn (asks every j i) e st
    go w every j es (i + 1) st (sum + (w.gone st).toNat + replays d)

def whole (w : Way) (every limit j : Nat) (s : Stream) : Nat :=
  let (st, d) := w.start (asks every j 0) limit s.unknowns (M151Measure.order s.unknowns) s.start
  go w every j s.edits 1 st ((w.gone st).toNat + replays d)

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
          let t ← timed fun _ => whole ways[at_] every limit j s
          ts := ts.modify at_ (t :: ·)
    let objects ← ways.toList.mapM fun w => counted fun _ => whole w every limit j s
    IO.println ("\t".intercalate ([s.name, rate] ++ ts.toList.map (toString ∘ median) ++ objects.map toString))

/-! ## What happens -/

/-- The reply to the one who asks: nobody asks, there is no contradiction, a derivation, or none although there is a contradiction. -/
def answer (asked gone : Bool) (d : Option (Good n rows)) : IO String := do
  unless asked do
    if d.isSome then throw (.userError "a derivation that nobody asked for")
    return "-"
  match gone, d with
  | false, none => return "."
  | false, some _ => throw (.userError "a derivation without a contradiction")
  | true, none => return "x"
  | true, some g => if check n (consOf rows) g.1 = none then return s!"p{g.1.lines.length}" else throw (.userError "a derivation is refused")

def size (c : Int) : Nat := if c = 0 then 0 else Nat.log2 c.natAbs + 1

/-- The bits of the largest number in rows. -/
def bits (rs : List Row) : Nat := rs.foldl (fun m r => r.1.foldl (fun m c => max m (size c)) (max m (size r.2))) 0

/-- The bits of the largest factor or divisor. -/
def operands : Rule → Nat
  | .sum ps => ps.foldl (fun m p => max m (size p.1)) 0
  | .div d _ => size d

/-- What is kept of a derivation: the largest number in it, in bits, with its rows, its factors and its divisors; the same in the rows of the names; and `k` for one that comes from the moment before, `n` for a new one. -/
def grown (a : Option (Asked n rows)) (s : Option (Short n rows)) (carried : Bool) : String := match s with
  | none => ""
  | some s =>
    let rows := bits (s.kept.rows.map (fun c => (c.cs, c.k)) ++ s.kept.how.lines.map (·.says))
    s!"/{s.kept.how.lines.foldl (fun m l => max m (operands l.how)) rows}/{bits ((a.map (·.needed.map (·.2))).getD [])}/{if carried then "k" else "n"}"

/-- A line for each stream, rate and way. For each moment: what is known, `r` for a run on all rows or `k` for a kept one, the answer, and the bits of the evidence. Then the classes of the edits. -/
def trace (limit j : Nat) (s : Stream) : IO Unit := do
  for (rate, every) in rates do
    for w in ways do
      let rec loop {limit n : Nat} {order : List Nat} {rows : List Row} (es : List (String × Edit)) (i : Nat) (st : w.State limit n order rows) (out : List String) : IO (List String) := do
        match es with
        | [] => return out.reverse
        | (_, e) :: es =>
          let r := w.runs st e
          let c := w.carries st e
          let (st, d) := w.turn (asks every j i) e st
          loop es (i + 1) st (s!"{w.known st}{if r then "r" else "k"}{← answer (asks every j i) (w.gone st) d}{grown (w.names st) (w.short st) c}" :: out)
      let (st, d) := w.start (asks every j 0) limit s.unknowns (M151Measure.order s.unknowns) s.start
      let out ← loop s.edits 1 st [s!"{w.known st}r{← answer (asks every j 0) (w.gone st) d}{grown (w.names st) (w.short st) false}"]
      IO.println ("\t".intercalate [s.name, rate, w.name, " ".intercalate out, " ".intercalate (s.edits.map (·.1))])

/-! ## Memory -/

structure Held (way : Way) where
  {limit n : Nat}
  {order : List Nat}
  {rows : List Row}
  st : way.State limit n order rows

def resident : IO Nat := do
  let text ← IO.FS.readFile "/proc/self/statm"
  let some pages := (text.splitOn " ")[1]?.bind (·.toNat?) | throw (.userError "statm")
  return pages * 4096

/-- `WAY` is one of `ways`, or `nothing` to do the same and keep nothing. With `asked` someone has asked at the start. -/
def hold (streams : Array Stream) (way : String) (asked : Bool) (copies : Nat) : IO Unit := do
  let some w := ways.find? (·.name == if way == "nothing" then "regain" else way) | throw (.userError s!"no way: {way}")
  let before ← resident
  let mut held : Array (Held w) := #[]
  let mut gone := 0
  for _ in List.range copies do
    for s in streams do
      let st ← force fun _ => (w.start asked 200 s.unknowns (M151Measure.order s.unknowns) s.start).1
      if w.gone st then
        gone := gone + 1
        if way != "nothing" then held := held.push ⟨st⟩
  let after ← resident
  IO.println s!"{way}\t{if asked then 1 else 0}\t{gone}\t{after - before}\t{held.size}"

def main (args : List String) : IO Unit := do
  let streams := fun (file : String) => do (← IO.FS.lines file).mapM fun t => IO.ofExcept (readStream t)
  let numeral := fun (s : String) => IO.ofExcept (number s)
  match args with
  | ["trace", file, limit] => for (s, j) in (← streams file).zipIdx do trace (← numeral limit) j s
  | ["hold", file, way, asked, copies] => hold (← streams file) way (asked == "1") (← numeral copies)
  | [file, limit, times] => for (s, j) in (← streams file).zipIdx do measure (← numeral limit) (← numeral times) j s
  | _ => throw (.userError "m151 FILE LIMIT TIMES | m151 trace FILE LIMIT | m151 hold FILE WAY 0|1 COPIES")

end M151Measure

def main := M151Measure.main
