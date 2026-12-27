import Cleap.Bridge.M125Lazy

/-!
# The measurement of step M125 (doc/TASK-LEAN-AFTER-976.md, M125)

`m125 FILE TIMES` answers each stream of FILE in all ways of `PROTOCOL.md`, and prints a line for each stream and way to ask. `m125 trace FILE` prints what happens at each moment.
`m125 hold FILE WAY COPIES` keeps the states of all requests at their start and prints how much the process grew.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M53Mixed (Chain Outcome)
open Cleap.Bridge.M125Lazy

namespace M125Measure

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

def limit : Nat := 200
def order (n : Nat) : List Nat := List.range' 1 (n - 1)

/-! ## Ways -/

structure Way where
  name : String
  start : (limit n : Nat) → (order : List Nat) → (rows : List Row) → State limit n order rows
  step : {limit n : Nat} → {order : List Nat} → {rows : List Row} → (e : Edit) → State limit n order rows → State limit n order (e.on rows)

def again : Way := ⟨"again", State.start, fun e _ => .start _ _ _ (e.on _)⟩
def atOnce : Way := ⟨"eager", fun l n o rows => (State.start l n o rows).forced, eager⟩
def late : Way := ⟨"lazy", State.start, State.turn⟩
def ways : Array Way := #[again, atOnce, late]

/-- After which edits an explanation is asked for. -/
def modes : List (String × Nat) := [("never", 0), ("fourth", 4), ("every", 1)]
def asks (every i : Nat) : Bool := every != 0 && i % every == 0

/-- The replies of a stream, folded into a number, so that nothing is left out: 1 for each "no solution", and the places of the named rows. -/
def go (w : Way) (every : Nat) {limit n : Nat} {order : List Nat} : List (String × Edit) → Nat → {rows : List Row} → State limit n order rows → Nat → Nat
  | [], _, _, _, sum => sum
  | (_, e) :: es, i, _, st, sum =>
    let st := w.step e st
    let sum := sum + st.gone.toNat
    if asks every i then
      let (st, places) := st.explain
      go w every es (i + 1) st (sum + ((places.getD []).foldl (· + ·) 0))
    else go w every es (i + 1) st sum

def whole (w : Way) (every : Nat) (s : Stream) : Nat :=
  let st := w.start limit s.unknowns (order s.unknowns) s.start
  go w every s.edits 1 st st.gone.toNat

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

def measure (times : Nat) (s : Stream) : IO Unit := do
  for (mode, every) in modes do
    let mut ts : Array (List Nat) := ways.map fun _ => []
    for turn in List.range times do
      for j in List.range ways.size do
        let at_ := (j + turn) % ways.size
        if h : at_ < ways.size then
          let t ← timed fun _ => whole ways[at_] every s
          ts := ts.modify at_ (t :: ·)
    let objects ← ways.toList.mapM fun w => counted fun _ => whole w every s
    IO.println ("\t".intercalate ([s.name, mode] ++ ts.toList.map (toString ∘ median) ++ objects.map toString))

/-! ## What happens -/

def ensure (ok : Bool) (what : String) : IO Unit := unless ok do throw (.userError what)

def kind {limit n : Nat} {order : List Nat} {rows : List Row} : State limit n order rows → String
  | .quiet _ => "quiet"
  | .unasked _ => "unasked"
  | .asked _ => "asked"

/-- Whether the way works out names for this edit, and whether step M53 runs. -/
def work {limit n : Nat} {order : List Nat} {rows : List Row} (st : State limit n order rows) (e : Edit) : Bool × Bool := match st with
  | .quiet _ => (false, true)
  | .asked a => (false, (a.turn e).isNone)
  | .unasked u => if (u.turn e).isSome then (false, false) else (true, (u.ask.turn e).isNone)

def commas (ks : List Nat) : String := ",".intercalate (ks.map toString)

/-- One line for each moment: the class, the states of `lazy` and `eager`, if `again` finds a contradiction, the names and runs of `lazy` and of `eager`, the names before and after. -/
def trace (s : Stream) : IO Unit := do
  let n := s.unknowns
  let rec loop {rows : List Row} (es : List (String × Edit)) (l e a : State limit n (order n) rows) : IO Unit := do
    match es with
    | [] => return
    | (what, ed) :: es =>
      let l' := l.turn ed
      let e' := eager ed e
      let a' := again.step ed a
      ensure (l'.gone = e'.gone && l'.explain.2 = e'.explain.2) s!"{s.name}: lazy and eager differ"
      ensure (!a'.gone || l'.gone) s!"{s.name}: a contradiction is missed"
      let (asked, ran) := work l ed
      let (_, ranE) := work e ed
      let bit := fun (b : Bool) => if b then "1" else "0"
      let place := match ed with | .add _ => "" | .drop i => toString i | .put i _ => toString i
      IO.println ("\t".intercalate [s.name, what, place, kind l', bit a'.gone, bit asked, bit ran, bit ranE, bit (ranE && e'.gone), commas (e.explain.2.getD []),
        commas (e'.explain.2.getD [])])
      loop es l' e' a'
  let st := State.start limit n (order n) s.start
  IO.println ("\t".intercalate [s.name, "start", "", kind st, if st.gone then "1" else "0", "0", "1", "1", if st.gone then "1" else "0", "", commas (st.explain.2.getD [])])
  loop s.edits st st.forced st

/-! ## Memory -/

def numbersOf (rows : List Row) : Nat := (rows.map fun r => r.1.length + 1).sum

/-- The numbers in the rows that a chain keeps, with the ones that it has worked out and not used. -/
def chained : {n m : Nat} → {rows out : List Row} → Chain n rows m out → Nat
  | _, _, _, _, .done => 0
  | _, _, _, _, .take (next := next) _ _ _ _ rest => numbersOf next + chained rest

def kept {limit n : Nat} {order : List Nat} {rows : List Row} : State limit n order rows → Nat
  | .quiet _ => 0
  | .asked a => (a.needed.map fun p => p.2.1.length + 2).sum
  | .unasked u => numbersOf u.base + chained u.outcome.chain

structure Held where
  {limit n : Nat}
  {order : List Nat}
  {rows : List Row}
  st : State limit n order rows

def resident : IO Nat := do
  let text ← IO.FS.readFile "/proc/self/statm"
  let some pages := (text.splitOn " ")[1]?.bind (·.toNat?) | throw (.userError "statm")
  return pages * 4096

def hold (streams : Array Stream) (way : String) (copies : Nat) : IO Unit := do
  let before ← resident
  let mut held : Array Held := #[]
  let mut gone := 0
  let mut numbers := 0
  for _ in List.range copies do
    for s in streams do
      let st ← force fun _ => State.start limit s.unknowns (order s.unknowns) s.start
      if st.gone then
        gone := gone + 1
        match way with
        | "lazy" => held := held.push ⟨st⟩; numbers := numbers + kept st
        | "eager" => let st := st.forced; held := held.push ⟨st⟩; numbers := numbers + kept st
        | _ => pure ()
  let after ← resident
  IO.println s!"{way}\t{gone}\t{after - before}\t{numbers}\t{held.size}"

def main (args : List String) : IO Unit := do
  let streams := fun (file : String) => do (← IO.FS.lines file).mapM fun t => IO.ofExcept (readStream t)
  match args with
  | ["trace", file] => for s in ← streams file do trace s
  | ["hold", file, way, copies] => hold (← streams file) way (← IO.ofExcept (number copies))
  | [file, times] => for s in ← streams file do measure (← IO.ofExcept (number times)) s
  | _ => throw (.userError "m125 FILE TIMES | m125 trace FILE | m125 hold FILE WAY COPIES")

end M125Measure

def main := M125Measure.main
