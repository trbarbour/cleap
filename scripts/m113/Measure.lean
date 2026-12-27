import Cleap.Bridge.M21Client
import Cleap.Bridge.M34Split
import Cleap.Bridge.M113Look

/-!
# The measurement of step M113 (doc/TASK-LEAN-AFTER-928.md, M113)

`m113 FILE WAY BITS` runs a finder on each request of FILE, on the rows that Lean builds from the original term. WAY is one of `free`, `each`, `mixed`, `alone`, `tables` and `half`, as in PROTOCOL.md, and BITS the limit for
the tables. A line of the output is as in step M92: the name, the value, the reply, rounds, simplex steps, facts, divisors, 0 in place of a time, and the evidence.

`m113 FILE WAY BITS looks`, for `mixed` and `half`, writes instead how many rounds and simplex steps the look covered, and how many it didn't. It stops if the reply is another one with these notes.

`m113 FILE read BITS` only reads the requests and builds their rows.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round
open Cleap.Bridge
open Cleap.Bridge.M113Guard
open Cleap.Bridge.M113Round (Pick)
open Cleap.Bridge.M113Look

namespace M113Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

def showSrc : Src → String
  | .row i => s!"r{i}"
  | .line i => s!"l{i}"
  | .unknown j => s!"u{j}"

def showLine (l : Line) : String :=
  let how := match l.how with
    | .sum ps => "+".intercalate (ps.map fun (p : Int × Src) => s!"{p.1}{showSrc p.2}")
    | .div d s => s!"/{d}{showSrc s}"
  s!"{how}={",".intercalate (l.says.1.map toString)}:{l.says.2}"

def showDerivation (D : Derivation) : String := ";".intercalate (D.lines.map showLine ++ [s!"!{showSrc D.last}"])

structure Request where
  name : String
  unknowns : Nat
  guards : Guards

def readRequest (s : String) : Except String Request := do
  let [name, "any", n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

def showFinder : M30Bound.Stop → String
  | .closed => "closed"
  | .rounds => "rounds"
  | .pivots => "pivots"
  | .facts => "facts"
  | .refused w => s!"refused {reprStr w}"

def showReply {n : Nat} {gs : List Con} : M51Retire.Found n gs → String × String
  | .replied (.excluded D _) => ("excluded", showDerivation D)
  | .replied (.point y ..) => ("point", toString y)
  | .replied (.stopped w) => ("stopped", showFinder w)
  | .archive => ("stopped", "archive")

def showWide : Option M83Sums.Wide → String
  | none => "-"
  | some w => s!"{reprStr w.place}/{w.bits}"

def show83 {n : Nat} {gs : List Con} : M83Sums.Found n gs → String × String
  | .told (.whole f) => showReply f
  | .told (.short l w) => ("stopped", s!"{reprStr l.cause} {w.elim "archive" showFinder}")
  | .wide a b _ why => ("stopped", s!"wide {showWide a} {showWide b} {match why with
    | .stop w => showFinder w
    | .archive => "archive"
    | .final b => s!"final {b}"
    | .replay b => s!"replay {b}"}")

def showStep : M92Joint.Halt → String
  | .start b => s!"start/{b}"
  | .objective b => s!"objective/{b}"
  | .step (.long b) => s!"step/{b}"
  | .step .zero => "zero/0"

/-- The rows, as the term gives them. They must be those of the file. -/
def rowsOf (r : Request) : IO (Nat × List Con) := do
  let (n, gs) := system (numIx .nil) 0 (query r.unknowns r.guards)
  unless n = r.unknowns ∧ gs = r.guards.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩ do throw (.userError s!"{r.name}: other rows")
  return (n, gs)

/-! ## The ways -/

inductive Way where
  | free | each | mixed | alone | tables | half
  deriving DecidableEq

def Way.read : String → Except String Way
  | "free" => .ok .free
  | "each" => .ok .each
  | "mixed" => .ok .mixed
  | "alone" => .ok .alone
  | "tables" => .ok .tables
  | "half" => .ok .half
  | s => .error s!"not a way: {s}"

def Way.pick {ν : Type} (w : Way) (m : M76Loop.Meter ν) (n : Nat) : Pick ν := match w with
  | .free => fun _ => M113Guard.free m
  | .each => fun _ => metered m
  | .mixed => M113Look.mixed m n
  | .alone => M113Look.alone m n
  | .tables => fun _ => stored m
  | .half => M113Look.half m n

def limits (bits : Nat) : M92Joint.Limits := { divisors := 500, second := some 500, caps := { table := bits, rounds := 128, final := 256 } }

def said {n : Nat} {gs : List Con} {ν μ : Type} (lim : M92Joint.Limits) (r : M92Joint.Result n gs ν μ) : String :=
  let a := r.first.ending
  let (word, text) := match r.found with
    | .sums f => show83 f
    | .table x y => ("stopped", s!"table {(x.map showStep).getD "-"} {(y.map showStep).getD "-"}")
  let work := match r.second with
    | none => [lim.rounds - a.rounds, lim.pivots - a.pivots, a.enter.held.st.facts.length, lim.divisors - a.divisors]
    | some b => [(lim.rounds - a.rounds) + (lim.rounds - b.ending.rounds), lim.pivots - b.ending.pivots, b.ending.last.held.st.facts.length, (lim.divisors - a.divisors) + (500 - b.ending.divisors)]
  "\t".intercalate ([word] ++ work.map toString ++ ["0", text])

def run (w : Way) (bits : Nat) (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let lim := limits bits
  let m := M92Joint.Notes.none.meter lim.caps.inner
  IO.println s!"{r.name}\tany\t{said lim (M113Round.find n gs lim .none (w.pick m n) () ())}"

/-! ## The look -/

/-- Rounds and pivots under a look that said yes, and the others. -/
structure Looks where
  yes : Nat := 0
  steps : Nat := 0
  no : Nat := 0
  others : Nat := 0

/-- The same pick, with a note of what it picked. -/
def watched (w : Way) (bits n : Nat) : Pick Looks :=
  let pivots (f : Looks → Looks) (o : M57Bits.Op) (l : Looks) : Looks := match o with | .pivot .. => f l | .ratio .. => l
  let yes : M76Loop.Meter Looks := ⟨⟨bits, pivots fun l => { l with steps := l.steps + 1 }⟩, fun _ l => { l with yes := l.yes + 1 }⟩
  let no : M76Loop.Meter Looks := ⟨⟨bits, pivots fun l => { l with others := l.others + 1 }⟩, fun _ l => { l with no := l.no + 1 }⟩
  fun facts => match w with
    | .half => if small (keep bits n) n facts then M113Guard.free yes else stored no
    | _ => if small (room bits n) n facts then M113Guard.free yes else metered no

def looks (w : Way) (bits : Nat) (r : Request) : IO Unit := do
  let (n, gs) ← rowsOf r
  let lim := limits bits
  let notes : M92Joint.Notes Looks Unit := ⟨fun _ s => s, fun _ s => s, fun _ s => s⟩
  let e := M113Round.find n gs lim notes (watched w bits n) {} ()
  let plain := M113Round.find n gs lim .none (w.pick (M92Joint.Notes.none.meter lim.caps.inner) n) () ()
  unless said lim e = said lim plain do throw (.userError s!"{r.name}: another reply with notes")
  let l := M92Stages.tablesOf e
  IO.println s!"{r.name}\t{l.yes}\t{l.steps}\t{l.no}\t{l.others}"

end M113Measure

def main (args : List String) : IO Unit := do
  let each := fun (file : String) (f : M113Measure.Request → IO Unit) => do
    for s in ← IO.FS.lines file do f (← IO.ofExcept (M113Measure.readRequest s))
  match args with
  | [file, "read", _] => each file fun r => do let (n, gs) ← M113Measure.rowsOf r; IO.println s!"{r.name}\t{n}\t{gs.length}"
  | [file, w, b] => let w ← IO.ofExcept (M113Measure.Way.read w); let b ← IO.ofExcept (M113Measure.number b); each file (M113Measure.run w b)
  | [file, w, b, "looks"] => let w ← IO.ofExcept (M113Measure.Way.read w); let b ← IO.ofExcept (M113Measure.number b); each file (M113Measure.looks w b)
  | _ => throw (.userError "m113 FILE WAY BITS [looks]")
