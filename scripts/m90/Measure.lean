import Cleap.Bridge.M21Client
import Cleap.Bridge.M90Ends

/-!
# The measurement of step M90 (doc/TASK-LEAN-AFTER-811.md, M90)

    m90 replies FILE        for each open request, program and way: the reply, the work, the objects that were allocated
    m90 visits FILE         for each open request: the boxes' nodes, and the rows that each way reads, by a twin of the search that counts
    m90 times FILE REPEATS  for each open request and program: the nanoseconds of each way, the median of the repeats

A request is open if step M30's finder leaves it so, as in step M62. The programs are `boxes` (step M40, at most 2,000 numbers), `turns` (step M49, 200 numbers first) and
`choose` (step M62, its policy `reach` at 8). The ways are `library` (those modules as they are), `once` and `early` (`M90Ends`).
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Row)
open Cleap.Bridge.M21Point
open Cleap.Bridge.M40Point
open Cleap.Bridge.M90Ends

namespace M90Measure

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
  let [name, "any", n, rows] := s.trimAscii.toString.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

/-- The rows as Lean reads them off the term. They must be those of the text. -/
def Request.rows (r : Request) : Except String (List Con) :=
  let (n, gs) := system (numIx .nil) 0 (query r.unknowns r.guards)
  if n = r.unknowns ∧ gs = r.guards.zipIdx.map (fun ((cs, k), i) => ⟨i + 1, cs, k⟩) then .ok gs else .error s!"{r.name}: other rows"

/-- Whether step M30's finder leaves the rows open. -/
def left (n : Nat) (gs : List Con) : Bool :=
  match (splits { splits := 0 } n gs).1 with
  | .numbers _ => false
  | _ => match (Cleap.Bridge.M34Find.find { splits := 0 } n gs).1 with
    | .excluded .. => false
    | _ => true

def open_ (file : String) : IO (Array (String × Nat × List Con)) := do
  let mut out := #[]
  for s in ← IO.FS.lines file do
    let r ← IO.ofExcept (readRequest s)
    let gs ← IO.ofExcept r.rows
    if left r.unknowns gs then out := out.push (r.name, r.unknowns, gs)
  return out

/-- The sides of step M40. -/
def sides : List Nat := (List.range 17).map (2 ^ · - 1)

/-- Step M62's policy. -/
def policy : Cleap.Bridge.M62Choose.Policy := ⟨.reach, 8, .boxes 2000, .boxes 20⟩

/-- A search, called through a closure in each way alike. -/
abbrev Search : Type := Nat → List Con → Proposal × Effort

/-- The programs, each with its three ways. -/
def programs : List (String × List (String × Search)) := [
  ("boxes", [("library", boxes sides 2000), ("once", boxesWith once sides 2000), ("early", boxesWith early sides 2000)]),
  ("turns", [("library", fun n gs => let r := Cleap.Bridge.M49Turns.turns {} sides 200 n gs; (r.proposal, r.effort)),
    ("once", fun n gs => let r := turnsWith once {} sides 200 n gs; (r.proposal, r.effort)),
    ("early", fun n gs => let r := turnsWith early {} sides 200 n gs; (r.proposal, r.effort))]),
  ("choose", [("library", fun n gs => let r := Cleap.Bridge.M62Choose.choose {} sides policy n gs; (r.proposal, r.effort)),
    ("once", fun n gs => let r := chooseWith once {} sides policy n gs; (r.proposal, r.effort)),
    ("early", fun n gs => let r := chooseWith early {} sides policy n gs; (r.proposal, r.effort))])]

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- Lean's own count of small objects, before and after. -/
@[noinline] def allocated {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let a ← IO.getNumHeartbeats
  let x ← force f
  let b ← IO.getNumHeartbeats
  return (x, b - a)

def showProposal : Proposal → String
  | .numbers y => ",".intercalate (y.map toString)
  | .ended => "ended"
  | .spent => "spent"

def replies (file : String) : IO Unit := do
  for (name, n, gs) in ← open_ file do
    for (program, ways) in programs do
      for (way, f) in ways do
        let ((p, w), objects) ← allocated fun _ => f n gs
        IO.println ("\t".intercalate [name, program, way, showProposal p, toString w.tried, toString w.steps, toString objects])

/-- What the search reads: its nodes that ask for ends, and the rows for them with each way. -/
structure Visits where
  nodes : Nat := 0
  library : Nat := 0
  once : Nat := 0
  early : Nat := 0
  /-- Nodes where no number is left. -/
  shut : Nat := 0

abbrev Counted := StateM Visits

/-- Step M21's walk and box, with the counts. -/
def walkC (next : List Con → Nat → Counted Boxed) (gs : List Con) : (count x left : Nat) → Counted Boxed
  | 0, _, left => pure (.empty left)
  | _ + 1, _, 0 => pure .spent
  | count + 1, x, left + 1 => do
    match ← next (gs.map (put x)) left with
    | .found y l => return .found (x :: y) l
    | .empty l => walkC next gs count (x + 1) l
    | .spent => return .spent

def boxC (B : Nat) : (n : Nat) → List Con → (left : Nat) → Counted Boxed
  | 0, gs, left => pure (box B 0 gs left)
  | n + 1, gs, left => do
    let lo := start B gs
    let hi := stop B gs
    modify fun v => { nodes := v.nodes + 1, library := v.library + 2 * gs.length, once := v.once + gs.length, early := v.early + reads B gs, shut := v.shut + if hi ≤ lo then 1 else 0 }
    walkC (boxC B n) gs (hi - lo) lo left

def sweepC (n : Nat) (gs : List Con) : (sides : List Nat) → (left : Nat) → Counted (Proposal × Nat)
  | [], left => pure (.ended, 2000 - left)
  | B :: Bs, left => do
    match ← boxC B n gs left with
    | .found y l => return (.numbers y, 2000 - l)
    | .empty l => sweepC n gs Bs l
    | .spent => return (.spent, 2000)

def visits (file : String) : IO Unit := do
  for (name, n, gs) in ← open_ file do
    let ((p, tried), v) := (sweepC n gs sides 2000).run {}
    let (q, w) := boxes sides 2000 n gs
    unless p = q ∧ tried = w.tried do throw (.userError s!"{name}: the twin has another reply")
    IO.println ("\t".intercalate (name :: [gs.length, v.nodes, v.shut, v.library, v.once, v.early].map toString))

def median (xs : Array Nat) : Nat := (xs.qsort (· < ·))[xs.size / 2]!

def times (file : String) (repeats : Nat) : IO Unit := do
  for (name, n, gs) in ← open_ file do
    for (program, ways) in programs do
      let ways := ways.toArray
      let mut all := ways.map fun _ => (#[] : Array Nat)
      for k in List.range repeats do
        for i in if k % 2 = 0 then List.range ways.size else (List.range ways.size).reverse do
          let f := (ways[i]?.map (·.2)).getD fun _ _ => (.ended, {})
          let a ← IO.monoNanosNow
          let _ ← force fun _ => f n gs
          let b ← IO.monoNanosNow
          all := all.modify i (·.push (b - a))
      IO.println ("\t".intercalate (name :: program :: all.toList.map fun xs => toString (median xs)))

end M90Measure

open M90Measure in
def main (args : List String) : IO Unit := do
  match args with
  | ["replies", file] => replies file
  | ["visits", file] => visits file
  | ["times", file, repeats] => times file (← IO.ofExcept (number repeats))
  | _ => throw (.userError "m90 replies FILE | m90 visits FILE | m90 times FILE REPEATS")
