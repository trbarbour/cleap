import Cleap.Bridge.M21Client
import Cleap.Bridge.M79Fresh
import Std.Data.HashSet

/-!
# The measurement of step M79 (doc/TASK-LEAN-AFTER-754.md, M79)

The rows are built by Lean from the original term. Only requests that step M30's finder leaves open are taken. PROTOCOL.md names the ways.

* `m79 look FILE ALLOWANCE…`: what the old boxes meet, for each request and each number of units (`look`).
* `m79 replay FILE`: for each request one line for each way: the name, the way, the proposal, whose numbers they are, the first search's numbers tried and
  steps, the second one's, what the term says, and the numbers.
* `m79 time FILE REPEATS`: for the same requests, nanoseconds from the term to the answer of the check on the term, for each way in turn. The order turns
  round with each repeat, and each number is the median of the repeats.
-/

open Cleap.Source (Ty Tm)
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query textRows)
open Cleap.Bridge.M23Round (Row)
open Cleap.Bridge.M40Point
open Cleap.Bridge.M62Choose
open Cleap.Bridge.M79Fresh
open Cleap.Bridge.M21Point

namespace M79Measure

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

/-- The name with the value asked for: one system may be asked for several. -/
def Request.key (r : Request) : String := s!"{r.name}={(r.value.map toString).getD "any"}"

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

/-- Whether step M30's finder leaves the rows open. -/
def left (n : Nat) (gs : List Con) : Bool :=
  match (splits { splits := 0 } n gs).1 with
  | .numbers _ => false
  | _ => match (Cleap.Bridge.M34Find.find { splits := 0 } n gs).1 with
    | .excluded .. => false
    | _ => true

/-- The sides of step M40. -/
def sides : List Nat := (List.range 17).map (2 ^ · - 1)


def open_ (file : String) : IO (Array (Request × List Con)) := do
  let mut out := #[]
  for s in ← IO.FS.lines file do
    let r ← IO.ofExcept (readRequest s)
    let gs ← IO.ofExcept r.rows
    if left r.unknowns gs then out := out.push (r, gs)
  return out

/-- What a walk through the boxes has met. The set of nodes is for this count alone, and no search has it. -/
structure Seen where
  left : Nat
  units : Nat := 0
  again : Nat := 0
  points : Nat := 0
  refused : Nat := 0
  nodes : Std.HashSet (List Nat) := {}

/-- Step M21's box again, with its nodes: the numbers for the first few unknowns, last one first. The first component says that the walk is over. -/
partial def trace (B : Nat) (n : Nat) (gs : List Con) (path : List Nat) (s : Seen) : Bool × Seen := Id.run do
  match n with
  | 0 =>
    let ok := gs.all (Con.holds · [])
    return (ok, { s with points := s.points + 1, refused := s.refused + if ok then 0 else 1 })
  | n + 1 =>
    let mut s := s
    for x in [start B gs : stop B gs] do
      if s.left = 0 then return (true, s)
      let p := x :: path
      s := { s with left := s.left - 1, units := s.units + 1, again := s.again + (if s.nodes.contains p then 1 else 0), nodes := s.nodes.insert p }
      let (b, s') := trace B n (gs.map (put x)) p s
      s := s'
      if b then return (true, s)
    return (false, s)


/-- Without the boxes, `dive` alone; with them, the old and the new ones under the same plans. -/
inductive Way where
  | old (plan : Plan)
  | new (plan : Plan)
  /-- The boxes alone. -/
  | oldAlone (work : Nat)
  | newAlone (work : Nat)
  deriving Inhabited

def Way.run (n : Nat) (gs : List Con) : Way → Proposal × Run
  | .old p => let r := follow {} sides ({} : Budget).total p n gs; (r.proposal, r)
  | .new p => let r := followNew {} sides ({} : Budget).total p n gs; (r.proposal, r)
  | .oldAlone w => alone (boxes sides w n gs)
  | .newAlone w => alone (boxesNew sides w n gs)
where
  alone (r : Proposal × Effort) : Proposal × Run := (r.1, ⟨r.1, match r.1 with | .numbers _ => some .boxes | _ => none, r.2, {}⟩)

@[noinline] def Way.proposer : Way → Proposer
  | .old p => Cleap.Bridge.M62Choose.fixed {} sides p
  | .new p => Cleap.Bridge.M79Fresh.proposer {} sides p
  | .oldAlone w => boxes sides w
  | .newAlone w => boxesNew sides w

/-- `EQUAL` numbers in the new boxes take as long as 200 in the old ones on the training sets (PROTOCOL.md). -/
def equal : Nat := 164

def allWays : Array (String × Way) :=
  #[("dive", .old (.boxes 0)), ("old-200", .old (.boxes 200)), ("new-200", .new (.boxes 200)), ("new-equal", .new (.boxes equal)),
    ("old-2000", .old (.boxes 2000)), ("new-2000", .new (.boxes 2000)), ("old-last", .old (.dive 1500)), ("new-last", .new (.dive 1500)),
    ("old-alone", .oldAlone 200), ("new-alone", .newAlone 200), ("equal-alone", .newAlone equal)]

def showOrigin : Option Origin → String
  | some .boxes => "boxes"
  | some .dive => "dive"
  | none => "-"

def replay (file : String) : IO Unit := do
  for (r, gs) in ← open_ file do
    for (name, w) in allWays do
      let (p, x) := w.run r.unknowns gs
      let (word, ys) := match p with
        | .numbers y => ("numbers", ",".intercalate (y.map toString))
        | .ended => ("ended", "-")
        | .spent => ("spent", "-")
      IO.println ("\t".intercalate [r.key, name, word, showOrigin x.origin, toString x.first.tried, toString x.first.steps,
        toString x.second.tried, toString x.second.steps, r.judge p, ys])

/-- For each request and each allowance: units, how many of them went to a node seen before, complete points tested, and how many of these were refused. -/
def look (file : String) (allowances : List Nat) : IO Unit := do
  for (r, gs) in ← open_ file do
    unless gs.all (·.cs.length = r.unknowns) do throw (.userError s!"{r.name}: a row of another length")
    for work in allowances do
      let mut s : Seen := { left := work }
      for B in sides do
        let (over, t) := trace B r.unknowns gs [] s
        s := t
        if over then break
      unless s.units = (boxes sides work r.unknowns gs).2.tried do throw (.userError s!"{r.name}: the trace isn't the search")
      IO.println ("\t".intercalate ([r.key, toString work] ++ [s.units, s.again, s.points, s.refused].map toString))

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

@[noinline] def timed {α : Type} (f : Unit → α) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let _ ← force f
  let t1 ← IO.monoNanosNow
  return t1 - t0

def median (xs : Array Nat) : Nat := (xs.qsort (· < ·))[xs.size / 2]!

/-- **From the term to a checked result**: the rows are read off, looked at and searched, and the term checks the numbers. -/
def Request.answered (r : Request) (p : Proposer) : Bool :=
  match r.value with
  | some v => (recoverValue p .nil r.term (.ofNat v)).isFound
  | none => (recoverAny p .nil r.term).isFound

def time (file : String) (repeats : Nat) : IO Unit := do
  for (r, _) in ← open_ file do
    let mut all := allWays.map fun _ => (#[] : Array Nat)
    for k in List.range repeats do
      for i in if k % 2 = 0 then List.range allWays.size else (List.range allWays.size).reverse do
        let t ← timed fun _ => r.answered allWays[i]!.2.proposer
        all := all.modify i (·.push t)
    IO.println ("\t".intercalate (r.key :: all.toList.map fun xs => toString (median xs)))

end M79Measure

open M79Measure in
def main (args : List String) : IO Unit := do
  match args with
  | ["replay", file] => replay file
  | "look" :: file :: allowances => look file (← IO.ofExcept (allowances.mapM number))
  | ["time", file, repeats] => time file (← IO.ofExcept (number repeats))
  | ["ways"] => for (name, _) in allWays do IO.println name
  | _ => throw (.userError "m79 replay FILE | m79 look FILE ALLOWANCE… | m79 time FILE REPEATS | m79 ways")
