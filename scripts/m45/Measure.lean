import Cleap.Bridge.M21Client
import Cleap.Bridge.M45Lazy

/-!
# The measurement of step M45 (doc/TASK-LEAN-AFTER-625.md, M45)

`m45 FILE CASES` takes each unknown but the first out of each request of FILE, with the divisors 2, 3 and 4 where step M36 can do it, and searches the cases
of the others with at most CASES of them. A line of FILE is a name, the number of unknowns and the guards. A line of the output has, with tabs between:
the name, the place, the divisor; the reply (`point`, `excluded` or `stopped`) and its evidence; the cases and the steps of the simplex method; then the same
work on the whole list of cases, where that has at most CASES members: one letter for each case (`p`, `e`, `s`) and the steps. The last two are again
letters and steps, and the lines of all derivations, for the rows with step M36's factor.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Line Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M45Lazy

namespace M45Measure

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

def commas {α : Type} [ToString α] (xs : List α) : String := ",".intercalate (xs.map toString)

def showSrc : Src → String
  | .row i => s!"r{i}"
  | .line i => s!"l{i}"
  | .unknown j => s!"u{j}"

def showLine (l : Line) : String :=
  let how := match l.how with
    | .sum ps => "+".intercalate (ps.map fun (p : Int × Src) => s!"{p.1}{showSrc p.2}")
    | .div d s => s!"/{d}{showSrc s}"
  s!"{how}={commas l.says.1}:{l.says.2}"

/-- The form that `scripts/m26/join.py` reads. -/
def showDerivation (D : Derivation) : String := ";".intercalate (D.lines.map showLine ++ [s!"!{showSrc D.last}"])

def showHalt : Halt → String
  | .cases => "cases"
  | .work => "work"
  | .tooMany => "too many"
  | .tooLarge _ => "too large"
  | .open .. => "open"
  | .divisorZero | .refused _ => "error"

/-- Every case, with the letters, the steps and the lines. -/
def all (d n : Nat) (rows : List Nat → List Con) : String × Nat × Nat :=
  (classes d n).foldl (init := ("", 0, 0)) fun (letters, steps, lines) c =>
    let (r, w) := Cleap.Bridge.M30Bound.find {} n (rows c)
    match r with
    | .point .. => (letters.push 'p', steps + w.pivots, lines)
    | .excluded D _ => (letters.push 'e', steps + w.pivots, lines + D.lines.length)
    | .stopped _ => (letters.push 's', steps + w.pivots, lines)

def run (cap : Nat) (r : Request) : IO Unit := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  for i in (List.range n).drop 1 do
    for d in [2, 3, 4] do
      if let .ok p := takeOut d n i rows then
        let (reply, w) := solve { cases := cap } d n i rows
        let said := match reply with
          | .point y .. => ["point", commas y]
          | .excluded _ _ es _ => ["excluded", " ".intercalate (es.map fun e => s!"{commas e.remainders}@{showDerivation e.proof}")]
          | .stopped (.cases why) => ["stopped", showHalt why]
          | .stopped _ => ["stopped", "error"]
        let qs := needs d p
        let whole := if (product d cap (n - 1)).isNone then [] else
          let (letters, steps, _) := all d (n - 1) (caseRows d qs)
          let (letters', steps', lines) := all d (n - 1) fun c => consOf (qs.map (·.fixed d c))
          [letters, toString steps, letters', toString steps', toString lines]
        IO.println ("\t".intercalate ([r.name, toString i, toString d] ++ said ++ [toString w.cases, toString w.pivots] ++ whole))

end M45Measure

def main (args : List String) : IO Unit := do
  let [file, cap] := args | throw (.userError "m45 FILE CASES")
  let cap ← IO.ofExcept (M45Measure.number cap)
  for s in ← IO.FS.lines file do M45Measure.run cap (← IO.ofExcept (M45Measure.readRequest s))
