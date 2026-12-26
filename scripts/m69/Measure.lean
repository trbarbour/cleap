import Cleap.Bridge.M21Client
import Cleap.Bridge.M69Score

/-!
# The measurement of step M69 (doc/TASK-LEAN-AFTER-726.md, M69)

`m69 FILE LIMIT CASES VALUES` takes the hidden unknowns of each request of FILE out, all but the first, on the rows that Lean builds from the original term.
LIMIT is the limit on rows. A line of FILE is a name, the number of unknowns and the guards. The lines of the output, with tabs between the fields:

  `C`, the name: some order takes all hidden unknowns out and leaves only rows. Nothing else is said of this request.
  `E`, the name, the places that are out, the end (`complete`, `residual` or `wide`), the score (conditions, modulus, bits, retained), then for the questions whether
  the first unknown can be 0, 1, … below VALUES: the letters of the answers (`y`, `n`, or `c`, `w`, `o`, `l` for the reason why there is none), the cases, the steps
  of the simplex method, and for each `y` the solution of the original rows with the hidden numbers put back. There is one line for each different end of all orders, and one for no elimination at all.
  `P`, the name, the policy, the places that are out.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M53Mixed
open Cleap.Bridge.M69Score

namespace M69Measure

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

def kind {m : Nat} {rows : List Row} : End m rows → String
  | .complete => "complete"
  | .residual .. => "residual"
  | .wide .. => "wide"
  | .absent _ => "absent"

def letter {n m : Nat} {rows : List Row} {o : Outcome n rows} : Answer o m → Char
  | .point .. => 'y'
  | .excluded .. => 'n'
  | .stopped .cases => 'c'
  | .stopped .work => 'w'
  | .stopped (.open ..) => 'o'
  | .stopped (.tooLarge _) => 'l'
  | .stopped _ => '?'

def showEnd {n : Nat} {rows : List Row} (cap values : Nat) (o : Outcome n rows) : List String :=
  let (d, qs) := remains o
  let s := scoreOf o.size d qs
  let answers := (List.range values).map fun m => let (a, w) := ask { cases := cap } o m; (letter a, w, match a with | .point y .. => commas (o.lift (m :: y)) | _ => "")
  [commas o.taken, kind o.fin, commas [s.conditions, s.modulus, s.bits, s.retained], String.ofList (answers.map (·.1)),
    commas (answers.map (·.2.1.cases)), commas (answers.map (·.2.1.pivots)),
    ";".intercalate (answers.map (·.2.2))]

def policies : List (String × Policy) :=
  [("written", .written), ("conditions", .conditions), ("bits", .bits), ("retained", .retained), ("modulus", .modulus)]

def tabs (xs : List String) : IO Unit := IO.println ("\t".intercalate xs)

def request (limit cap values : Nat) (r : Request) : IO Unit := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  let hidden := (List.range n).drop 1
  let all := (orders n hidden).map fun order => run limit n order rows
  if all.any (·.fin.isComplete) then tabs ["C", r.name] else
    let mut seen : List (List Nat) := []
    for o in run limit n [] rows :: all do
      unless seen.contains o.taken do
        seen := o.taken :: seen
        tabs (["E", r.name] ++ showEnd cap values o)
    for (name, p) in policies do tabs ["P", r.name, name, commas (planned p limit n hidden rows).taken]

end M69Measure

def main (args : List String) : IO Unit := do
  let [file, limit, cap, values] := args | throw (.userError "m69 FILE LIMIT CASES VALUES")
  let [limit, cap, values] ← IO.ofExcept ([limit, cap, values].mapM M69Measure.number) | throw (.userError "numbers")
  for s in ← IO.FS.lines file do M69Measure.request limit cap values (← IO.ofExcept (M69Measure.readRequest s))
