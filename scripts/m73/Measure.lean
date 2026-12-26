import Cleap.Bridge.M21Client
import Cleap.Bridge.M73Hint

/-!
# The measurement of step M73 (doc/TASK-LEAN-AFTER-726.md, M73)

`m73 FILE CLASSES` asks for a point of each request of FILE, on the rows that Lean builds from the original term, with at most CLASSES classes in all. A line of
FILE is a name, the number of unknowns and the guards. A line of the output has, with tabs between: the name; what is asked; the reply (`point`, `excluded` or
`stopped`) with its evidence; the classes and the steps of the simplex method. What is asked is

  finder        step M30's finder on the original rows (`stopped` where a coefficient is above 1000). After `point` nothing else is asked. After `excluded` two
                pairs of advice are asked, `written/upwards` and `nearest/near`, for their trees. After `stopped` all of these come:
  RANK/ORDER    all unknowns but the first, one after another, with this order of the unknowns and this order of the remainders
  root I        the first look at the unknown I alone; `hint` with the point that fails, or `nothing`
  at I/ORDER    only the unknown I, with all the classes for it

A tree is written from the root: `B` and the unknown, then its children, or `L` and the derivation.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Line Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M61Partial (Tree Kids Limits largest)
open Cleap.Bridge.M73Hint

namespace M73Measure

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

mutual
def showTree : Tree → List String
  | .leaf D => ["L" ++ showDerivation D]
  | .branch i kids => s!"B{i}" :: showKids kids
def showKids : Kids → List String
  | .nil => []
  | .cons _ t rest => showTree t ++ showKids rest
end

def showHalt : Halt → String
  | .classes => "classes"
  | .work => "work"
  | .open => "open"

def showAnswer {n : Nat} {rows : List Row} : Answer n rows → List String
  | .point y .. => ["point", commas y]
  | .excluded c t _ => ["excluded", " ".intercalate (toString c.at_ :: showTree t)]
  | .stopped whys => ["stopped", " ".intercalate (whys.map fun (i, why) => s!"{i}:{showHalt why}")]

def ranks : List (String × Rank) := [("written", written), ("smallest", smallest), ("looked", looked), ("nearest", nearest)]
def orders : List (String × Order) := [("upwards", upwards), ("near", near), ("moved", moved)]

def run (cap : Nat) (r : Request) : IO Unit := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  let say (what : String) (fields : List String) : IO Unit := IO.println ("\t".intercalate (r.name :: what :: fields))
  let (direct, w) : List String × Nat := if 1000 < largest cons then (["stopped", ""], 0) else
    let (reply, w) := Cleap.Bridge.M30Bound.find {} n cons
    ([if reply.solves then "point" else if reply.excludes then "excluded" else "stopped", ""], w.pivots)
  say "finder" (direct ++ ["1", toString w])
  let hidden := (List.range n).drop 1
  let lim : Limits := { classes := cap }
  let ask (what : String) (rank : Rank) (order : Order) (hidden : List Nat) : IO Unit :=
    let (a, s) := solve rank order lim n hidden rows
    say what (showAnswer a ++ [toString s.classes, toString s.pivots])
  if direct.head? = some "excluded" then
    ask "written/upwards" written upwards hidden
    ask "nearest/near" nearest near hidden
  if direct.head? = some "stopped" then
    for (rank, f) in ranks do
      for (order, g) in orders do ask s!"{rank}/{order}" f g hidden
    for c in columns n rows hidden do
      let (seen, s) := look lim c.left.magnitude (n - 1) c.left.needs (top n) ⟨0, 0⟩
      let reply := match seen with
        | .excluded .. => ["excluded", ""]
        | .point y .. => ["point", commas y]
        | .hint h => ["hint", commas h.y]
        | .nothing => ["nothing", ""]
      say s!"root {c.at_}" (reply ++ [toString s.classes, toString s.pivots])
    for i in hidden do
      for (order, g) in orders do ask s!"at {i}/{order}" written g [i]

end M73Measure

def main (args : List String) : IO Unit := do
  let [file, cap] := args | throw (.userError "m73 FILE CLASSES")
  let cap ← IO.ofExcept (M73Measure.number cap)
  for s in ← IO.FS.lines file do M73Measure.run cap (← IO.ofExcept (M73Measure.readRequest s))
