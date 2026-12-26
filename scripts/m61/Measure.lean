import Cleap.Bridge.M21Client
import Cleap.Bridge.M45Lazy
import Cleap.Bridge.M61Partial

/-!
# The measurement of step M61 (doc/TASK-LEAN-AFTER-692.md, M61)

`m61 FILE CLASSES` takes each unknown but the first out of each request of FILE with step M44, whatever its coefficients are. Where a condition on a remainder is
left, it searches the classes with at most CLASSES of them. A line of FILE is a name, the number of unknowns and the guards. A line of the output has, with tabs
between: the name, the place, the magnitude; the reply (`point`, `excluded` or `stopped`), its evidence, the classes and the steps of the simplex method; the same
four for step M45's search through all the cases of the same needs, with the lines of its derivations as evidence; and the reply and the steps of step M30's finder for
the original rows (`-` where a coefficient is above 1000).

A tree is written from the root: `B` and the unknown, then its children, or `L` and the derivation.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Line Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale
open Cleap.Bridge.M61Partial

namespace Cleap.Bridge.M61Measure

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
  | .open _ (.finder _) => "open"
  | .open _ (.tooLarge _) => "too large"
  | .open _ .point | .divisorZero | .refused _ => "error"

def showOld : M45Lazy.Halt → String
  | .cases | .tooMany => "classes"
  | .work => "work"
  | .open .. => "open"
  | .tooLarge _ => "too large"
  | .divisorZero | .refused _ => "error"

def run (cap : Nat) (r : Request) : IO Unit := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  let direct := if 1000 < largest cons then ["-", "0"] else
    let (reply, w) := M30Bound.find {} n cons
    [if reply.solves then "point" else if reply.excludes then "excluded" else "stopped", toString w.pivots]
  for i in (List.range n).drop 1 do
    let .ok l := takeOutAny n i rows | throw (.userError r.name)
    if l.needs.any fun | .parity .. => true | _ => false then
      let (reply, w) := solve { classes := cap } n i rows
      let said := match reply with
        | .point y .. => ["point", commas y]
        | .excluded _ _ t _ => ["excluded", " ".intercalate (showTree t)]
        | .stopped (.search why) => ["stopped", showHalt why]
        | .stopped _ => ["stopped", "error"]
      let (old, v) := M45Lazy.cover { cases := cap } l.magnitude (n - 1) l.needs
      let whole := match old with
        | .point .. => ["point", ""]
        | .excluded es _ => ["excluded", toString (es.foldl (fun k e => k + e.proof.lines.length) 0)]
        | .stopped why => ["stopped", showOld why]
      IO.println ("\t".intercalate ([r.name, toString i, toString l.magnitude] ++ said ++ [toString w.classes, toString w.pivots] ++ whole ++
        [toString v.cases, toString v.pivots] ++ direct))

end Cleap.Bridge.M61Measure

open Cleap.Bridge

def main (args : List String) : IO Unit := do
  let [file, cap] := args | throw (.userError "m61 FILE CLASSES")
  let cap ← IO.ofExcept (M61Measure.number cap)
  for s in ← IO.FS.lines file do M61Measure.run cap (← IO.ofExcept (M61Measure.readRequest s))
