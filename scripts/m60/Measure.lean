import Cleap.Bridge.M21Client
import Cleap.Bridge.M60Redundant

/-!
# The measurement of step M60 (doc/TASK-LEAN-AFTER-692.md, M60)

`m60 FILE SIZE` takes each unknown but the first out of each request of FILE, as `m44` does, and asks of each condition on a remainder whether it follows from
the rows that are left. SIZE is the largest coefficient that the finder gets. A line of FILE is a name, the number of unknowns and the guards. A line of the
output is about one column: the name, the place, the magnitude, the number of conditions that stay, what the finder says of the rows alone (`r`, `n` or `s`, as
below), and then for each condition, with tabs between:

  the exact test: `r` with a derivation, `n` with numbers for the others, or `s` with the reason;
  the width test: a derivation, or `-`;
  the multiple from the lower bound, and the one from the upper bound: two derivations with `|` between, or `-`;
  the reply of `settle`: `width`, `multiple`, `gap`, `needed` or `stopped`.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Src Line Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M36Even hiding Stop
open Cleap.Bridge.M44Scale
open Cleap.Bridge.M60Redundant

namespace M60Measure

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

def showReason : Option Reason → String
  | none => "-"
  | some (.width D) | some (.gap D) => showDerivation D
  | some (.multiple _ D E) => s!"{showDerivation D}|{showDerivation E}"

def showHalt : Halt → String
  | .tooLarge _ => "size"
  | .finder (.refused _) | .divisorZero | .noUpper => "error"
  | .finder .closed => "closed"
  | .finder .rounds => "rounds"
  | .finder .pivots => "pivots"
  | .finder .facts => "facts"

def showAsked (drop : Nat) : Except Halt (Derivation ⊕ List Nat) → String
  | .ok (.inl D) => s!"r{showDerivation D}"
  | .ok (.inr z) => s!"n{commas (z.drop drop)}"
  | .error why => s!"s{showHalt why}"

def one (lim : Limits) (d n : Nat) (rows : List Row) (l u : Row) : IO (List String) := do
  let exact := showAsked 1 (ask lim (n + 1) (gapRows d rows l u))
  let shortcuts := [tryWidth lim d n rows l u, tryMultiple lim d n rows l u (overLower d l), tryMultiple lim d n rows l u (underUpper d u)]
  unless shortcuts.all (fun w => (w.bind (·.check d n rows l u)).isNone) do throw (.userError "refused")
  let final := match settle lim d n rows l u with
    | .redundant (.width _) _ => "width"
    | .redundant (.multiple ..) _ => "multiple"
    | .redundant (.gap _) _ => "gap"
    | .needed .. => "needed"
    | .stopped _ => "stopped"
  return exact :: shortcuts.map showReason ++ [final]

def run (lim : Limits) (r : Request) : IO Unit := do
  let (n, cons) := system (numIx .nil) 0 (query r.unknowns r.guards)
  let rows := rowsOf cons
  unless n = r.unknowns ∧ rows = r.guards do throw (.userError s!"{r.name}: other rows")
  for i in (List.range n).drop 1 do
    let .ok left := takeOutAny n i rows | throw (.userError s!"{r.name}: refused at {i}")
    let conditions := left.needs.filterMap fun | .row _ => none | .parity l u => some (l, u)
    let replies ← conditions.mapM fun (l, u) => one lim left.magnitude (n - 1) (rowsIn left.needs) l u
    let kept := (slimLeft lim (n - 1) left).length - (rowsIn left.needs).length
    let alone := showAsked 0 (ask lim (n - 1) (rowsIn left.needs))
    IO.println ("\t".intercalate ([r.name, toString i, toString left.magnitude, toString kept, alone] ++ replies.flatten))

end M60Measure

def main (args : List String) : IO Unit := do
  let [file, size] := args | throw (.userError "m60 FILE SIZE")
  let size ← IO.ofExcept (M60Measure.number size)
  for s in ← IO.FS.lines file do M60Measure.run { size } (← IO.ofExcept (M60Measure.readRequest s))
