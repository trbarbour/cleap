import Cleap.Bridge.M21Client
import Cleap.Bridge.M54Combine

/-!
# The replay of step M54 (doc/TASK-LEAN-AFTER-654.md, M54)

`m54 runs FILE LIMIT` takes out unknowns as FILE says, on the rows that Lean builds from the original term, and leaves rows out for the certificates of FILE. A line has
the name, the number of unknowns, the guards, the order, the way, and then for the way `pointwise` (step M42's rule) nothing more, and for others `exact` or `rounding`
and the lists of certificates: the first for the rows at the start, and one for each elimination. A certificate is `place:times:others`. The lines of the output are as
in step M42 (`scripts/m42/Measure.lean`).

`m54 checks FILE` checks one certificate in each line: `exact` or `rounding`, the rows, the certificate. The output is `accepted` or the reason, and whether the
multipliers of the others make the rows contradict each other.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M54Combine

namespace M54Replay

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def listOf {α : Type} (sep : String) (read : String → Except String α) (s : String) : Except String (List α) := if s = "" then .ok [] else (s.splitOn sep).mapM read

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← listOf "," integer cs, ← integer k)

def readDrop (s : String) : Except String Drop := do
  let [place, times, others] := s.splitOn ":" | throw s
  return ⟨← number place, ← number times, ← listOf "," number others⟩

def readRounding : String → Except String Bool
  | "exact" => .ok false
  | "rounding" => .ok true
  | s => .error s

def commas {α : Type} [ToString α] (xs : List α) : String := ",".intercalate (xs.map toString)

def showRow (r : Row) : String := s!"{commas r.1}:{r.2}"

def showStop : Cleap.Bridge.M35Chain.Stop → List String
  | .unsupported x after w => ["unsupported", commas [x, after, w.row], toString w.coefficient]
  | .rows x after needed => ["rows", commas [x, after], toString needed]
  | .absent x after => ["absent", commas [x, after]]

def showDone (counts : List (Nat × Nat)) (out : List Row) (lift : List Nat → List Nat) : List String :=
  let point := (List.range 61).find? fun v => out.all fun row => decide (Cleap.Bridge.M29Range.value row [v] ≤ 0)
  ["done", commas (counts.map fun c => s!"{c.1}/{c.2}"), ";".intercalate (out.map showRow), point.elim "-" fun v => commas (lift [v])]

def runs (limit : Nat) (line : String) : Except String String := do
  let name :: n :: guards :: order :: way :: rest := line.splitOn "\t" | throw line
  let unknowns ← number n
  let guards : Guards ← listOf ";" readRow guards
  let os ← listOf "," number order
  let (n, cons) := system (numIx .nil) 0 (query unknowns guards)
  let rows := rowsOf cons
  unless n = unknowns ∧ rows = guards do throw s!"{name}: other rows"
  let reply ← match rest with
    | [] => pure (match Cleap.Bridge.M42Thin.run Cleap.Bridge.M42Thin.pointwise limit n os rows with
      | .ok r => showDone r.counts r.out r.chain.lift
      | .error s => showStop s)
    | rounding :: first :: plans =>
      let first ← listOf ";" readDrop first
      let plans ← plans.mapM (listOf ";" readDrop)
      pure (match run (← readRounding rounding) limit n os first plans rows with
        | .ok r => showDone r.counts r.out r.chain.lift
        | .error s => showStop s)
    | _ => throw line
  return "\t".intercalate ([name, order, way] ++ reply)

def showWhy : Option Why → String
  | none => "accepted"
  | some (.noRow k) => s!"row {k}"
  | some .zero => "zero"
  | some (.multipliers a b) => s!"multipliers {a} {b}"
  | some (.coefficient j c d) => s!"coefficient {j} {c} {d}"
  | some (.constant k s) => s!"constant {k} {s}"

def checks (line : String) : Except String String := do
  let [rounding, rows, drop] := line.splitOn "\t" | throw line
  let rows ← listOf ";" readRow rows
  let d ← readDrop drop
  return s!"{showWhy (why? (← readRounding rounding) rows d)}\t{contradicts d.others (rows.eraseIdx d.place)}"

end M54Replay

def main (args : List String) : IO Unit := do
  let (file, f) ← match args with
    | ["runs", file, limit] => pure (file, M54Replay.runs (← IO.ofExcept (M54Replay.number limit)))
    | ["checks", file] => pure (file, M54Replay.checks)
    | _ => throw (.userError "m54 runs FILE LIMIT, or m54 checks FILE")
  for line in ← IO.FS.lines file do IO.println (← IO.ofExcept (f line))
