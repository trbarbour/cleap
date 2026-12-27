import Cleap.Bridge.M46Allow

/-!
# Step M121: requests and derivations as text, and step M46's finder on them

`m121 FILE ROUNDS PIVOTS FACTS DIVISORS` runs the finder on each request of FILE. A line of the output: the name, the work, milliseconds, the reply, and the derivation if there is one. `PROTOCOL.md` says what for.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge

namespace M121Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

structure Request where
  name : String
  unknowns : Nat
  rows : List Row

/-- The check doesn't read the first field of a guard. -/
def Request.guards (r : Request) : List Con := r.rows.map fun g => ⟨0, g.1, g.2⟩

def readRequest (s : String) : Except String Request := do
  let [name, _, n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

def showSrc : Src → String
  | .row i => s!"r{i}"
  | .line i => s!"l{i}"
  | .unknown j => s!"u{j}"

def showRow (r : Row) : String := s!"{",".intercalate (r.1.map toString)}:{r.2}"

def showLine (l : Line) : String :=
  let how := match l.how with
    | .sum ps => "+".intercalate (ps.map fun (p : Int × Src) => s!"{p.1}{showSrc p.2}")
    | .div d s => s!"/{d}{showSrc s}"
  s!"{how}={showRow l.says}"

def showDerivation (D : Derivation) : String := ";".intercalate (D.lines.map showLine ++ [s!"!{showSrc D.last}"])

def readSrc (s : String) : Except String Src := do
  let i ← number (s.drop 1).toString
  if s.startsWith "r" then return .row i
  if s.startsWith "l" then return .line i
  if s.startsWith "u" then return .unknown i
  throw s

/-- A number and a source, such as `2r4`. -/
def readPart (s : String) : Except String (Nat × Src) := do
  let d := (s.takeWhile Char.isDigit).toString
  return (← number d, ← readSrc (s.drop d.length).toString)

def readLine (s : String) : Except String Line := do
  let [how, says] := s.splitOn "=" | throw s
  let row ← readRow says
  if how.startsWith "/" then
    let (d, src) ← readPart (how.drop 1).toString
    return ⟨.div d src, row⟩
  return ⟨.sum ((← (how.splitOn "+").mapM readPart).map fun p => ((p.1 : Int), p.2)), row⟩

def readDerivation (s : String) : Except String Derivation := do
  let parts := s.splitOn ";"
  let some last := parts.getLast? | throw s
  return ⟨← parts.dropLast.mapM readLine, ← readSrc (last.drop 1).toString⟩

end M121Measure

open M121Measure in
def main (args : List String) : IO Unit := do
  let [file, rounds, pivots, facts, divisors] := args | throw (.userError "m121 FILE ROUNDS PIVOTS FACTS DIVISORS")
  let limits : M46Allow.Limits := ⟨← IO.ofExcept (number rounds), ← IO.ofExcept (number pivots), ← IO.ofExcept (number facts), ← IO.ofExcept (number divisors)⟩
  for s in (← IO.FS.lines file) do
    let r ← IO.ofExcept (readRequest s)
    let t ← IO.monoMsNow
    let (found, w) := M46Allow.find limits r.unknowns r.guards
    let (reply, proof) := match found with
      | .replied (.excluded D _) => ("excluded", showDerivation D)
      | .replied (.point ..) => ("point", "")
      | .replied (.stopped why) => (s!"stopped, {repr why}", "")
      | .short _ why => (s!"too few divisors, {repr why}", "")
    unless reply.isEmpty do
      IO.println ("\t".intercalate [r.name, s!"{w.rounds} {w.pivots} {w.facts} {w.divisors}", toString ((← IO.monoMsNow) - t), (reply.replace "Cleap.Bridge.M30Bound.Stop." ""), proof])
