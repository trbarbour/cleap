import Measure
import Cleap.Bridge.M28Reuse

/-!
# Reading the recorded derivations of step M23 (step M28)

The reader is a copy of the one in `scripts/m23/Replay.lean`, which can't be imported since it runs its replay when it is compiled.
-/

open Cleap.Bridge.M23Round

namespace M28

def number (s : String) : Except String Nat := (s.toNat?).elim (.error s) .ok
def integer (s : String) : Except String Int := (s.toInt?).elim (.error s) .ok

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
  let [cs, k] := says.splitOn ":" | throw s
  let row := (← (cs.splitOn ",").mapM integer, ← integer k)
  if how.startsWith "/" then
    let (d, src) ← readPart (how.drop 1).toString
    return ⟨.div d src, row⟩
  let parts ← (how.splitOn "+").mapM readPart
  return ⟨.sum (parts.map fun p => ((p.1 : Int), p.2)), row⟩

def readDerivation (s : String) : Except String Derivation := do
  let parts := s.splitOn ";"
  let some last := parts.getLast? | throw s
  return ⟨← parts.dropLast.mapM readLine, ← readSrc (last.drop 1).toString⟩

/-- A recorded derivation about one value, with its system. -/
structure Entry where
  name : String
  value : Nat
  mode : String
  n : Nat
  system : List (List Int × Int)
  D : Derivation

/-- The lines of `derivations.tsv` that are about a value. -/
def entries (file : String) : IO (List Entry) := do
  let lines := (← IO.FS.lines file).toList
  (lines.zip (← requests file)).filterMapM fun (line, name, value, n, s) => do
    let some v := value.toNat? | return none
    let [_, _, mode, text] := line.splitOn "\t" | throw (.userError line)
    let D ← IO.ofExcept (readDerivation text)
    unless showDerivation D = text do throw (.userError s!"{name}: read as another derivation")
    return some ⟨name, v, mode, n, s, D⟩

end M28
