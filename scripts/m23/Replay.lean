import Measure

/-!
# Every recorded derivation as a theorem, checked by the kernel (step M23)

`lake env lean -j1 Replay.lean` in this directory. For each line of `derivations.tsv` it builds the system again from its seed and adds the theorem
`¬ Derives .nil (query n s) (.ofNat v)`, or `Excl .nil (query n s)` where no value was requested, with `rfl` for the check. A derivation that
doesn't check is an error, and so is an axiom other than `propext` and `Quot.sound`. It prints the microseconds of the kernel. The control is the
first line with the constant of its last line raised by one: the kernel must refuse it.
-/

open Lean Meta Elab Command
open Cleap.Bridge.M23Round

deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation

namespace M23Replay

theorem excluded (n : Nat) (s : List (List Int × Int)) (v : Nat) (D : Derivation)
    (h : (checkValue .nil (query n s) (.ofNat v) D).isNone = true) : ¬ Cleap.Source.Derives .nil (query n s) (.ofNat v) :=
  value_excl (Option.isNone_iff_eq_none.mp h) (Cleap.Source.Total.ofNat v)

theorem noResult (n : Nat) (s : List (List Int × Int)) (D : Derivation)
    (h : (checkGuards .nil (query n s) D).isNone = true) : Cleap.Bridge.AbsRules.Excl .nil (query n s) :=
  guards_excl (Option.isNone_iff_eq_none.mp h)

/-! ## Reading -/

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

/-! ## The theorems -/

/-- The proof of one line, and its type. The kernel unfolds the check in the type of `rfl`. -/
def proof (value : String) (n : Nat) (s : List (List Int × Int)) (D : Derivation) : MetaM (Expr × Expr) := do
  let (f, args) := match value.toNat? with
    | some v => (``excluded, #[toExpr n, toExpr s, toExpr v, toExpr D])
    | none => (``noResult, #[toExpr n, toExpr s, toExpr D])
  let partialProof := mkAppN (mkConst f) args
  let .forallE _ ok type _ ← whnfCore (← inferType partialProof) | throwError "no premise"
  return (mkApp partialProof (mkExpectedPropHint (← mkEqRefl (mkConst ``true)) ok), type)

def add (name : Name) (type value : Expr) : MetaM Nat := do
  let t0 ← IO.monoNanosNow
  let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value }) none
  let t1 ← IO.monoNanosNow
  setEnv env
  return (t1 - t0) / 1000

def raised (D : Derivation) : Derivation :=
  { D with lines := D.lines.dropLast ++ (D.lines.getLast?.map fun l => { l with says := (l.says.1, l.says.2 + 1) }).toList }

def replay : MetaM Unit := do
  let mut k := 0
  let all ← requests "derivations.tsv"
  for (line, name, value, n, s) in (← IO.FS.lines "derivations.tsv").toList.zip all do
    let [_, _, mode, text] := line.splitOn "\t" | throwError line
    let D ← ofExcept (readDerivation text)
    unless showDerivation D = text do throwError "{name}: read as another derivation"
    if k = 0 then
      let (value, type) ← proof value n s (raised D)
      let refused ← try discard <| add `control type value; pure false catch _ => pure true
      unless refused do throwError "a wrong derivation was accepted"
    let (proof, type) ← proof value n s D
    let thm := Name.mkSimple s!"answer{k}"
    let t ← add thm type proof
    for ax in ← collectAxioms thm do
      unless [``propext, ``Quot.sound].contains ax do throwError "{name}: {ax}"
    IO.println s!"{name}\t{value}\t{mode}\t{t}\t{D.lines.length}"
    k := k + 1

set_option maxHeartbeats 0 in
run_meta replay

end M23Replay
