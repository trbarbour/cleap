import Measure

/-!
# Every recorded derivation as a theorem, checked by the kernel (step M30)

`M30_REQUESTS=DIR/known.in lake lean Replay.lean` in this directory. For each request that `found.tsv` has as excluded it adds the theorem
`¬ Derives .nil (query n s) (.ofNat v)`, or `Excl .nil (query n s)` where no value was requested, with `rfl` for step M23's check. The derivation is
read from the file, so the finder has no part in this. An axiom other than `propext` and `Quot.sound` is an error. The control is the first line
with the constant of its last line raised by one: the kernel must refuse it. The frame is that of `scripts/m23/Replay.lean`.
-/

open Lean Meta Elab Command
open Cleap.Bridge.M21Client (query)
open Cleap.Bridge.M23Round
open M30Measure

deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation

namespace M30Replay

theorem excluded (n : Nat) (s : List (List Int × Int)) (v : Nat) (D : Derivation)
    (h : (checkValue .nil (query n s) (.ofNat v) D).isNone = true) : ¬ Cleap.Source.Derives .nil (query n s) (.ofNat v) :=
  value_excl (Option.isNone_iff_eq_none.mp h) (Cleap.Source.Total.ofNat v)

theorem noResult (n : Nat) (s : List (List Int × Int)) (D : Derivation)
    (h : (checkGuards .nil (query n s) D).isNone = true) : Cleap.Bridge.AbsRules.Excl .nil (query n s) :=
  guards_excl (Option.isNone_iff_eq_none.mp h)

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
  let parts ← (how.splitOn "+").mapM readPart
  return ⟨.sum (parts.map fun p => ((p.1 : Int), p.2)), row⟩

def readDerivation (s : String) : Except String Derivation := do
  let parts := s.splitOn ";"
  let some last := parts.getLast? | throw s
  return ⟨← parts.dropLast.mapM readLine, ← readSrc (last.drop 1).toString⟩

/-- The proof for one request, and its type. The kernel unfolds the check in the type of `rfl`. -/
def proof (r : Request) (D : Derivation) : MetaM (Expr × Expr) := do
  let (f, args) := match r.value with
    | some v => (``excluded, #[toExpr r.unknowns, toExpr r.guards, toExpr v, toExpr D])
    | none => (``noResult, #[toExpr r.unknowns, toExpr r.guards, toExpr D])
  let unfinished := mkAppN (mkConst f) args
  let .forallE _ ok type _ ← whnfCore (← inferType unfinished) | throwError "no premise"
  return (mkApp unfinished (mkExpectedPropHint (← mkEqRefl (mkConst ``true)) ok), type)

def add (name : Name) (type value : Expr) : MetaM Nat := do
  let t0 ← IO.monoNanosNow
  let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value }) none
  let t1 ← IO.monoNanosNow
  setEnv env
  return (t1 - t0) / 1000

def raised (D : Derivation) : Derivation :=
  { D with lines := D.lines.dropLast ++ (D.lines.getLast?.map fun l => { l with says := (l.says.1, l.says.2 + 1) }).toList }

def replay : MetaM Unit := do
  let some file ← IO.getEnv "M30_REQUESTS" | throwError "M30_REQUESTS isn't set"
  let requests ← requests file
  let found ← IO.FS.lines "found.tsv"
  unless requests.size = found.size do throwError "other requests"
  let mut times := #[]
  for (line, r) in found.toList.zip requests.toList do
    let [name, value, reply, _, _, _, text] := line.splitOn "\t" | throwError line
    unless name = r.name && value = (r.value.elim "any" toString) do throwError "{name}: another request"
    if reply != "excluded" then continue
    let D ← ofExcept (readDerivation text)
    unless showDerivation D = text do throwError "{name}: read as another derivation"
    if times.isEmpty then
      let (value, type) ← proof r (raised D)
      let refused ← try discard <| add `control type value; pure false catch _ => pure true
      unless refused do throwError "a wrong derivation was accepted"
    let (value, type) ← proof r D
    let thm := Name.mkSimple s!"answer{times.size}"
    times := times.push (← add thm type value)
    for ax in ← collectAxioms thm do
      unless [``propext, ``Quot.sound].contains ax do throwError "{name}: {ax}"
  let sorted := times.qsort (· < ·)
  IO.println s!"{times.size} theorems, control refused; microseconds in the kernel: median {sorted[times.size / 2]!}, most {sorted.back!}"

set_option maxHeartbeats 0 in
run_meta replay

end M30Replay
