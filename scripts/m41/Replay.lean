import Measure

/-!
# Every new exclusion as a theorem, checked by the kernel (step M41)

`lake lean Replay.lean` in this directory. For each line of `gained.tsv`, the requests that step M30 leaves open and this step excludes, it adds the theorem
`Excl .nil (query n s)`, with `rfl` for step M23's check. The derivation is read from the file, so the finder has no part in this. An axiom other than `propext`
and `Quot.sound` is an error. The controls are each derivation with its first division rounded one too far, and with its first line gone: the kernel must
refuse them. The frame is that of `scripts/m34/Replay.lean`.
-/

open Lean Meta Elab Command
open Cleap.Bridge.M21Client (query)
open Cleap.Bridge.M23Round (Src Rule Line Derivation)
open M41Measure

deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation

namespace M41Replay

theorem noResult (n : Nat) (s : List (List Int × Int)) (D : Derivation) (h : (Cleap.Bridge.M23Round.checkGuards .nil (query n s) D).isNone = true) :
    Cleap.Bridge.AbsRules.Excl .nil (query n s) := Cleap.Bridge.M23Round.guards_excl (Option.isNone_iff_eq_none.mp h)

/-! ## Reading a tree -/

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

/-! ## The theorems -/

/-- The proof for one request, and its type. The kernel unfolds the check in the type of `rfl`. -/
def proof (r : Request) (D : Derivation) : MetaM (Expr × Expr) := do
  let unfinished := mkAppN (mkConst ``noResult) #[toExpr r.unknowns, toExpr r.guards, toExpr D]
  let .forallE _ ok type _ ← whnfCore (← inferType unfinished) | throwError "no premise"
  return (mkApp unfinished (mkExpectedPropHint (← mkEqRefl (mkConst ``true)) ok), type)

def add (name : Name) (type value : Expr) : MetaM Nat := do
  let t0 ← IO.monoNanosNow
  let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value }) none
  let t1 ← IO.monoNanosNow
  setEnv env
  return (t1 - t0) / 1000

/-- The first line that divides says one more than what follows, or else the first line is left out. -/
def wrong (D : Derivation) : List Derivation :=
  let further := match D.lines.findIdx? (fun l => l.how matches .div ..) with
    | some i => [{ D with lines := D.lines.modify i fun l => { l with says := (l.says.1, l.says.2 + 1) } }]
    | none => []
  further ++ [{ D with lines := D.lines.drop 1 }]

def replay : MetaM Unit := do
  let mut times := #[]
  let mut refused := 0
  for text in ← IO.FS.lines "gained.tsv" do
    let [name, n, guards, text'] := text.splitOn "\t" | throwError text
    let r ← ofExcept (readRequest s!"{name}\tany\t{n}\t{guards}")
    let D ← ofExcept (readDerivation text')
    unless showDerivation D = text' do throwError "{name}: read as another derivation"
    for W in wrong D do
      let (value, type) ← proof r W
      unless ← (try discard <| add `control type value; pure false catch _ => pure true) do throwError "{name}: a wrong derivation was accepted"
      refused := refused + 1
    let (value, type) ← proof r D
    let thm := Name.mkSimple s!"answer{times.size}"
    times := times.push (← add thm type value)
    for ax in ← collectAxioms thm do
      unless [``propext, ``Quot.sound].contains ax do throwError "{name}: {ax}"
  let sorted := times.qsort (· < ·)
  IO.println s!"{times.size} theorems, {refused} wrong derivations refused; microseconds in the kernel: median {sorted[times.size / 2]!}, most {sorted.back!}"

set_option maxHeartbeats 0 in
run_meta replay

end M41Replay
