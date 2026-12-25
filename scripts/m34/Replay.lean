import Measure

/-!
# Every tree with a split as a theorem, checked by the kernel (step M34)

`lake lean Replay.lean` in this directory. For each line of `gained.tsv`, the requests that step M30 leaves open and this step excludes, it adds the
theorem `Excl .nil (query n s)`, with `rfl` for the check of `M34Split`. The tree is read from the file, so the finder has no part in this. An axiom
other than `propext` and `Quot.sound` is an error. The controls are each tree with its first two sides exchanged, and with its first number one
higher: the kernel must refuse them. The frame is that of `scripts/m30/Replay.lean`.
-/

open Lean Meta Elab Command
open Cleap.Bridge.M21Client (query)
open Cleap.Bridge.M23Round (Src Rule Line Derivation)
open Cleap.Bridge.M34Split
open M34Measure

deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation
deriving instance ToExpr for Tree

namespace M34Replay

theorem noResult (n : Nat) (s : List (List Int × Int)) (T : Tree) (h : (checkGuards .nil (query n s) T).isNone = true) :
    Cleap.Bridge.AbsRules.Excl .nil (query n s) := guards_excl (Option.isNone_iff_eq_none.mp h)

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

/-- The text without its braces, cut at the bars outside inner braces. -/
def pieces (s : String) : List String :=
  let (done, now, _) := s.toList.foldl (init := (([] : List String), "", (0 : Nat))) fun (done, now, depth) c =>
    if c == '|' && depth == 0 then (now :: done, "", 0)
    else (done, now.push c, if c == '{' then depth + 1 else if c == '}' then depth - 1 else depth)
  (now :: done).reverse

def readTree : Nat → String → Except String Tree
  | 0, s => throw s
  | fuel + 1, s => do
    unless s.startsWith "{" do return .leaf (← readDerivation s)
    let [place, below, above] := pieces ((s.drop 1).dropEnd 1).toString | throw s
    let [j, k] := place.splitOn ":" | throw s
    return .split (← number j) (← number k) (← readTree fuel below) (← readTree fuel above)

/-! ## The theorems -/

/-- The proof for one request, and its type. The kernel unfolds the check in the type of `rfl`. -/
def proof (r : Request) (T : Tree) : MetaM (Expr × Expr) := do
  let unfinished := mkAppN (mkConst ``noResult) #[toExpr r.unknowns, toExpr r.guards, toExpr T]
  let .forallE _ ok type _ ← whnfCore (← inferType unfinished) | throwError "no premise"
  return (mkApp unfinished (mkExpectedPropHint (← mkEqRefl (mkConst ``true)) ok), type)

def add (name : Name) (type value : Expr) : MetaM Nat := do
  let t0 ← IO.monoNanosNow
  let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value }) none
  let t1 ← IO.monoNanosNow
  setEnv env
  return (t1 - t0) / 1000

def wrong : Tree → List Tree
  | .leaf _ => []
  | .split j k T U => [.split j k U T, .split j (k + 1) T U]

def replay : MetaM Unit := do
  let mut times := #[]
  let mut refused := 0
  for text in ← IO.FS.lines "gained.tsv" do
    let [name, n, guards, tree] := text.splitOn "\t" | throwError text
    let r ← ofExcept (readRequest s!"{name}\tany\t{n}\t{guards}")
    let T ← ofExcept (readTree 50 tree)
    unless showTree T = tree && T.size.splits > 0 do throwError "{name}: read as another tree"
    for W in wrong T do
      let (value, type) ← proof r W
      unless ← (try discard <| add `control type value; pure false catch _ => pure true) do throwError "{name}: a wrong tree was accepted"
      refused := refused + 1
    let (value, type) ← proof r T
    let thm := Name.mkSimple s!"answer{times.size}"
    times := times.push (← add thm type value)
    for ax in ← collectAxioms thm do
      unless [``propext, ``Quot.sound].contains ax do throwError "{name}: {ax}"
  let sorted := times.qsort (· < ·)
  IO.println s!"{times.size} theorems, {refused} wrong trees refused; microseconds in the kernel: median {sorted[times.size / 2]!}, most {sorted.back!}"

set_option maxHeartbeats 0 in
run_meta replay

end M34Replay
