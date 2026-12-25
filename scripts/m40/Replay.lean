import Measure

/-!
# Every result as a theorem, checked by the kernel (step M40)

`M40_DIR=DIR lake lean Replay.lean` in this directory, after `run.sh DIR --z3`. For each line of DIR/points.tsv it adds the theorem that the numbers there
give a result of the original term: `∃ v, Total v ∧ Derives .nil (query n s) v`, or `Derives .nil (query n s) (.ofNat v)` where one value is asked for.
The proof is `rfl` for the check on the term. The numbers are read from the file, so no search has a part in this. An axiom other than `propext` and
`Quot.sound` is an error. The controls are the lines of DIR/wrong.tsv: numbers that satisfy all guards but one. The kernel must refuse each of them, and
accept that the check names that guard. The frame is that of `scripts/m34/Replay.lean`.
-/

open Lean Meta Elab Command
open Cleap.Source (Total Derives)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M40Point
open M40Measure

namespace M40Replay

theorem anyResult (n : Nat) (s : Guards) (y : List Nat) (h : (recoverAny (given y) .nil (query n s)).isFound = true) :
    ∃ v, Total v ∧ Derives .nil (query n s) v := recoverAny_sound h

theorem valueResult (n : Nat) (s : Guards) (v : Nat) (y : List Nat) (h : (recoverValue (given y) .nil (query n s) (.ofNat v)).isFound = true) :
    Derives .nil (query n s) (.ofNat v) := recoverValue_sound h

/-- The guard that refuses the numbers. -/
def refusedAt (n : Nat) (s : Guards) (y : List Nat) : Option Nat :=
  match recoverAny (given y) .nil (query n s) with
  | .refused _ (.guard g) => some g
  | _ => none

/-- The proof for one request, and its type. The kernel unfolds the check in the type of `rfl`. -/
def proof (r : Request) (y : List Nat) : MetaM (Expr × Expr) := do
  let unfinished := match r.value with
    | none => mkAppN (mkConst ``anyResult) #[toExpr r.unknowns, toExpr r.guards, toExpr y]
    | some v => mkAppN (mkConst ``valueResult) #[toExpr r.unknowns, toExpr r.guards, toExpr v, toExpr y]
  let .forallE _ ok type _ ← whnfCore (← inferType unfinished) | throwError "no premise"
  return (mkApp unfinished (mkExpectedPropHint (← mkEqRefl (mkConst ``true)) ok), type)

/-- Adds the theorem, and says how long the kernel took, in microseconds. -/
def add (name : Name) (type value : Expr) : MetaM Nat := do
  let t0 ← IO.monoNanosNow
  let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value }) none
  let t1 ← IO.monoNanosNow
  setEnv env
  return (t1 - t0) / 1000

def readNumbers (s : String) : Except String (List Nat) := (s.splitOn ",").mapM number

def replay : MetaM Unit := do
  let some dir ← IO.getEnv "M40_DIR" | throwError "M40_DIR isn't set"
  let mut times := #[]
  for text in ← IO.FS.lines s!"{dir}/points.tsv" do
    let [name, value, n, guards, ys] := text.splitOn "\t" | throwError text
    let r ← ofExcept (readRequest s!"{name}\t{value}\t{n}\t{guards}")
    let (value, type) ← proof r (← ofExcept (readNumbers ys))
    times := times.push (← add (Name.mkSimple s!"result{times.size}") type value, name)
  let theorems := times.size
  for i in List.range theorems do
    for ax in ← collectAxioms (Name.mkSimple s!"result{i}") do
      unless [``propext, ``Quot.sound].contains ax do throwError "{times[i]!.2}: {ax}"
  let (new, old) := times.partition (·.2.startsWith "L:")
  for (title, part) in [("the sets of step M34", old), ("far", new)] do
    let sorted := part.qsort (·.1 < ·.1)
    IO.println s!"{title}: {sorted.size} theorems; microseconds in the kernel: median {sorted[sorted.size / 2]!.1}, {""
      }99% {sorted[sorted.size * 99 / 100]!.1}, most {sorted.back!}"
  let mut refused := 0
  for text in ← IO.FS.lines s!"{dir}/wrong.tsv" do
    let [name, value, n, guards, i, ys] := text.splitOn "\t" | throwError text
    let r ← ofExcept (readRequest s!"{name}\t{value}\t{n}\t{guards}")
    let y ← ofExcept (readNumbers ys)
    let (value, type) ← proof r y
    unless ← (try discard <| add `control type value; pure false catch _ => pure true) do throwError "{name}: wrong numbers were accepted"
    if r.value.isNone then
      let named := mkApp3 (mkConst ``refusedAt) (toExpr r.unknowns) (toExpr r.guards) (toExpr y)
      let guard := toExpr (some (← ofExcept (number i)))
      discard <| add (Name.mkSimple s!"refused{refused}") (← mkEq named guard) (← mkEqRefl guard)
    refused := refused + 1
  IO.println s!"{refused} controls refused, each at the guard that was left out"

set_option maxHeartbeats 0 in
run_meta replay

end M40Replay
