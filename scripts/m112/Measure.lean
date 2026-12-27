import Asked
import Cleap.Bridge.M46Allow
import Cleap.Bridge.M88Plan
import Lean

/-!
# The measurement of step M112 (doc/TASK-LEAN-AFTER-928.md, M112)

`m112 cases FILE LIMIT forward|backward`: step M88's cases, the finder's derivation and the translated one. `m112 long LENGTHS forward|backward`: made derivations. One line for each derivation, with the
columns of `heads`. `PROTOCOL.md` says what is measured. **Where a check refuses, or two checks differ, the run ends.**
-/

open Lean Cleap.Bridge
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M112Store
open M112Asked

deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation
deriving instance ToExpr for Tree
deriving instance ToExpr for Given

namespace M112Measure

abbrev Rows := List (List Int × Int)

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String (List Int × Int) := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

structure Request where
  name : String
  unknowns : Nat
  rows : Rows

def readRequest (s : String) : Except String Request := do
  let [name, _, n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

def ensure (ok : Bool) (what : String) : IO Unit := unless ok do throw (.userError what)

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- Adds the theorem `e = true` and gives the nanoseconds. The environment is thrown away. -/
def kernel (env : Environment) (e : Expr) : IO Nat := do
  let bool := mkConst ``Bool
  let yes := mkConst ``Bool.true
  let type := mkApp3 (mkConst ``Eq [Level.one]) bool e yes
  let value := mkApp2 (mkConst ``Eq.refl [Level.one]) bool yes
  let t0 ← IO.monoNanosNow
  match env.addDeclCore 0 0 (.thmDecl { name := `asked, levelParams := [], type, value }) none with
  | .ok env' =>
    let there := env'.constants.contains `asked
    let t1 ← IO.monoNanosNow
    ensure there "the theorem isn't there"
    return t1 - t0
  | .error _ => throw (.userError "the kernel refuses")

def heads : List String := ["name", "way", "lines", "writeList", "writeTree", "list", "tree", "given", "near"]

/-- One derivation: the time to write its term as a list and as a tree, and the kernel's time for each check. -/
def one (env : Environment) (name way : String) (n : Nat) (rows : Rows) (D : Derivation) (forward : Bool) : IO String := do
  let gs := rowsOf rows
  let said := check n gs D
  ensure (said = none && checkTree n gs D = said && checkGiven n gs (.of D) = some said && checkNear n gs D = said) s!"{name} {way}: refused, or two answers"
  let (d, wl) ← timed fun _ => toExpr D
  let (g, wt) ← timed fun _ => toExpr (Given.of D)
  let ask (f : Name) (x : Expr) : Expr := mkAppN (mkConst f) #[toExpr n, toExpr rows, x]
  let asks := [ask ``list d, ask ``tree d, ask ``given g, ask ``M112Asked.near d]
  let ks ← if forward then asks.mapM (kernel env) else (·.reverse) <$> asks.reverse.mapM (kernel env)
  return "\t".intercalate ([name, way, toString D.lines.length] ++ ([wl, wt] ++ ks).map toString)

def excluded (n : Nat) (gs : List Con) : Option Derivation :=
  match (M46Allow.find { pivots := 1000 } n gs).1 with
  | .replied (.excluded D _) => some D
  | _ => none

/-- A request of step M88's sets: the finder's derivation, and the one carried back through the eliminations, where there are. -/
def ordinary (env : Environment) (r : Request) (limit : Nat) (forward : Bool) : IO (List String) := do
  let n := r.unknowns
  let gs := rowsOf r.rows
  let o := M53Mixed.run limit n ((List.range n).drop 1) (M70Before.pairs gs)
  let carried := if o.chain.counts.length = 0 then [] else (excluded o.m (M29Range.consOf o.out)).toList.map fun D => ("carried", M88Plan.translate true o.chain D)
  (carried ++ (excluded n gs).toList.map fun D => ("finder", D)).mapM fun (way, D) => one env r.name way n r.rows D forward

/-! ## Made derivations

Two rows, `x + 1 ≤ y` and `y ≤ x`. Each line but the last says the first again, from an earlier line. The rows that are taken 0 times are looked up like any other. The last line adds the second row. -/

def madeRows : Rows := [([1, -1, 0], 1), ([-1, 1, 0], 0)]

/-- Which earlier lines line `i` names, for `i ≥ 1`. -/
def shapes : List (String × (Nat → List Nat)) := [
  -- its neighbour
  ("chain", fun i => [i - 1]),
  -- its neighbour, and the first line
  ("first", fun i => [i - 1, 0]),
  -- the first two lines
  ("early", fun i => [0, 1 % i]),
  -- two lines anywhere before it
  ("spread", fun i => [i * i * 31 % 1009 % i, i * i * 17 % 997 % i]),
  -- no line, only a row
  ("rows", fun _ => [])]

def made (refs : Nat → List Nat) (count : Nat) : Derivation :=
  let line (i : Nat) : Line :=
    let named := if i = 0 then [] else refs i
    let parts : List (Int × Src) := match named with
      | [] => [(1, .row 0)]
      | j :: js => (1, .line j) :: js.map fun j => (0, .line j)
    ⟨.sum parts, ([1, -1, 0], 1)⟩
  ⟨(List.range (count - 1)).map line ++ [⟨.sum [(1, .line (count - 2)), (1, .row 1)], ([0, 0, 0], 1)⟩], .line (count - 1)⟩

end M112Measure

open M112Measure in
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Asked }] {}
  IO.println ("\t".intercalate heads)
  match args with
  | ["cases", file, limit, way] =>
    let limit ← IO.ofExcept (number limit)
    for line in ← IO.FS.lines file do
      for s in ← ordinary env (← IO.ofExcept (readRequest line)) limit (way == "forward") do IO.println s
      (← IO.getStdout).flush
  | ["long", lengths, way] =>
    for count in ← IO.ofExcept ((lengths.splitOn ",").mapM number) do
      for (shape, refs) in shapes do
        IO.println (← one env s!"made-{count}" shape 3 madeRows (made refs count) (way == "forward"))
        (← IO.getStdout).flush
  | _ => throw (.userError "m112 cases FILE LIMIT forward|backward, or m112 long LENGTHS forward|backward")
