import Asked
import Cleap.Bridge.M46Allow
import Cleap.Bridge.M88Plan
import Lean

/-!
# The measurement of step M101 (doc/TASK-LEAN-AFTER-867.md, M101)

`m101 FILE LIMIT forward|backward`: step M88's cases, and for each a line for every derivation in `ways`, with the columns of `heads`. `PROTOCOL.md` says what they are. **A pruned derivation that the
check or the kernel refuses ends the run.**
-/

open Lean Cleap.Bridge
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M101Prune
open M101Asked

deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation

namespace M101Measure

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

/-! ## Counts -/

/-- Each line's number, once for each time it is named. -/
def namings (D : Derivation) : List Nat := D.lines.flatMap (fun l => ruleLines l.how) ++ lineOf D.last

structure Counts where
  lines : Nat
  /-- How often a line is named, by a line or by the end. -/
  names : Nat
  /-- Lines that are named more than once. -/
  several : Nat
  /-- Lines that say what an earlier one says. -/
  again : Nat

def counts (D : Derivation) : Counts :=
  let ns := namings D
  let says := D.lines.map (·.says)
  { lines := D.lines.length, names := ns.length, several := ((List.range D.lines.length).filter fun i => 1 < ns.count i).length, again := says.length - says.eraseDups.length }

def Counts.cells (c : Counts) : List String := [c.lines, c.names, c.several, c.again].map toString

/-- Whether `keep` is closed, by its definition. -/
def closed (keep : Nat → Bool) (D : Derivation) : Bool :=
  (D.lines.zipIdx.all fun (l, i) => !keep i || (ruleLines l.how).all fun j => !(decide (j < i)) || keep j) && (lineOf D.last).all fun j => !(decide (j < D.lines.length)) || keep j

/-! ## The run -/

def excluded (n : Nat) (gs : List Con) : Option Derivation :=
  match (M46Allow.find { pivots := 1000 } n gs).1 with
  | .replied (.excluded D _) => some D
  | _ => none

def heads : List String := ["name", "way", "picks", "last", "lines", "names", "several", "again", "lines'", "names'", "several'", "again'", "same", "prune", "check", "check'", "kernel", "kernel'", "within"]

def one (env : Environment) (r : Request) (limit : Nat) (forward : Bool) : IO (List String) := do
  let n := r.unknowns
  let gs := rowsOf r.rows
  let o := M53Mixed.run limit n ((List.range n).drop 1) (M70Before.pairs gs)
  let some D := excluded o.m (M29Range.consOf o.out) | return []
  if o.chain.counts.length = 0 then return []
  let picks share := ((M88Plan.plan share o.chain (M88Plan.named D)).2.map (·.picks.length)).sum
  let shared := M88Plan.translate true o.chain D
  let ways := [("last", 0, D), ("copied", picks false, M88Plan.translate false o.chain D), ("shared", picks true, shared)] ++
    (excluded n gs).toList.map fun D => ("direct", 0, D)
  ways.mapM fun (way, picks, E) => do
    let (m, rows) := if way == "last" then (o.m, (o.out : Rows)) else (n, r.rows)
    let (F, prune) ← timed fun _ => compact E
    let (a, c) ← timed fun _ => check m (rowsOf rows) E
    let (b, c') ← timed fun _ => check m (rowsOf rows) F
    ensure (a = none && b = none) "refused"
    ensure (closed (needed E) E) "not closed"
    ensure ((find m (rowsOf rows) E.lines E.lines.length E.last).toOption == (find m (rowsOf rows) F.lines F.lines.length F.last).toOption) "another end"
    ensure ((List.range F.lines.length).all fun j => ((oldLine (needed E) E j).bind (E.lines[·]?)).map (·.says) == F.lines[j]?.map (·.says)) "oldLine"
    ensure (compact F == F) "twice"
    let ask (f : Name) (D : Derivation) : Expr := mkAppN (mkConst f) #[toExpr m, toExpr rows, toExpr D]
    -- where nothing goes, the two derivations are the same term, and one time stands for both
    let ks ← if E == F then do
        let k ← kernel env (ask ``checks E)
        let w ← kernel env (ask ``compacts E)
        pure [k, k, w]
      else if forward then do
        let k ← kernel env (ask ``checks E); let k' ← kernel env (ask ``checks F); let w ← kernel env (ask ``compacts E)
        pure [k, k', w]
      else do
        let w ← kernel env (ask ``compacts E); let k' ← kernel env (ask ``checks F); let k ← kernel env (ask ``checks E)
        pure [k, k', w]
    return "\t".intercalate ([r.name, way, toString picks, toString D.lines.length] ++ (counts E).cells ++ (counts F).cells ++ [toString (F == compact shared)] ++ ([prune, c, c'] ++ ks).map toString)

end M101Measure

open M101Measure in
def main (args : List String) : IO Unit := do
  let [file, limit, way] := args | throw (.userError "m101 FILE LIMIT forward|backward")
  let limit ← IO.ofExcept (number limit)
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Asked }] {}
  IO.println ("\t".intercalate heads)
  for line in ← IO.FS.lines file do
    for s in ← one env (← IO.ofExcept (readRequest line)) limit (way == "forward") do IO.println s
    (← IO.getStdout).flush
