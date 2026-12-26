import Asked
import Lean

/-!
# The measurement of step M98 (doc/TASK-LEAN-AFTER-867.md, M98)

`m98 FILE SEARCHES forward|backward`: for each request of FILE a line with its name, how the finder ends on the original rows and after the chain, and for a case the columns of `heads`. The first SEARCHES cases also
have the finder run by the kernel. `PROTOCOL.md` says what is measured. **A theorem that the kernel refuses ends the run**, but for `searching`.
-/

open Lean Cleap.Bridge
open Cleap.Bridge.M21Client (Guards)
open Cleap.Bridge.M23Round
open M98Asked

deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation

namespace M98Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String (List Int × Int) := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

structure Request where
  name : String
  unknowns : Nat
  guards : Guards

def readRequest (s : String) : Except String Request := do
  let [name, _, n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

/-- Adds the theorem `e = true` and gives the nanoseconds, or the kernel's error. The environment is thrown away. -/
def kernel (env : Environment) (e : Expr) : IO (Except String Nat) := do
  let bool := mkConst ``Bool
  let yes := mkConst ``Bool.true
  let type := mkApp3 (mkConst ``Eq [Level.one]) bool e yes
  let value := mkApp2 (mkConst ``Eq.refl [Level.one]) bool yes
  let t0 ← IO.monoNanosNow
  let r := env.addDeclCore 0 0 (.thmDecl { name := `asked, levelParams := [], type, value }) none
  match r with
  | .ok env' =>
    let there := env'.constants.contains `asked
    let t1 ← IO.monoNanosNow
    unless there do throw (.userError "the theorem isn't there")
    return .ok (t1 - t0)
  | .error _ => return .error "refused"

def heads : List String := ["name", "directly", "after", "links", "last", "lines", "linesDirect", "building", "direct", "carried", "carrying", "searching"]

def must (what : String) : Except String Nat → IO Nat
  | .ok t => return t
  | .error e => throw (.userError s!"{what}: {e}")

def said : Except String Derivation → String
  | .ok _ => "excluded"
  | .error e => e

def one (env : Environment) (r : Request) (search forward : Bool) : IO (Bool × String) := do
  let (n, s) := (r.unknowns, r.guards)
  let d := direct n s
  let a := after n s
  let o := chainOf n s
  let links := o.chain.counts.length
  let start := [r.name, said d, said a, toString links]
  match a with
  | .error _ => return (false, "\t".intercalate start)
  | .ok D =>
    if links = 0 then return (false, "\t".intercalate start)
    let E := M88Plan.translate true o.chain D
    let ask (f : Name) (args : List Expr) : Expr := mkAppN (mkConst f) (#[toExpr n, toExpr s] ++ args.toArray)
    let runDirect : IO (Option Nat) := match d with
      | .ok D => some <$> (kernel env (ask ``checks [toExpr D]) >>= must "direct")
      | .error _ => return none
    let runCarried := kernel env (ask ``checks [toExpr E]) >>= must "carried"
    let runCarrying := kernel env (ask ``carrying [toExpr D]) >>= must "carrying"
    let (t1, t2, t3) ← if forward then do
        let a ← runDirect; let b ← runCarried; let c ← runCarrying
        pure (a, b, c)
      else do
        let c ← runCarrying; let b ← runCarried; let a ← runDirect
        pure (a, b, c)
    let t0 ← kernel env (ask ``building []) >>= must "building"
    let t4 ← if search && d.isOk then
        match ← kernel env (ask ``searching []) with
        | .ok t => pure (toString t)
        | .error e => pure e
      else pure "-"
    let shown := fun (x : Option Nat) => (x.map toString).getD "-"
    let direct := match d with
      | .ok D => some D.lines.length
      | .error _ => none
    return (true, "\t".intercalate (start ++ [toString D.lines.length, toString E.lines.length, shown direct, toString t0, shown t1, toString t2, toString t3, t4]))

end M98Measure

open M98Measure in
def main (args : List String) : IO Unit := do
  let [file, searches, way] := args | throw (.userError "m98 FILE SEARCHES forward|backward")
  let searches ← IO.ofExcept (number searches)
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Asked }] {}
  IO.println ("\t".intercalate heads)
  let mut left := searches
  for line in ← IO.FS.lines file do
    let r ← IO.ofExcept (readRequest line)
    let (case, text) ← one env r (0 < left) (way == "forward")
    if case then left := left - 1
    IO.println text
    (← IO.getStdout).flush
