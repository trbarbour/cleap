import Asked
import Cleap.Bridge.M46Allow
import Lean

/-!
# The measurement of step M99 (doc/TASK-LEAN-AFTER-867.md, M99)

`m99 FILE KERNEL forward|backward` follows the streams of FILE. A line of the output for each step, with the columns of `heads`. The first KERNEL streams also ask the kernel. `PROTOCOL.md` says what is measured.
**What must hold is checked at every step, and ends the run if it doesn't.**
-/

open Lean Cleap.Bridge
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M99Keep
open M99Asked

deriving instance ToExpr for Src
deriving instance ToExpr for Rule
deriving instance ToExpr for Line
deriving instance ToExpr for Derivation

namespace M99Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Con := do
  let [cs, k] := s.splitOn ":" | throw s
  return ⟨0, ← (cs.splitOn ",").mapM integer, ← integer k⟩

def readEdit (s : String) : Except String Edit := match s.splitOn " " with
  | ["i", k, c] => return .insert (← number k) (← readRow c)
  | ["d", k] => return .delete (← number k)
  | ["s", i, j] => return .swap (← number i) (← number j)
  | ["c", k, c] => return .change (← number k) (← readRow c)
  | _ => throw s

structure Change where
  kind : String
  edits : List Edit

/-- A class, and its edits. There are none where one row is put in another order. -/
def readChange (s : String) : Except String Change := do
  let kind :: rest := s.splitOn " " | throw s
  return ⟨kind, ← (((" ".intercalate rest).splitOn "+").filter (· ≠ "")).mapM readEdit⟩

structure Stream where
  name : String
  unknowns : Nat
  rows : List Con
  changes : List Change

def readStream (s : String) : Except String Stream := do
  let [name, n, rows, changes] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow, ← (changes.splitOn "|").mapM readChange⟩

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

/-! ## The run -/

inductive Verdict where
  | excluded (D : Derivation)
  | point
  | open_

def Verdict.show : Verdict → String
  | .excluded _ => "excluded"
  | .point => "point"
  | .open_ => "open"

def search (n : Nat) (gs : List Con) : Verdict :=
  match (M46Allow.find { pivots := 1000 } n gs).1 with
  | .replied (.excluded D _) => .excluded D
  | .replied (.point ..) => .point
  | .replied (.stopped _) => .open_
  | .short .. => .open_

/-- What is kept between the steps: the whole system, and the small one with its map into the last system. -/
structure State (n : Nat) where
  whole : Kept n
  small : Kept n
  map : Option (List Nat)

/-- All edits of a step, with the map. -/
def applyAll : List Edit → List Con → Option (List Con)
  | [], gs => some gs
  | e :: es, gs => (e.apply gs).bind (applyAll es)
def stepAll : List Edit → List Nat → Option (List Nat)
  | [], m => some m
  | e :: es, m => (step e m).bind (stepAll es)

def heads : List String := ["name", "step", "class", "verdict", "rows", "keptWhole", "keptSmall", "lines", "whole", "small", "map", "look", "tSearch", "tCheck", "tWhole", "tSmall", "tMap", "tLook", "kFresh", "kCarried", "kMap"]

def lits (gs : List Con) : Rows := gs.map fun c => (c.cs, c.k)

def follow (env : Environment) (s : Stream) (ask forward : Bool) : IO Unit := do
  let n := s.unknowns
  let .excluded D := search n s.rows | return
  let some first := keep? n s.rows D | throw (.userError "the first derivation")
  let mut st : State n := ⟨first, first.narrow, some []⟩
  st := { st with map := places st.small.rows s.rows }
  let mut gs := s.rows
  let mut i := 0
  for c in s.changes do
    i := i + 1
    let some gs' := applyAll c.edits gs | throw (.userError "edits")
    let old := st
    let doSearch := timed fun _ => search n gs'
    let doWhole := timed fun _ => old.whole.reuse gs'
    let doSmall := timed fun _ => old.small.reuse gs'
    let doMap := timed fun _ => match old.map.bind (stepAll c.edits) with
      | some m => if fits m old.small.rows gs' then some m else none
      | none => none
    let doLook := timed fun _ => match places old.small.rows gs' with
      | some m => if fits m old.small.rows gs' then some m else none
      | none => none
    let ((v, tv), (w, tw), (a, ta), (m, tm), (l, tl)) ← if forward then do
        let v ← doSearch; let w ← doWhole; let a ← doSmall; let m ← doMap; let l ← doLook
        pure (v, w, a, m, l)
      else do
        let l ← doLook; let m ← doMap; let a ← doSmall; let w ← doWhole; let v ← doSearch
        pure (v, w, a, m, l)
    -- the two may have been taken from different steps
    if old.small.rows == old.whole.narrow.rows && old.small.how == old.whole.narrow.how then ensure (!w.isSome || a.isSome) "small fails"
    ensure (!m.isSome || l.isSome) "look fails"
    ensure (!l.isSome || a.isSome) "small fails and look fits"
    for E in w.toList ++ a.toList do ensure (check n gs' E = none) "reuse"
    if let .point := v then ensure a.isNone "a point and an exclusion"
    let (fresh, tc) ← match v with
      | .excluded D => do
        let (k, t) ← timed fun _ => keep? n gs' D
        ensure k.isSome "the finder's derivation"
        pure (k, t)
      | _ => pure (none, 0)
    let ks ← match ask, a, m, v with
      | true, some E, some m, .excluded D => do
        let call (f : Name) (args : List Expr) : Expr := mkAppN (mkConst f) args.toArray
        let k1 := kernel env (call ``checks [toExpr n, toExpr (lits gs'), toExpr D])
        let k2 := kernel env (call ``checks [toExpr n, toExpr (lits gs'), toExpr E])
        let k3 := kernel env (call ``mapped [toExpr m, toExpr (lits old.small.rows), toExpr (lits gs')])
        if forward then do let a ← k1; let b ← k2; let c ← k3; pure [a, b, c]
        else do let c ← k3; let b ← k2; let a ← k1; pure [a, b, c]
      | _, _, _, _ => pure []
    let yes (b : Bool) : String := if b then "1" else "0"
    let shown := if ks.isEmpty then ["-", "-", "-"] else ks.map toString
    IO.println ("\t".intercalate ([s.name, toString i, c.kind, v.show] ++ [gs'.length, old.whole.rows.length, old.small.rows.length, old.small.how.lines.length].map toString ++
      [yes w.isSome, yes a.isSome, yes m.isSome, yes l.isSome] ++ [tv, tc, tw, ta, tm, tl].map toString ++ shown))
    -- what is kept from here on
    if w.isNone then if let some k := fresh then st := { st with whole := k }
    if a.isNone then
      match fresh with
      | some k => let small := k.narrow; st := { st with small, map := places small.rows gs' }
      | none => st := { st with map := old.map.bind (stepAll c.edits) }
    else st := { st with map := m.or (l.or (places old.small.rows gs')) }
    gs := gs'

end M99Measure

open M99Measure in
def main (args : List String) : IO Unit := do
  let [file, kernels, way] := args | throw (.userError "m99 FILE KERNEL forward|backward")
  let kernels ← IO.ofExcept (number kernels)
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Asked }] {}
  IO.println ("\t".intercalate heads)
  let mut i := 0
  for line in ← IO.FS.lines file do
    follow env (← IO.ofExcept (readStream line)) (i < kernels) (way == "forward")
    i := i + 1
  (← IO.getStdout).flush
