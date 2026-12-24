import Cleap.Bridge.REP4Store

/-!
# What the store representations cost (step REP4, doc/TASK-REP4.md, "Controls and decision")

`rep4` times each store on three inputs, five times in turn, and prints the median and the range in milliseconds. The
parts are timed apart: the writes, the reads after them, and one conversion each. The checksum of the reads must be the
same for every store; the program stops if it isn't. Outside the build and CI. No proof depends on it.
-/

open Cleap.REP4

def allKeys (n : Nat) : Enumeration (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

/-- Write `w` bindings: every key once, and then the first key again and again. -/
@[noinline] def writes {n : Nat} (S : Store (Fin (n + 1)) Nat) (w : Nat) : S.State := Id.run do
  let mut s := S.empty
  for i in [0:w] do s := S.update (if h : i < n + 1 then ⟨i, h⟩ else 0) i s
  return s

/-- Read `r` times, the keys in turn. -/
@[noinline] def reads {n : Nat} (S : Store (Fin (n + 1)) Nat) (r : Nat) (s : S.State) : Nat := Id.run do
  let mut sum := 0
  for i in [0:r] do sum := sum + (S.lookup s (Fin.ofNat (n + 1) i)).getD 0
  return sum

/-- Milliseconds, and a number that forces the work. -/
def timed (work : IO Nat) : IO (Float × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← work
  let t1 ← IO.monoNanosNow
  return ((t1 - t0).toFloat / 1e6, r)

def summary (ts : List Float) : String :=
  let ts := (ts.toArray.qsort (· < ·))
  let show2 (x : Float) := ((toString ((x * 1000).round / 1000)).dropEnd 3).toString
  s!"{show2 ts[ts.size / 2]!} ({show2 ts[0]!}-{show2 ts[ts.size - 1]!})"

/-- One input: the keys, the writes and the reads. -/
def sample (name : String) (n w r : Nat) : IO Unit := do
  let E := allKeys (n + 1)
  let L := lists (Fin (n + 1)) Nat
  let stores : List (String × Store (Fin (n + 1)) Nat) :=
    [("lists", L), ("tables", tables _ _), ("tidy", tidy _ _), ("normals", normals E _)]
  let mut rows : List (String × Float × Float) := []
  let mut sums : List Nat := []
  let mut conv : List (String × Float × Nat) := []
  for _ in [0:5] do
    for (s, S) in stores do
      let cell ← IO.mkRef S.empty
      let (tw, _) ← timed do cell.set (← IO.lazyPure fun _ => writes S w); return 0
      let state ← cell.get
      let (tr, sum) ← timed (IO.lazyPure fun _ => reads S r state)
      rows := rows ++ [(s, tw, tr)]; sums := sums ++ [sum]
    let raw := writes L w
    let table := writes (tables _ _) w
    let (t1, k1) ← timed (IO.lazyPure fun _ => (normal E raw).length)
    let (t2, k2) ← timed (IO.lazyPure fun _ => (expand E table).length)
    let small := normal E raw
    let (t3, k3) ← timed (IO.lazyPure fun _ => reads L r small)
    unless sums.all (· == k3) do throw (IO.userError "the stores disagree")
    conv := conv ++ [("raw list to normal form", t1, k1), ("table to list", t2, k2), ("reads of the normal form", t3, k1)]
  IO.println s!"{name}: {n + 1} keys, {w} writes, {r} reads; {(writes L w).length} bindings raw"
  for (s, _) in stores do
    let of := rows.filter (·.1 == s)
    IO.println s!"  {s}\twrites {summary (of.map (·.2.1))}\treads {summary (of.map (·.2.2))}"
  for s in ["raw list to normal form", "table to list", "reads of the normal form"] do
    let of := conv.filter (·.1 == s)
    IO.println s!"  {s}\t{summary (of.map (·.2.1))}\t{(of.map (·.2.2)).headD 0} bindings"

def main : IO Unit := do
  sample "short" 7 8 8000
  sample "shadow-heavy" 7 8000 8000
  sample "many keys, no shadow" 999 1000 8000
