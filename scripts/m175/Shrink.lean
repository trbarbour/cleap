import Common
import Cleap.Bridge.M175Order

/-!
# Smaller requests that lose their answer (step M175)

    shrink FILE

As step M155's program, for another loss. From each request of FILE that the command's search answers and the same search with easy facts first doesn't: a guard or an unknown is left out, or a number gets smaller, as long as this stays so. Then no such step is left. A long number is halved at the least, not made smaller by one.
-/

open Cleap.Bridge
open M155

def lost (r : Request) : Bool :=
  (M113Look.run r.n r.guards last).found.answers && !(M175Order.runBy (M175Order.firstOf (M175Order.easy 128 1000)) r.n r.guards last).found.answers

def smaller (x : Int) : List Int :=
  (([0, x.sign] ++ [64, 16, 4, 1].map fun k => x.tdiv (2 ^ k)) ++ if x.natAbs ≤ 100 then [x - x.sign] else []).filter (·.natAbs < x.natAbs) |>.eraseDups

def steps (r : Request) : List Request :=
  (List.range r.rows.length).map (fun i => { r with rows := r.rows.eraseIdx i }) ++
  (if r.n > 1 then (List.range r.n).map fun j => { r with n := r.n - 1, rows := r.rows.map fun (cs, k) => (cs.eraseIdx j, k) } else []) ++
  r.rows.zipIdx.flatMap fun ((cs, k), i) =>
    (smaller k).map (fun k => { r with rows := r.rows.set i (cs, k) }) ++
    cs.zipIdx.flatMap fun (c, j) => (smaller c).map fun c => { r with rows := r.rows.set i (cs.set j c, k) }

partial def shrink (r : Request) : Request := ((steps r).find? lost).elim r shrink

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "shrink FILE")
  for r in ← requests file do
    if lost r then IO.println (shrink r).line
