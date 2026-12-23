/-
`bench` executable: measurements M1 and M2 of doc/TASK.md, M3 of doc/TASK-2.md.

Usage:
  lake exe bench m1              -- M1, round growth (Q2)
  lake exe bench m3              -- M3, early stop (TASK-2.md, C5)
  lake exe bench m2 <rep> <k>    -- M2, one run: rep ∈ {core, susp, thunk}, k coins
  lake exe bench                 -- both, M2 for a few sizes (time only)

Memory for M2 is the process's peak resident set (VmHWM), so each M2 variant should run
in its own process; `scripts/bench-m2.sh` does that.
-/
import KicsLean

open KicsLean

namespace Bench

/-! ## Timing and memory -/

/-- Run `f` and return its result with the elapsed milliseconds. The argument is a
function so that the work happens inside the timed region. -/
def timed {α : Type} (f : Unit → α) : IO (α × Float) := do
  let t₀ ← IO.monoNanosNow
  let a ← IO.lazyPure f
  let t₁ ← IO.monoNanosNow
  return (a, (t₁ - t₀).toFloat / 1.0e6)

/-- Peak resident set size in kB, from `/proc/self/status` (Linux only). -/
def peakKB : IO (Option Nat) := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    let line? := (s.splitOn "\n").find? (·.startsWith "VmHWM:")
    return line?.bind fun l => (((l.drop 6).trimAscii.copy).dropEnd 3).trimAscii.copy.toNat?
  catch _ => return none

/-! ## M1: round growth (Q2) -/

/-- `f 0 + … + f (n - 1)`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

/-- Size of the tree of a value at a fixed fuel: every node, with every branch of every
`choice` forced. -/
def N.L.size : N.L → Nat
  | .zero => 1
  | .succ x => size x + 1
  | .choice _ ars alts => sumBelow (fun k => size (alts k)) ars.length + 1
  | .fail => 1
  | .hole _ => 1
  | .guard _ _ x => size x + 1
  | .cut => 1

/-- `let x := free; let y := free; guard (add x y =:= 10); x`. -/
def addTo10 : Program N.L := fun n s =>
  let (s₁, s') := Supply.split s
  let (s₂, s₃) := Supply.split s'
  let x : N.L := free s₁
  let y : N.L := free s₂
  ensure.L n (unify s₃ (add.L n x y) (N.L.ofNat 10)) x

/-- `let x, y, z := free; guard (add (add x y) z =:= 6); x`: a call chain of two. -/
def nestedTo6 : Program N.L := fun n s =>
  let (s₁, s') := Supply.split s
  let (s₂, s'') := Supply.split s'
  let (s₃, s₄) := Supply.split s''
  let x : N.L := free s₁
  let y : N.L := free s₂
  let z : N.L := free s₃
  ensure.L n (unify s₄ (add.L n (add.L n x y) z) (N.L.ofNat 6)) x

/-- `let x, y, z := free; add (add x y) z`, unconstrained: fuel bounds each call chain,
so `z` gets a full budget whatever `x` and `y` used. -/
def nestedFree : Program N.L := fun n s =>
  let (s₁, s') := Supply.split s
  let (s₂, s₃) := Supply.split s'
  add.L n (add.L n (free s₁) (free s₂)) (free s₃)

/-- The flags in the report's notation: `exhaustive`, or the flags that are set. -/
def flagStr (f : Flags) : String :=
  if f.exhaustive then "exhaustive"
  else String.intercalate "+" ((if f.narrowingCut then ["narrowingCut"] else []) ++
    (if f.budgetCut then ["budgetCut"] else []) ++ (if f.undecided then ["undecided"] else []))

/-- One row per fuel level `k`: per-round search nodes and tree size, and `search k`
against a single `searchAt k`. -/
def m1Query (name : String) (P : Program N.L) (ks : List Nat) : IO Unit := do
  IO.println s!"\n### {name}\n"
  IO.println "| k | tree nodes at fuel k | searchAt k: nodes | answers | flag | search k: nodes (all rounds) | answers | ratio search/searchAt | time searchAt (ms) | time search (ms) |"
  IO.println "|---|---|---|---|---|---|---|---|---|---|"
  for k in ks do
    let size := N.L.size (P k Supply.root)
    let (r, tr) ← timed fun _ => searchAt P k
    let (s, ts) ← timed fun _ => searchAllRounds P k
    let sNodes := s.perRound.foldl (fun acc x => acc + x.2.1) 0
    let ratio := sNodes.toFloat / (max r.nodes 1).toFloat
    IO.println s!"| {k} | {size} | {r.nodes} | {r.answers.length} | {flagStr r.flags} | {sNodes} | {s.answers.length} | {ratio} | {tr} | {ts} |"

/-- M1. -/
def m1 : IO Unit := do
  IO.println "## M1: round growth (Q2)"
  let ks := [1, 2, 4, 8, 16, 32, 64]
  m1Query "T3: add free coin" Tests.T3 ks
  m1Query "add x y =:= 10" addTo10 ks
  m1Query "add (add x y) z =:= 6 (extra: a call chain)" nestedTo6 ks
  m1Query "add (add x y) z, unconstrained (extra)" nestedFree [1, 2, 4, 8, 16, 32]
  IO.println "\n### Per-round detail of `search 64` (fuel, nodes, new answers)\n"
  IO.println s!"- T3: {(searchAllRounds Tests.T3 64).perRound}"
  IO.println s!"- add x y =:= 10: {(searchAllRounds addTo10 64).perRound}"
  IO.println s!"- add (add x y) z =:= 6: {(searchAllRounds nestedTo6 64).perRound}"

/-! ## M3: the early stop (C5) on M1's `add x y =:= 10` -/

/-- M3: `search k` (all rounds, as M1) against `Refining.search k` (stops after the first
exhaustive round), on `guardedAdd 10`, which is `addTo10` with its refinement proof. -/
def m3 : IO Unit := do
  IO.println "## M3: early stop on `add x y =:= 10` (C5)\n"
  IO.println "| k | search k: rounds | nodes (all rounds) | answers | flags | Refining.search k: rounds | nodes | answers | flags | ms search | ms Refining.search |"
  IO.println "|---|---|---|---|---|---|---|---|---|---|---|"
  let R := guardedAddR (N.L.ofNat 10)
  for k in [1, 2, 4, 8, 16, 32, 64] do
    let (s, ts) ← timed fun _ => searchAllRounds R.run k
    let (e, te) ← timed fun _ => R.search k
    let nodes (x : SearchResult N.L) := x.perRound.foldl (fun acc r => acc + r.2.1) 0
    IO.println s!"| {k} | {s.perRound.length} | {nodes s} | {s.answers.length} | {flagStr s.flags} | {e.perRound.length} | {nodes e} | {e.answers.length} | {flagStr e.flags} | {ts} | {te} |"
  IO.println s!"\nPer-round detail of `Refining.search 64`: {(R.search 64).perRound}"

/-! ## M2: suspension representation (Q6)

Two copies of the part of the core that the query needs, identical except for the
suspension: `NS` uses `Unit → NS` and `NT` uses `Thunk NT`. Recursion through
`Thunk.get` is not structural, so both copies carry a depth budget `d` as their
structural argument (`cut` when it runs out; the budget is set far above the depth
reached). Giving both the same budget keeps the comparison fair; the real core
(`core`, without a budget) is measured too. Holes and guards are not needed by the query
and are left out of the copies. -/

/-- Suspensions as functions. -/
inductive NS where
  | zero
  | succ (n : NS)
  | choice (i : ID) (l r : Unit → NS)
  | cut

/-- Suspensions as `Thunk`s. -/
inductive NT where
  | zero
  | succ (n : NT)
  | choice (i : ID) (l r : Thunk NT)
  | cut

/-- `add · y` on `NS` (no holes, so no fuel). -/
def NS.add (y : NS) : Nat → NS → NS
  | 0, _ => .cut
  | _ + 1, .zero => y
  | d + 1, .succ x => .succ (add y d x)
  | d + 1, .choice i l r => .choice i (fun _ => add y d (l ())) (fun _ => add y d (r ()))
  | _ + 1, .cut => .cut

/-- `add · y` on `NT`. -/
def NT.add (y : NT) : Nat → NT → NT
  | 0, _ => .cut
  | _ + 1, .zero => y
  | d + 1, .succ x => .succ (add y d x)
  | d + 1, .choice i l r =>
    .choice i (Thunk.mk fun _ => add y d l.get) (Thunk.mk fun _ => add y d r.get)
  | _ + 1, .cut => .cut

/-- Evaluation under a map, `NS` copy. -/
def NS.probe (D : DecisionMap) : Nat → NS → Probe NS
  | 0, _ => .cut
  | _ + 1, .zero => .value .zero
  | d + 1, .succ x => (probe D d x).map .succ
  | d + 1, .choice i l r =>
    match D.lookup i with
    | none => .need i [0, 0]
    | some (.ctor 0 _) => probe D d (l ())
    | some (.ctor 1 _) => probe D d (r ())
    | some _ => .fail
  | _ + 1, .cut => .cut

/-- Evaluation under a map, `NT` copy. -/
def NT.probe (D : DecisionMap) : Nat → NT → Probe NT
  | 0, _ => .cut
  | _ + 1, .zero => .value .zero
  | d + 1, .succ x => (probe D d x).map .succ
  | d + 1, .choice i l r =>
    match D.lookup i with
    | none => .need i [0, 0]
    | some (.ctor 0 _) => probe D d l.get
    | some (.ctor 1 _) => probe D d r.get
    | some _ => .fail
  | _ + 1, .cut => .cut

/-- Depth budget for the copies. -/
def depth : Nat := 100000

instance : Normalize NS := ⟨fun D t => NS.probe D depth t⟩
instance : Normalize NT := ⟨fun D t => NT.probe D depth t⟩

/-- A chain of `k` coins, `coin + (coin + … + coin)`, one ID per coin. -/
def NS.coins (s : Supply) : Nat → NS
  | 0 => .zero
  | k + 1 =>
    let (s₁, s₂) := Supply.split s
    NS.add (coins s₂ k) depth (.choice s₁.id (fun _ => .zero) (fun _ => .succ .zero))

def NT.coins (s : Supply) : Nat → NT
  | 0 => .zero
  | k + 1 =>
    let (s₁, s₂) := Supply.split s
    NT.add (coins s₂ k) depth
      (.choice s₁.id (Thunk.mk fun _ => .zero) (Thunk.mk fun _ => .succ .zero))

def coreCoins (n : Nat) (s : Supply) : Nat → N.L
  | 0 => .zero
  | k + 1 =>
    let (s₁, s₂) := Supply.split s
    add.L n (coin s₁) (coreCoins n s₂ k)

/-- `double (double (double c))`, with `c` a chain of `k` coins. -/
def qS (k : Nat) : Program NS := fun _ s =>
  let c := NS.coins s k
  let d₁ := NS.add c depth c
  let d₂ := NS.add d₁ depth d₁
  NS.add d₂ depth d₂

def qT (k : Nat) : Program NT := fun _ s =>
  let c := NT.coins s k
  let d₁ := NT.add c depth c
  let d₂ := NT.add d₁ depth d₁
  NT.add d₂ depth d₂

def qCore (k : Nat) : Program N.L := fun n s =>
  double.L n (double.L n (double.L n (coreCoins n s k)))

/-- One M2 run: representation, number of coins; prints a table row. -/
def m2Run (rep : String) (k : Nat) : IO Unit := do
  let (row, ms) ← match rep with
    | "susp" => timed fun _ => let r := searchAt (qS k) 0; (r.answers.length, r.nodes)
    | "thunk" => timed fun _ => let r := searchAt (qT k) 0; (r.answers.length, r.nodes)
    | _ => timed fun _ => let r := searchAt (qCore k) 0; (r.answers.length, r.nodes)
  let kb ← peakKB
  let kbs := match kb with | some v => toString v | none => "n/a"
  IO.println s!"| {rep} | {k} | {row.1} | {row.2} | {ms} | {kbs} |"

def m2Header : IO Unit := do
  IO.println "| representation | coins k | answers | search nodes | time (ms) | peak RSS (kB) |"
  IO.println "|---|---|---|---|---|---|"

end Bench

def main (args : List String) : IO Unit := do
  match args with
  | ["m1"] => Bench.m1
  | ["m3"] => Bench.m3
  | ["m2", rep, k] => Bench.m2Run rep k.toNat!
  | ["m2-header"] => Bench.m2Header
  | _ =>
    Bench.m1
    IO.println ""
    Bench.m3
    IO.println "\n## M2: suspension representation (Q6), one process (peak RSS is cumulative)\n"
    Bench.m2Header
    for k in [4, 6, 8] do
      for rep in ["core", "susp", "thunk"] do
        Bench.m2Run rep k
