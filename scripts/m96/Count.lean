import Cleap.Bridge.M76Loop
import Cleap.Bridge.M96Gate

/-!
Step M96: how many requests each kind of check would refuse. `lake env lean --run scripts/m96/Count.lean`. Fixed seed, nothing is timed.

Each request runs once through step M76's finder with a limit that is never reached, and all operations are noted. A check only ever stops a run. So the smallest
limit with which a check lets the whole run pass is the largest of what it asks for at the operations, and one run gives the answer for every limit:

* `bound`: step M57's bound before each operation, and the size of each round's first table. This is step M76's finder.
* `precise`: this step's gate in its place.
* `before`: the bound `after` for the new table before each pivot, and nothing for products.
* `tables`: the size of each table once it is there, and nothing for products.

Two kinds of requests, 500 systems for each line, with 2 to 4 unknowns and 3 to 6 guards:

* `finder`: coefficients up to 9 and constants of 16, 32, 64 or 128 digits, for the whole finder with step M30's limits. Counted are requests with an answer.
* `method`: coefficients and constants of 3, 16, 32 or 64 digits, for the simplex method alone: to a corner, and then to the largest value of each unknown.
  Step M30's finder can't take these, because it tries each divisor up to the largest coefficient.

Limits of 32, 64, 128 and 256 digits.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M30Bound (Reply Limits Tab)
open Cleap.Bridge.M57Bits (Op)
open Cleap.Bridge.M76Loop
open Cleap.Bridge

def step (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); s ^^^ (s <<< 17)

/-- A number from `-b` to `b`, from 192 random digits. -/
def draw (s : UInt64) (b : Nat) : Int :=
  let u := step (s ^^^ 0x9E3779B97F4A7C15)
  let v := step (u ^^^ 0xC2B2AE3D27D4EB4F)
  (((s.toNat * 2 ^ 64 + u.toNat) * 2 ^ 64 + v.toNat) % (2 * b + 1) : Nat) - (b : Int)

/-- What the four checks ask for at one event. -/
def asks : Event → Nat × Nat × Nat × Nat
  | .start t => let s := M57Bits.Tab.size t; (s, s, s, s)
  | .op o =>
    let exact := M57Bits.longest o.touched
    match o with
    | .pivot t p q => (o.need, exact, M96Gate.after t p q, M57Bits.Tab.size (t.pivot p q))
    | .ratio .. => (o.need, exact, 0, 0)

structure Asked where
  bound : Nat := 0
  precise : Nat := 0
  before : Nat := 0
  tables : Nat := 0

def Asked.of (es : List Event) : Asked :=
  es.foldl (init := {}) fun m e => let (a, b, c, d) := asks e; ⟨max m.bound a, max m.precise b, max m.before c, max m.tables d⟩

def meter : Meter (List Event) := .all 1000000

/-- The events of a request that has an answer. -/
def finder (n : Nat) (gs : List Con) : IO (Option (List Event)) := do
  match find meter [] {} n gs with
  | .error _ => throw <| IO.userError "the limit was reached"
  | .ok ((r, _), es) => return if r.excludes || r.solves then some es else none

/-- The events of the simplex method, if it ends. -/
def method (n : Nat) (gs : List Con) : IO (Option (List Event)) := do
  match meter.solve 200 (M30Bound.start n (initial gs).facts) [] with
  | .error _ => throw <| IO.userError "the limit was reached"
  | .ok ((.spent, _), _) => return none
  | .ok ((.clash .., _), es) => return some es
  | .ok ((.reached t, _), es) =>
    let mut t := t
    let mut es := es
    for j in [0:n] do
      match meter.bound j 200 t es with
      | .error _ => throw <| IO.userError "the limit was reached"
      | .ok ((.spent, _), _) => return none
      | .ok ((.bounded u _, _), es') | .ok ((.unbounded u, _), es') => t := u; es := es'
    return some es

def main : IO Unit := do
  let mut s : UInt64 := 96028347561928374
  let sets : List (String × Nat × Nat × (Nat → List Con → IO (Option (List Event)))) :=
    [16, 32, 64, 128].map (fun d => ("finder", 9, 2 ^ d - 1, finder)) ++ [3, 16, 32, 64].map fun d => ("method", 2 ^ d - 1, 2 ^ d - 1, method)
  IO.println "requests, digits, answers | limit: answers kept by bound, precise, before, tables"
  for (name, a, k, run) in sets do
    let mut kept : List Asked := []
    let mut twice := 0
    let mut above := (0, 0, 0)
    for _ in [0:500] do
      s := step s
      let n := 2 + (s >>> 7).toNat % 3
      s := step s
      let rows := 3 + (s >>> 7).toNat % 4
      let mut gs : List Con := []
      for _ in [0:rows] do
        let mut cs : List Int := []
        for _ in [0:n] do s := step s; cs := draw s a :: cs
        s := step s
        gs := ⟨0, cs, draw s k⟩ :: gs
      if let some es ← run n gs then
        let m := Asked.of es
        kept := m :: kept
        -- Is it as the theorems say?
        if m.bound < m.precise || m.precise + 2 < m.bound || m.before < m.tables || 2 * m.tables < m.precise then
          throw <| IO.userError s!"not as proved: {m.bound} {m.precise} {m.before} {m.tables}"
        if m.precise ≥ 2 * m.tables - 1 then twice := twice + 1
        above := match m.bound - m.precise with
          | 0 => (above.1 + 1, above.2)
          | 1 => (above.1, above.2.1 + 1, above.2.2)
          | _ => (above.1, above.2.1, above.2.2 + 1)
    let line := [32, 64, 128, 256].map fun l =>
      let c := fun (f : Asked → Nat) => (kept.filter fun k => f k ≤ l).length
      s!"{l}: {c (·.bound)} {c (·.precise)} {c (·.before)} {c (·.tables)}"
    IO.println s!"{name}, {k.log2 + 1}, {kept.length} | {", ".intercalate line} | bound too long by 0, 1, 2 digits: {above.1} {above.2.1} {above.2.2}; products at twice the tables, or one digit less: {twice}"
    (← IO.getStdout).flush
