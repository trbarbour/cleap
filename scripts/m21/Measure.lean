import Cleap.Bridge.M21Client
import Cleap.Bridge.M21Point

/-!
# The measurement of step M21 (doc/TASK-LEAN-PARALLEL-478.md, M21.2)

`m21 seek RESIDUAL FROM STEP` reads `scripts/m15/residual.tsv` and, for each request there that step M15 left open or found a result of, asks the
library's finder and the bounded search. `m21 control RESIDUAL FROM STEP` asks the search about the requests that step M15 excludes. Of the
requests, those at the places FROM, FROM + STEP, … are taken. `scripts/m21/run.sh` puts the parts together. The generator of the systems is a copy
of that of `scripts/m15`; `check.py` compares its text of each system with this one.
-/

open Cleap.Source (Tm)
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M21Client (query textRows)
open Cleap.Bridge.M21Point

/-! ## The systems -/

/-- How a set is drawn: the seed, how many, the unknowns, the guards, the coefficients, and the largest constant. -/
structure Recipe where
  seed : Nat
  count : Nat
  unknowns : Nat × Nat := (2, 4)
  guards : Nat × Nat := (1, 5)
  lo : Int
  hi : Int
  k : Int

/-- The sets that are drawn at random. A, B and C are those of the steps M10 to M12. -/
def recipe? : String → Option Recipe
  | "A" => some { seed := 7, count := 20000, lo := -3, hi := 2, k := 9 }
  | "B" => some { seed := 11, count := 20000, lo := -1, hi := 1, k := 9 }
  | "C" => some { seed := 13, count := 10000, lo := -2, hi := 2, k := 120 }
  | _ => none

def rnd (g : StdGen) (lo hi : Int) : Int × StdGen := let (a, g) := randNat g 0 (hi - lo).toNat; (lo + a, g)

/-- One system: each new coefficient and each new guard goes in front. -/
def draw (g : StdGen) (n m : Nat) (r : Recipe) : List (List Int × Int) × StdGen := Id.run do
  let mut g := g; let mut out := []
  for _ in List.range m do
    let mut cs := []
    for _ in List.range n do
      let (c, g') := rnd g r.lo r.hi; g := g'; cs := c :: cs
    let (k, g') := rnd g (-r.k) r.k; g := g'
    out := (cs, k) :: out
  return (out, g)

def drawn (r : Recipe) : Array (Nat × List (List Int × Int)) := Id.run do
  let mut g := mkStdGen r.seed; let mut out := #[]
  for _ in List.range r.count do
    let (n, g1) := randNat g r.unknowns.1 r.unknowns.2; let (m, g2) := randNat g1 r.guards.1 r.guards.2
    let (s, g3) := draw g2 n m r; g := g3
    out := out.push (n, s)
  return out

def systems (set : String) : Array (Nat × List (List Int × Int)) := (recipe? set).elim #[] drawn

/-! ## The runs -/

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

def side : Option Nat → String
  | none => "-"
  | some B => toString B

/-- The outcome, the side of the box, the numbers and the units of work. -/
def swept : Option Swept → String
  | none => "unread\t-\t-\t0"
  | some (.found B y l) => s!"found\t{B}\t{y}\t{work - l}"
  | some (.missed c l) => s!"missed\t{side c}\t-\t{work - l}"
  | some (.spent c _) => s!"spent\t{side c}\t-\t{work}"

/-- Whether the numbers found are accepted at the request, by the check on the term. -/
def accepted (e : Tm [] .nat) (v : Nat) : Option Swept → String
  | some (.found _ y _) => match accept .nil e (.ofNat v) ⟨y, "the bounded search"⟩ with
    | .ok m => s!"member {m.unknowns}"
    | .error r => reprStr r
  | _ => "-"

def main (args : List String) : IO Unit := do
  let [mode, file, first, step] := args | throw (.userError "m21 (seek|control) RESIDUAL FROM STEP")
  let (some first, some step) := (first.toNat?, step.toNat?) | throw (.userError "two numbers")
  let sets := ["A", "B", "C"].map fun s => (s, systems s)
  let mut k := 0
  for line in ← IO.FS.lines file do
    let [name, value, outcome, _] := line.splitOn "\t" | throw (.userError s!"not a line of the residual: {line}")
    let left := ["open", "cycle", "result"].contains outcome
    unless left == (mode == "seek") do continue
    k := k + 1
    unless (k - 1) % step == first do continue
    let [set, index] := name.splitOn ":" | throw (.userError name)
    let some (n, s) := (sets.lookup set).bind fun a => index.toNat?.bind (a[·]?) | throw (.userError name)
    let some v := value.toNat? | throw (.userError value)
    let e := query n s
    let (r, t) ← timed fun _ => seek? sides work .nil e (.ofNat v)
    -- the rows are those of the text
    unless valueSystem .nil e (.ofNat v) = (n, textRows n s v) do throw (.userError s!"other rows: {line}")
    let old := (Cleap.Bridge.LineMember.source e .nil (.ofNat v)).map (·.unknowns)
    IO.println ("\t".intercalate [name, value, outcome, toString old, swept r, accepted e v r, toString t, toString n, toString s])
