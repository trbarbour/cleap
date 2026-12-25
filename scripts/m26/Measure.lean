import Cleap.Bridge.M21Client
import Cleap.Bridge.M26Answer

/-!
# The measurement of step M26 (doc/TASK-LEAN-AFTER-526.md, M26)

`m26 OUTCOMES WORK FROM STEP` reads `scripts/m17/outcomes.tsv`, takes the requests of set E there for any value, and asks the bounded search for
numbers that satisfy the guards alone. What it finds is checked on the term, and the value is what the term evaluates to. Of the requests, those at
the places FROM, FROM + STEP, … are taken. `run.sh` puts the parts together. The generator of the systems is a copy of that of `scripts/m17`;
`check.py` generates them again without Lean.

A line: the request, step M17's outcome, the reply, its side, the numbers (innermost binder first), the units of work, the recovered value or the
reason of a refusal, microseconds, how many unknowns, the guards.
-/

open Cleap.Source (Tm)
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M21Point (Swept sides)
open Cleap.Bridge.M26Answer

/-! ## The systems of E -/

def rnd (g : StdGen) (lo hi : Int) : Int × StdGen := let (a, g) := randNat g 0 (hi - lo).toNat; (lo + a, g)

/-- One system: each new coefficient, from -2 to 2, and each new guard, with a constant from -3 to 3, goes in front. -/
def draw (g : StdGen) (n m : Nat) : Guards × StdGen := Id.run do
  let mut g := g; let mut out := []
  for _ in List.range m do
    let mut cs := []
    for _ in List.range n do
      let (c, g') := rnd g (-2) 2; g := g'; cs := c :: cs
    let (k, g') := rnd g (-3) 3; g := g'
    out := (cs, k) :: out
  return (out, g)

/-- 10,000 systems from seed 17, with 3 to 5 unknowns and 4 to 7 guards. -/
def systems : Array (Nat × Guards) := Id.run do
  let mut g := mkStdGen 17; let mut out := #[]
  for _ in List.range 10000 do
    let (n, g1) := randNat g 3 5; let (m, g2) := randNat g1 4 7
    let (s, g3) := draw g2 n m; g := g3
    out := out.push (n, s)
  return out

/-! ## The run -/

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

/-- The reply, the side of the box (for a miss or a stop, the last one that was cleared), the numbers and the units of work. -/
def swept (work : Nat) : Option Swept → String
  | none => "outside\t-\t-\t0"
  | some (.found B y l) => s!"found\t{B}\t{y}\t{work - l}"
  | some (.missed c l) => s!"missed\t{side c}\t-\t{work - l}"
  | some (.spent c _) => s!"spent\t{side c}\t-\t{work}"

/-- The value that the term has at the numbers found. -/
def recovered (e : Tm [] .nat) : Option Swept → String
  | some (.found _ y _) => match answer? .nil e y with
    | .ok x => side x.value.num?
    | .error r => reprStr r
  | _ => "-"

def main (args : List String) : IO Unit := do
  let [file, work, first, step] := args | throw (.userError "m26 OUTCOMES WORK FROM STEP")
  let (some work, some first, some step) := (work.toNat?, first.toNat?, step.toNat?) | throw (.userError "three numbers")
  let systems := systems
  let mut k := 0
  for line in ← IO.FS.lines file do
    let [name, value, outcome, _] := line.splitOn "\t" | throw (.userError s!"not a line of the outcomes: {line}")
    let ["E", index] := name.splitOn ":" | continue
    unless value == "any" do throw (.userError s!"a request for a value in E: {line}")
    k := k + 1
    unless (k - 1) % step == first do continue
    let some (n, s) := index.toNat?.bind (systems[·]?) | throw (.userError name)
    let e := query n s
    -- the rows are those of the text
    unless system (Cleap.Bridge.SumFibre.numIx .nil) 0 e = (n, s.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩) do
      throw (.userError s!"other rows: {name}")
    let (r, t) ← timed fun _ => seekAny sides work .nil e
    IO.println ("\t".intercalate [name, outcome, swept work r, recovered e r, toString t, toString n, toString s])
