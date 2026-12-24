import Cleap.Bridge.M15Sum
import Cleap.Bridge.M22Pivot
import Cleap.Bridge.M7Any

/-!
# The measurement of step M22 (doc/TASK-LEAN-PARALLEL-478.md, M22)

`m22 guards SET [FROM TO]` runs the elimination in the old order and with the fewest rows next, at 200 and at 500, on each system that the pairs
leave. `m22 values FILE` does the same for the requests of step M15 (`scripts/m15/residual.tsv`), whose rows have the equation of the value.
`m22 alone SET INDEX` runs both on one system whatever the pairs say. One line for each system, its fields separated by tabs. The sets are
those of step M14, and the generator is a copy of `scripts/m14`.
-/

open Cleap.Source (Ctx Ty Tm Var Val Env Rel)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases (natCtx lets pairProposer rowsOf refutesN firstOk peel)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M14Find
open Cleap.Bridge.M22Pivot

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

/-- The sets A, B, C and E of step M13, from the same seeds. -/
def recipe? : String → Option Recipe
  | "A" => some { seed := 7, count := 20000, lo := -3, hi := 2, k := 9 }
  | "B" => some { seed := 11, count := 20000, lo := -1, hi := 1, k := 9 }
  | "C" => some { seed := 13, count := 10000, lo := -2, hi := 2, k := 120 }
  | "E" => some { seed := 17, count := 10000, unknowns := (3, 5), guards := (4, 7), lo := -2, hi := 2, k := 3 }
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

/-! ## A system as a query -/

def unknown? : (n : Nat) → Nat → Option (Var (natCtx n []) .nat)
  | 0, _ => none
  | _ + 1, 0 => some .here
  | n + 1, j + 1 => (unknown? n j).map .there

def terms (n : Nat) (cs : List Int) : List (Int × Var (natCtx n []) .nat) :=
  (cs.zipIdx).filterMap fun (c, j) => if c == 0 then none else (unknown? n j).map (c, ·)

/-- `let …; atom &> … &> x`: the unknowns, the guards in their order, and the last unknown as the result. -/
def query (n : Nat) (s : List (List Int × Int)) : Tm [] .nat :=
  lets n (s.foldr (fun (cs, k) e => .guard (.atom .le (terms n cs) k) e) (match unknown? n 0 with | some x => .var x | none => .failed))

/-- The time of a computation in microseconds, beside its value. -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-! ## The runs -/

def at200 : Budget := ⟨200, 200, 10 ^ 9⟩
/-- The limits that step M14 advises. -/
def at500 : Budget := ⟨500, 500, 10 ^ 9⟩
/-- Ten times as much, for what no order closes at 500. It still has a limit. -/
def at5000 : Budget := ⟨5000, 5000, 10 ^ 9⟩

def Limit.name : Limit → String | .rows => "rows" | .combos => "combos" | .size => "size"

def Mark.show (m : Mark) : String := s!"{m.pivot}:{m.left}:{m.rows}:{m.combos}:{m.next}:{m.looks}"

/-- A fixed order. With the order that a choice made it does the same steps without choosing, so the difference in time is that of the choice. -/
def along (order : List Nat) : Pivot := fun _ j left => order.getD (order.length - (left.length + 1)) j

/-- One elimination: `sum`, `miss` or `stop:LIMIT:UNKNOWN:NEED`, the first vector that the check accepts, combinations/rows/size, the decisions,
the microseconds, and the microseconds of the same steps in a fixed order. -/
def oneRun (p : Pivot) (b : Budget) (n : Nat) (rows : List Cleap.Bridge.AbsCases.Row) (ok : List Int → Bool) : IO (List String) := do
  let _ ← timed fun _ => elimBy p b n rows
  let (el, t) ← timed fun _ => elimBy p b n rows
  let ms := marks p b n rows
  let order := ms.map (·.pivot)
  let order := order ++ (List.range n).filter fun j => !order.contains j
  let (el', t') ← timed fun _ => elimBy (along order) b n rows
  if el' != el then throw (.userError "a fixed order gives another reply")
  let f := firstOk ok el.vectors
  let ending := match el with
    | .done .. => if f.isSome then "sum" else if el.vectors.isEmpty then "miss" else "REFUSED"
    | .stopped l a k _ => s!"stop:{Limit.name l}:{a.elim "-" toString}:{k}"
  let w := el.used
  return [ending, f.elim "-" toString, s!"{w.combos}/{w.rows}/{w.size}", " ".intercalate (ms.map Mark.show), toString t, toString t']

/-- Both orders at 200 and at 500, and at 5000 where neither ends at 500. -/
def runs (n : Nat) (rows : List Cleap.Bridge.AbsCases.Row) (ok : List Int → Bool) : IO (List String) := do
  let a ← oneRun given at200 n rows ok
  let b ← oneRun fewest at200 n rows ok
  let c ← oneRun given at500 n rows ok
  let d ← oneRun fewest at500 n rows ok
  let stops (r : List String) := (r.headD "").startsWith "stop"
  if stops c && stops d then
    return a ++ b ++ c ++ d ++ (← oneRun given at5000 n rows ok) ++ (← oneRun fewest at5000 n rows ok)
  else return a ++ b ++ c ++ d ++ List.replicate 12 "-"

/-- The table of step M14 with `freeN` last. -/
def last : Table libXV.Root := ⟨[.inl .guardAtom, .inl .letFree, .inr .guardsClash, .inl .freeN], by decide⟩

/-- Whether the command leaves the request for any result open. -/
def isOpen (e : Tm [] .nat) : Bool :=
  match anyStatusAt Cleap.Bridge.ValRule.libXVChecker last .nil e none ((Cleap.Bridge.AnyWitness.source e .nil).map fun w => (w.law, w.v)) with
  | .absent _ | .hasResult .. => false
  | _ => true

/-- `pair`, `two` and `entered` say what the finder does before an elimination. -/
def guardsLine (always : Bool) (name : String) (n : Nat) (s : List (List Int × Int)) : IO String := do
  let e := query n s
  let some body := peel n e | return s!"{name}\tunpeeled"
  let as := Cleap.Bridge.AbsRules.leadAtoms body
  let rows := rowsOf n .nil as
  let ok := refutesN n .nil as
  let kind := match answer noFallback n rows with | .pair _ => "pair" | .twoRows => "two" | _ => "entered"
  if kind == "entered" || always then
    return "\t".intercalate ([name, "any", kind, if isOpen e then "open" else "closed"] ++ (← runs n rows ok) ++ [toString s])
  else return s!"{name}\tany\t{kind}"

/-- The rows of a request for a value: the guards and the two of the equation. -/
def valueLine (name : String) (v n : Nat) (s : List (List Int × Int)) : IO String := do
  let e := query n s
  let sys := Cleap.Bridge.LeastPoint.valueSystem .nil e (.ofNat v)
  let rows := Cleap.Bridge.M13Sum.rowsAt sys.2 (List.replicate sys.1 0)
  let ok := Cleap.Bridge.M15Sum.valueSumOk .nil e (.ofNat v)
  return "\t".intercalate ([name, toString v, "entered", "open"] ++ (← runs sys.1 rows ok) ++ [toString (sys.2.map fun c => (c.cs, c.k))])

def main (args : List String) : IO Unit := do
  match args with
  | ["values", file] =>
    let sets := ["A", "B", "C"].map fun s => (s, systems s)
    for l in ← IO.FS.lines file do
      let f := (l.splitOn "\t").toArray
      let [set, i] := (f.getD 0 "").splitOn ":" | throw (.userError s!"not a request: {l}")
      let some all := sets.lookup set | throw (.userError s!"no set: {l}")
      let (n, s) := all.getD i.toNat! (0, [])
      IO.println (← valueLine (f.getD 0 "") (f.getD 1 "").toNat! n s)
  | "alone" :: set :: i :: [] =>
    let (n, s) := (systems set).getD i.toNat! (0, [])
    IO.println (← guardsLine true s!"{set}:{i}" n s)
  | "guards" :: set :: more =>
    let all := systems set
    let bound (i default : Nat) : Nat := ((more[i]?).bind String.toNat?).getD default
    for i in [bound 0 0 : min (bound 1 all.size) all.size] do
      let (n, s) := all.getD i (0, [])
      IO.println (← guardsLine false s!"{set}:{i}" n s)
  | _ => throw (.userError "m22 (guards SET [FROM TO] | values FILE | alone SET INDEX)")
