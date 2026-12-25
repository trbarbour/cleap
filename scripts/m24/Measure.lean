import Cleap.Bridge.M24Early
import Cleap.Bridge.M7Any

/-!
# The measurement of step M24 (doc/TASK-LEAN-PARALLEL-501.md, M24)

`m24 guards SET [FROM TO]` runs M14's elimination on each system that the pairs leave, at 200 and at 500: without scans, returning a candidate at
once, and remembering it. `m24 orders SET INDEX` runs one system in every order of its unknowns. One line for each system or order, its
fields separated by tabs. The sets are those of step M14, and the generator is a copy of `scripts/m14`.
-/

open Cleap.Source (Ctx Ty Tm Var Val Env Rel)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases (natCtx lets rowsOf refutesN firstOk peel)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M14Find
open Cleap.Bridge.M24Early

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

/-- The limits, with M14's on the size of a number. -/
def upTo (k : Nat) : Budget := ⟨k, k, 10 ^ 9⟩

def Limit.name : Limit → String | .rows => "rows" | .combos => "combos" | .size => "size"

/-- `sum`, `miss` or `stop:LIMIT:UNKNOWN:NEED`; the first vector that the check accepts; combinations/rows/size. -/
def said (ok : List Int → Bool) (el : Elim) : List String :=
  let f := firstOk ok el.vectors
  let ending := match el with
    | .done .. => if f.isSome then "sum" else if el.vectors.isEmpty then "miss" else "REFUSED"
    | .stopped l a k _ => s!"stop:{Limit.name l}:{a.elim "-" toString}:{k}"
  [ending, f.elim "-" toString, s!"{el.used.combos}/{el.used.rows}/{el.used.size}"]

/-- The ways, in this order: the old one, then each test at once, the finder of the step, and each test remembered. -/
def ways (js : List Nat) (b : Budget) (n : Nat) (rows : List Cleap.Bridge.AbsCases.Row) : List (Unit → Elim) :=
  [fun _ => elimIn js b n rows, fun _ => elimEarly zeros 0 js b n rows, fun _ => elimEarly nonneg 0 js b n rows,
    fun _ => elimEarly nonneg 2 js b n rows, fun _ => elimHeld zeros 0 js b n rows, fun _ => elimHeld nonneg 2 js b n rows]

/-- The least time of five, after one that isn't counted. -/
def oneRun (ok : List Int → Bool) (f : Unit → Elim) : IO (List String) := do
  let (el, _) ← timed f
  let mut best := (← timed f).2
  for _ in List.range 4 do best := min best (← timed f).2
  return said ok el ++ [toString best]

/-- The table of step M14 with `freeN` last. -/
def last : Table libXV.Root := ⟨[.inl .guardAtom, .inl .letFree, .inr .guardsClash, .inl .freeN], by decide⟩

/-- Whether the command leaves the request for any result open. -/
def isOpen (e : Tm [] .nat) : Bool :=
  match anyStatusAt Cleap.Bridge.ValRule.libXVChecker last .nil e none ((Cleap.Bridge.AnyWitness.source e .nil).map fun w => (w.law, w.v)) with
  | .absent _ | .hasResult .. => false
  | _ => true

/-- What the finder does before an elimination is the second field: `pair`, `two`, or else `open` or `closed`, for the command's reply. -/
def guardsLine (name : String) (n : Nat) (s : List (List Int × Int)) : IO String := do
  let e := query n s
  let some body := peel n e | return s!"{name}\tunpeeled"
  let as := Cleap.Bridge.AbsRules.leadAtoms body
  let rows := rowsOf n .nil as
  match answer noFallback n rows with
  | .pair _ => return s!"{name}\tpair"
  | .twoRows => return s!"{name}\ttwo"
  | _ =>
    let mut out := [name, if isOpen e then "open" else "closed"]
    for k in [200, 500] do
      let b := upTo k
      unless answer (elimEarly nonneg 0 (List.range n) b) n rows = answer (finder b) n rows do throw (.userError s!"{name}: a scan left out was needed")
      for f in ways (List.range n) b n rows do out := out ++ (← oneRun (refutesN n .nil as) f)
    return "\t".intercalate (out ++ [toString s])

/-- All orders of a list. -/
def orders : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (orders xs).flatMap fun ys => (List.range (ys.length + 1)).map fun i => ys.take i ++ x :: ys.drop i

def main (args : List String) : IO Unit := do
  match args with
  | "orders" :: set :: i :: [] =>
    let (n, s) := (systems set).getD i.toNat! (0, [])
    let rows : List Cleap.Bridge.AbsCases.Row := s.map fun (cs, k) => ⟨cs, some k, .le⟩
    for js in orders (List.range n) do
      let mut out := [s!"{set}:{i}", toString js]
      for k in [200, 500] do
        for f in (ways js (upTo k) n rows) do out := out ++ said (rowsOk n rows) (f ())
      IO.println ("\t".intercalate (out ++ [toString s]))
  | "guards" :: set :: more =>
    let all := systems set
    let bound (i default : Nat) : Nat := ((more[i]?).bind String.toNat?).getD default
    for i in [bound 0 0 : min (bound 1 all.size) all.size] do
      let (n, s) := all.getD i (0, [])
      IO.println (← guardsLine s!"{set}:{i}" n s)
  | _ => throw (.userError "m24 (guards SET [FROM TO] | orders SET INDEX)")
