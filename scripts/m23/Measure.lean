import Cleap.Bridge.M23Round

/-!
# The search of step M23 (doc/TASK-LEAN-PARALLEL-501.md, M23)

* `m23 value FILE`: each request that `scripts/m15/residual.tsv` names, built again from its seed. The requested number is put in for its unknown,
  and the other unknowns are eliminated in their order.
* `m23 any FILE`: each request of `scripts/m17/outcomes.tsv` for any result, from its guards alone, in two orders.

Each search runs three times: with no rounding, with the given rows rounded, and with every row that is made rounded too. What it finds is
written as a derivation of `M23Round` with only the lines that are used, and `check` says whether it is accepted. The generator is a copy of
`scripts/m17`, with its sets and seeds.
-/

open Cleap.Source (Ctx Ty Tm Var Val Env)
open Cleap.Bridge.LeastPoint (Con valueSystem system)
open Cleap.Bridge.AbsCases (natCtx lets unit)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round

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

def cons (s : List (List Int × Int)) : List Con := s.zipIdx.map fun ((cs, k), i) => ⟨i + 1, cs, k⟩

/-- The rows of a request as its text gives them, with no use of the term: the guards, then the result at most and at least the value. -/
def textRows (n : Nat) (s : List (List Int × Int)) (v : Nat) : Nat × List Con :=
  let one := (List.range n).map fun j => if j == 0 then (1 : Int) else 0
  (n, cons s ++ [⟨0, one, -v⟩, ⟨0, one.map (-·), v⟩])

/-! ## Derivations as text

A line is `parts=coefficients:constant`, such as `1r0+2r3=0,2,1:-7`, or `/2l0=0,1,1:-3` for a division. `r` is a row, `l` a line and `u` an unknown.
Lines are separated by `;`, and the last part is `!` with the row that can't hold. -/

def showSrc : Src → String
  | .row i => s!"r{i}"
  | .line i => s!"l{i}"
  | .unknown j => s!"u{j}"

def showRow (r : Row) : String := s!"{",".intercalate (r.1.map toString)}:{r.2}"

def showRule : Rule → String
  | .sum ps => "+".intercalate (ps.map fun p => s!"{p.1}{showSrc p.2}")
  | .div d s => s!"/{d}{showSrc s}"

def showLine (l : Line) : String := s!"{showRule l.how}={showRow l.says}"

def showDerivation (D : Derivation) : String := ";".intercalate (D.lines.map showLine ++ [s!"!{showSrc D.last}"])

/-! ## The search -/

/-- Which rows are rounded. -/
inductive Mode where
  | never | input | every
  deriving DecidableEq

def Mode.name : Mode → String | .never => "never" | .input => "input" | .every => "every"

/-- In their order, or the unknown that leaves the fewest rows. -/
inductive Order where
  | given | fewest
  deriving DecidableEq

def Order.name : Order → String | .given => "given" | .fewest => "fewest"

/-- A row, and where it comes from. -/
structure Item where
  row : Row
  src : Src

/-- The lines that were made so far. -/
abbrev Log := StateM (Array Line)

def record (how : Rule) (row : Row) : Log Item := do
  let i := (← get).size
  modify (·.push ⟨how, row⟩)
  return ⟨row, .line i⟩

def addUp (n : Nat) (parts : List (Int × Item)) : Log Item :=
  record (.sum (parts.map fun (m, x) => (m, x.src))) (parts.foldr (fun (m, x) t => plus m x.row t) (List.replicate n 0, 0))

/-- Divided by the greatest common divisor of its coefficients. A row with none is left alone. -/
def tighten (x : Item) : Log Item :=
  let g := x.row.1.foldl (fun g c => Nat.gcd g c.natAbs) 0
  if g ≤ 1 then pure x else record (.div g x.src) (divide g x.row)

inductive Outcome where
  | found (last : Src)
  | miss
  | stopped

structure Used where
  combos : Nat
  rows : Nat

def limit : Nat := 500

def at_ (j : Nat) (x : Item) : Int := x.row.1.getD j 0

/-- The row that bounds the unknown most, as in `M14Find.sharpest`. -/
def sharpest (j : Nat) : List Item → Option Item
  | [] => none
  | r :: rs => match sharpest j rs with
    | none => some r
    | some t => if t.row.2 * (at_ j r).natAbs ≤ r.row.2 * (at_ j t).natAbs then some r else some t

def split (last : Bool) (j : Nat) (xs : List Item) : List Item × List Item × List Item :=
  let ups := xs.filter (0 < at_ j ·); let downs := xs.filter (at_ j · < 0)
  let cut (ys : List Item) := if last then (sharpest j ys).toList else ys
  (xs.filter (at_ j · == 0), cut ups, cut downs)

def rowsAfter (last : Bool) (xs : List Item) (j : Nat) : Nat :=
  let (zero, ups, downs) := split last j xs
  zero.length + ups.length * downs.length

def next (o : Order) (xs : List Item) : List Nat → Option Nat
  | [] => none
  | j :: js => match o with
    | .given => some j
    | .fewest => some (js.foldl (fun b i => if rowsAfter js.isEmpty xs i < rowsAfter js.isEmpty xs b then i else b) j)

/-- Fourier-Motzkin elimination of the unknowns `js`, with a cumulative limit on combinations and one on rows. A contradiction is looked for at the end. -/
def eliminate (n : Nat) (mode : Mode) (o : Order) : Nat → List Nat → List Item → Used → Log (Outcome × Used)
  | 0, _, _, u => return (.stopped, u)
  | fuel + 1, js, xs, u => do
    match next o xs js with
    | none => return ((xs.find? fun x => 0 < x.row.2).elim .miss fun x => .found x.src, u)
    | some j =>
      let (zero, ups, downs) := split (js.length == 1) j xs
      let combos := u.combos + ups.length * downs.length
      let rows := zero.length + ups.length * downs.length
      if limit < combos || limit < rows then return (.stopped, u) else
      let mut new := []
      for p in ups do
        for q in downs do
          let x ← addUp n [(-at_ j q, p), (at_ j p, q)]
          new := (← if mode == .every then tighten x else pure x) :: new
      eliminate n mode o fuel (js.erase j) (zero ++ new.reverse) ⟨combos, max u.rows rows⟩

/-- The search for one request: the guards, and for a value the two rows of its equation, `up` and then `down`. -/
def search (n : Nat) (gs : List Con) (value : Bool) (mode : Mode) (o : Order) : Log (Outcome × Used) := do
  let given : List Item := gs.zipIdx.map fun (c, i) => ⟨(c.cs, c.k), .row i⟩
  let m := given.length - 2
  let guards := if value then given.take m else given
  let mut xs := []
  for x in guards do
    let y ← match value, given[m]?, given[m + 1]? with
      | true, some up, some down =>
        let c := at_ 0 x
        if c == 0 then pure x else addUp n [if c < 0 then (-c, up) else (c, down), (1, x)]
      | _, _, _ => pure x
    xs := (← if mode == .never then pure y else tighten y) :: xs
  let js := (List.range n).filter fun j => !(value && j == 0)
  eliminate n mode o (n + 1) js (xs.reverse ++ js.map fun j => ⟨(unit n j (-1), 0), .unknown j⟩) ⟨0, 0⟩

def Rule.sources : Rule → List Src
  | .sum ps => ps.map (·.2)
  | .div _ s => [s]

/-- Only the lines that the end uses, numbered again. -/
def prune (lines : Array Line) (last : Src) : Derivation := Id.run do
  let mut used := Array.replicate lines.size false
  if let .line i := last then used := used.set! i true
  for i in (List.range lines.size).reverse do
    if used[i]! then
      if let some l := lines[i]? then
        for s in Rule.sources l.how do
          if let .line k := s then used := used.set! k true
  let place (i : Nat) : Nat := (used.toList.take i).countP id
  let move : Src → Src | .line i => .line (place i) | s => s
  let how : Rule → Rule | .sum ps => .sum (ps.map fun (m, s) => (m, move s)) | .div d s => .div d (move s)
  return ⟨(lines.toList.zip used.toList).filterMap fun (l, u) => if u then some ⟨how l.how, l.says⟩ else none, move last⟩

/-! ## What is recorded -/

/-- Lines, divisions, the longest chain, the lines used more than once, and the largest number. -/
def sizes (D : Derivation) : String := Id.run do
  let mut depth : Array Nat := #[]
  for l in D.lines do
    depth := depth.push (1 + ((Rule.sources l.how).map fun | .line i => depth[i]! | _ => 0).foldl max 0)
  let uses := D.lines.flatMap (Rule.sources ·.how)
  let shared := (List.range D.lines.length).countP fun i => 1 < uses.count (.line i)
  let divisions := D.lines.countP fun l => match l.how with | .div .. => true | _ => false
  let multipliers := D.lines.flatMap fun l => match l.how with | .sum ps => ps.map (·.1) | .div d _ => [(d : Int)]
  let top := (D.lines.flatMap (fun l => l.says.2 :: l.says.1) ++ multipliers).foldl (fun m c => max m c.natAbs) 0
  return s!"{D.lines.length}/{divisions}/{depth.foldl max 0}/{shared}/{top}"

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- Request, value, mode, order, how it ended, combinations and rows, sizes, whether the check accepts, whether only guards are named, microseconds, derivation,
unknowns, system. -/
def report (name value : String) (n guards : Nat) (gs : List Con) (system : String) (mode : Mode) (o : Order) : IO Unit := do
  let (((r, u), log), t) ← timed fun _ => (search n gs (value != "any") mode o).run #[]
  let front := [name, value, mode.name, o.name]
  let used := s!"{u.combos}/{u.rows}"
  let back := match r with
    | .miss => ["miss", used, "-", "-", "-", toString t, "-"]
    | .stopped => ["stop", used, "-", "-", "-", toString t, "-"]
    | .found last =>
      let D := prune log last
      let ok := match check n gs D with | none => "accepted" | some w => s!"refused {repr w}"
      ["found", used, sizes D, ok, toString (D.below guards), toString t, showDerivation D]
  IO.println ("\t".intercalate (front ++ back ++ [toString n, system]))

def requests (file : String) : IO (List (String × String × Nat × List (List Int × Int))) := do
  let sets := [("A", systems "A"), ("B", systems "B"), ("C", systems "C"), ("E", systems "E")]
  (← IO.FS.lines file).toList.mapM fun line => do
    let name :: v :: _ := line.splitOn "\t" | throw (.userError line)
    let [set, i] := name.splitOn ":" | throw (.userError line)
    let some (n, s) := (((sets.lookup set).getD #[])[i.toNat?.getD 0]?) | throw (.userError line)
    return (name, v, n, s)

def main : List String → IO Unit
  | ["value", file] => do
    for (name, v, n, s) in ← requests file do
      let some k := v.toNat? | throw (.userError name)
      let sys := valueSystem .nil (query n s) (.ofNat k)
      unless sys = textRows n s k do throw (.userError s!"{name}: other rows")
      for mode in [Mode.never, .input, .every] do report name v n s.length sys.2 (toString s) mode .given
  | ["any", file] => do
    for (name, v, n, s) in ← requests file do
      if v != "any" then continue
      let sys := system (numIx (.nil : Env [])) 0 (query n s)
      unless sys = (n, cons s) do throw (.userError s!"{name}: other rows")
      for o in [Order.given, .fewest] do
        for mode in [Mode.never, .input, .every] do report name v n s.length sys.2 (toString s) mode o
  | _ => throw (.userError "m23 (value|any) FILE")
