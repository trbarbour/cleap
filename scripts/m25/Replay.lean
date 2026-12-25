import Cleap.Bridge.M25Box
import Cleap.Bridge.M25Client

/-!
# The measurement of step M25 (doc/TASK-LEAN-PARALLEL-501.md, M25.3 and M25.4)

`lake env lean -j1 scripts/m25/Replay.lean` in the root of the repository, after `lake build Cleap.Bridge.M25Client`; `run.sh` does it. For each
line of `certificates.tsv` it draws the system again from its seed, builds the request as a term, and

* for a box, runs the check with and without cuts; where the box is cleared, it adds the theorem `¬ Derives …` to the kernel and
  times its parts there: the sides alone, the search alone with and without cuts, and the whole;
* for an unbounded unknown, checks the premises of `unbounded_blocks`.

Then it does the same for a family of growing boxes. Anything unexpected is an error, and so is an axiom other than `propext` and `Quot.sound`. A
certificate with one multiplier changed is the control: the kernel must refuse it.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint Cleap.Bridge.M25Box Cleap.Bridge.M25Client

namespace M25Replay

/-! ## The systems, as `scripts/m15/Measure.lean` draws them -/

structure Recipe where
  seed : Nat
  count : Nat
  lo : Int
  hi : Int
  k : Int

def recipes : List (String × Recipe) :=
  [("A", ⟨7, 20000, -3, 2, 9⟩), ("B", ⟨11, 20000, -1, 1, 9⟩), ("C", ⟨13, 10000, -2, 2, 120⟩)]

def rnd (g : StdGen) (lo hi : Int) : Int × StdGen := let (a, g) := randNat g 0 (hi - lo).toNat; (lo + a, g)

abbrev Guards : Type := List (List Int × Int)

def draw (g : StdGen) (n m : Nat) (r : Recipe) : Guards × StdGen := Id.run do
  let mut g := g; let mut out := []
  for _ in List.range m do
    let mut cs := []
    for _ in List.range n do
      let (c, g') := rnd g r.lo r.hi; g := g'; cs := c :: cs
    let (k, g') := rnd g (-r.k) r.k; g := g'
    out := (cs, k) :: out
  return (out, g)

def drawn (r : Recipe) : Array (Nat × Guards) := Id.run do
  let mut g := mkStdGen r.seed; let mut out := #[]
  for _ in List.range r.count do
    let (n, g1) := randNat g 2 4; let (m, g2) := randNat g1 1 5
    let (s, g3) := draw g2 n m r; g := g3
    out := out.push (n, s)
  return out

/-! ## The certificates -/

def ofJson (text : String) : Except String (List (List Int)) := do
  let some j := (Json.parse text).toOption | throw text
  fromJson? j

/-! ## The kernel -/

theorem excluded (n : Nat) (s : Guards) (v : Nat) (lss : List (List Int)) (work : Nat)
    (h : valueBoxOk true .nil (query n s) (.ofNat v) lss work = true) : ¬ Cleap.Source.Derives .nil (query n s) (.ofNat v) :=
  valueBoxOk_excl h (Cleap.Source.Total.ofNat v)

def sidesAre (n : Nat) (rows : List M25Box.Row) (lss : List (List Int)) (us : List Nat) : Bool :=
  match sides n (rows.map fun r => ⟨0, r.1, r.2⟩) lss with
  | .ok (.sides vs) => vs == us
  | _ => false

def clears (cut : Bool) (us : List Nat) (rows : List M25Box.Row) (work : Nat) : Bool :=
  match (scan cut us rows work).1 with
  | .cleared => true
  | _ => false

def add (name : Name) (type value : Expr) : MetaM Nat := do
  let t0 ← IO.monoNanosNow
  let env ← ofExceptKernelException <| (← getEnv).addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value }) none
  let t1 ← IO.monoNanosNow
  setEnv env
  return (t1 - t0) / 1000

/-- The median of five, in microseconds, of the kernel's check that a Boolean is `true`. -/
def ofTrue (e : Expr) : MetaM Nat := do
  let mut ts := #[]
  for _ in List.range 5 do
    ts := ts.push (← add (← mkFreshId) (← mkEq e (mkConst ``true)) (← mkEqRefl (mkConst ``true)))
  return (ts.qsort (· < ·))[2]!

def proof (n : Nat) (s : Guards) (v : Nat) (lss : List (List Int)) (work : Nat) : MetaM (Expr × Expr) := do
  let part := mkAppN (mkConst ``excluded) #[toExpr n, toExpr s, toExpr v, toExpr lss, toExpr work]
  let .forallE _ ok type _ ← whnfCore (← inferType part) | throwError "no premise"
  return (mkApp part (mkExpectedPropHint (← mkEqRefl (mkConst ``true)) ok), type)

/-- The work that the search needs: what is used of plenty. -/
def used (cut : Bool) (us : List Nat) (rows : List M25Box.Row) : Nat := full us - (scan cut us rows (full us)).2

/-- The times of the parts: the sides, the search with cuts, and without, where that is at most 5000 units. -/
def parts (n : Nat) (rows : List M25Box.Row) (lss : List (List Int)) (us : List Nat) : MetaM (Nat × Nat × Option Nat) := do
  let w := used true us rows
  let a ← ofTrue (mkAppN (mkConst ``sidesAre) #[toExpr n, toExpr rows, toExpr lss, toExpr us])
  let b ← ofTrue (mkAppN (mkConst ``clears) #[toExpr true, toExpr us, toExpr rows, toExpr w])
  let c ← if full us ≤ 5000 then
      some <$> ofTrue (mkAppN (mkConst ``clears) #[toExpr false, toExpr us, toExpr rows, toExpr (full us)])
    else pure none
  return (a, b, c)

def replay : MetaM Unit := do
  let sets := recipes.map fun (s, r) => (s, drawn r)
  let mut k := 0
  let mut counts : Nat × Nat × Nat := (0, 0, 0)
  IO.println "request\tvalue\toutcome\tsides\tvolume\tfull\twork\tus: sides\tsearch\tno cuts\twhole\tnodes\tshared"
  for line in ← IO.FS.lines "scripts/m25/certificates.tsv" do
    let [name, value, kind, evidence] := line.splitOn "\t" | throwError line
    let [set, i] := name.splitOn ":" | throwError name
    let some (n, s) := (((sets.lookup set).getD #[])[i.toNat?.getD 0]?) | throwError name
    let v := value.toNat?.getD 0
    let (m, gs) := Cleap.Bridge.LeastPoint.valueSystem .nil (query n s) (.ofNat v)
    unless m == n && gs.length == s.length + 2 do throwError "{name}: other rows"
    let ev ← ofExcept (ofJson evidence)
    let rows := rowsOf gs
    if kind == "unbounded" then
      let [[i, d], z, r] := ev | throwError line
      let (z, r) := (z.map Int.toNat, r.map Int.toNat)
      unless 0 < d && z.length == n && i.toNat < n && 0 < at0 r i.toNat && gs.all (fun c => dot c.cs z + d * c.k ≤ 0) &&
        gs.all (fun c => dot c.cs r ≤ 0) do throwError "{name}: the premises fail"
      counts := (counts.1, counts.2.1, counts.2.2 + 1)
      IO.println s!"{name}\t{value}\tunbounded"
      continue
    let lss := ev.dropLast.dropLast
    let [[d], z] := ev.drop lss.length | throwError line
    unless 0 < d && z.length == n && gs.all (fun c => dot c.cs (z.map Int.toNat) + d * c.k ≤ 0) do throwError "{name}: no fractions"
    let .ok (.sides us) := sides n gs lss | throwError "{name}: no sides"
    let w := used true us rows
    let shape := s!"{us}\t{volume us}\t{full us}\t{w}"
    match judge true n gs lss w, judge false n gs lss (full us) with
    | .found _ y, .found _ y' =>
      unless y == y' && gs.all (·.holds y) do throwError "{name}: two answers"
      counts := (counts.1, counts.2.1 + 1, counts.2.2)
      IO.println s!"{name}\t{value}\tfound {y}\t{shape}"
    | .cleared _, .cleared _ =>
      unless judge true n gs lss (w - 1) == .spent us do throwError "{name}: less work is enough"
      if k = 0 then
        let (value, type) ← proof n s v ((lss.take (n - 1)) ++ [(lss.getLastD []).map (· * 0)]) w
        let refused ← try discard <| add `control type value; pure false catch _ => pure true
        unless refused do throwError "a wrong certificate was accepted"
      let (a, b, c) ← parts n rows lss us
      let (value, type) ← proof n s v lss w
      let thm := Name.mkSimple s!"excluded{k}"
      let t ← add thm type value
      for ax in ← collectAxioms thm do
        unless [``propext, ``Quot.sound].contains ax do throwError "{name}: {ax}"
      k := k + 1
      counts := (counts.1 + 1, counts.2)
      IO.println s!"{name}\t{v}\tcleared\t{shape}\t{a}\t{b}\t{c.elim "-" toString}\t{t}\t{value.sizeWithoutSharing}\t{← value.numObjs}"
    | _, _ => throwError "{name}: the two searches differ"
  IO.println s!"{counts.1} excluded, {counts.2.1} found, {counts.2.2} unbounded"
  IO.println "\nfamily 2x + 2y = 2u + 1\nu\tvolume\tfull\twork\tus: sides\tsearch\tno cuts"
  for u in ([0, 1, 2, 3, 5, 7, 15, 31] : List Nat) do
    let rows : List M25Box.Row := [([2, 2], -(2 * u + 1)), ([-2, -2], 2 * u + 1)]
    let (a, b, c) ← parts 2 rows [[1, 0], [1, 0]] [u, u]
    IO.println s!"{u}\t{volume [u, u]}\t{full [u, u]}\t{used true [u, u] rows}\t{a}\t{b}\t{c.elim "-" toString}"

set_option maxHeartbeats 0 in
run_meta replay

end M25Replay
