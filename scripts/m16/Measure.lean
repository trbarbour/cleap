import Cleap.Bridge.M16Root
import Cleap.Bridge.M7Any

/-!
# The measurement of step M16 (doc/TASK-LEAN-AFTER-451.md M16)

`m16 root SET K M` prints one line for each system `SET:I` with `I % M = K`, its fields separated by tabs: the same vectors checked at
zero and above the raised bounds, and for a system that `guardsClash` leaves open the replies of the tables, the outcome of the search
by cases of step M13, and times in microseconds. `m16 wide LIMIT SET I...` runs elimination with another limit. The generator, the sets A, B, C and E, and the limited elimination are copies of those of `scripts/m13`.
-/

open Cleap.Source (Ctx Ty Tm Var Val Env Rel)
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases (natCtx lets Proposer pairProposer fmStep FMRow unit)
open Cleap.Bridge.ValRule (libXV rsXV)
open Cleap.Bridge.M13Sum
open Cleap.Bridge.M16Root (zeros rootBound rootOk)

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

/-- The sets that are drawn at random. A, B and C are those of the steps M10 to M12. E has more guards and small constants,
so that more systems have solutions in fractions only. -/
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

/-- **The built set D**: `t ≤ a + b`, and for each of `a` and `b` two guards that together bound it, over the same `u`, `v`
and `w`: `u + v + p·a ≤ w` and `w + q·a ≤ u + v + r`. All choices of the numbers up to 3. It is no sample of anything: it has
systems that only a sum inside a case refutes. -/
def built : Array (Nat × List (List Int × Int)) := Id.run do
  let mut out := #[]
  for t in [1, 2, 3] do for p in [1, 2, 3] do for q in [1, 2, 3] do for r in [1, 2, 3] do
    for p' in [1, 2, 3] do for q' in [1, 2, 3] do for r' in [1, 2, 3] do
      out := out.push (5, [([0, 0, 0, -1, -1], (t : Int)), ([-1, 1, 1, p, 0], 0), ([1, -1, -1, q, 0], -r),
        ([-1, 1, 1, 0, p'], 0), ([1, -1, -1, 0, q'], -r')])
  return out

def systems (set : String) : Array (Nat × List (List Int × Int)) :=
  if set == "D" then built else (recipe? set).elim #[] drawn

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

/-! ## The tables -/

/-- The most rows that elimination may make at one step, as in step M13. -/
def rowLimit : Nat := 5000

/-- **The rows that `fmProposer` ends with, before it keeps those with a positive constant**; none past the limit. -/
def elimRows (limit : Nat) (n : Nat) (rows : List Cleap.Bridge.AbsCases.Row) : Option (List FMRow) :=
  let m := rows.length
  let start : List FMRow := (List.range m).flatMap fun i =>
    match rows.getD i ⟨[], none, .le⟩ with
    | ⟨co, some k, .le⟩ => [⟨co, k, unit m i 1⟩]
    | ⟨co, some k, .eq⟩ => [⟨co, k, unit m i 1⟩, ⟨co.map (- ·), -k, unit m i (-1)⟩]
    | _ => []
  let nonneg : List FMRow := (List.range n).map fun j => ⟨unit n j (-1), 0, List.replicate m 0⟩
  (List.range n).foldl (init := some (start ++ nonneg)) fun rs j => rs.bind fun rs =>
    let pos := rs.countP fun r => 0 < r.co.getD j 0
    let neg := rs.countP fun r => r.co.getD j 0 < 0
    if pos * neg > limit then none else some (fmStep j rs)

/-- **`fmProposer` with a limit on its rows**, as in step M13; past the limit it proposes nothing. -/
def elimTo (limit : Nat) : Proposer := fun n rows =>
  (((elimRows limit n rows).getD []).filter fun r => 0 < r.k).map (·.mult)
def elim : Proposer := elimTo rowLimit

def leaves : List libXV.Root := [.inl .guardAtom, .inl .letFree, .inr .guardsClash]
/-- The table of `gap`, and the table of `gapSum`. -/
def clash : Table libXV.Root := ⟨leaves, by decide⟩
def clashSum : Table libXV.Root := ⟨leaves ++ [.inl .freeN], by decide⟩
/-- The checker of the command, and the same with elimination as the proposer. -/
def pairs : TableChecker libXV := Cleap.Bridge.ValRule.libXVChecker
def elimination : TableChecker libXV := .ofRootSearch (rsXV elim)

abbrev St := AnyStatus libXV.Cert libXV.Root (Val .nat)

/-- The reply to "any result", as the command gives it: a generated witness first, then the table. -/
def reply (ck : TableChecker libXV) (tbl : Table libXV.Root) (e : Tm [] .nat) : St :=
  anyStatusAt ck tbl .nil e none ((Cleap.Bridge.AnyWitness.source e .nil).map fun w => (w.law, w.v))

def St.kind : St → String
  | .absent (.inl c) => s!"no:{c.root.label}"
  | .absent (.inr c) => match c with
    | .guardsClash .. => "no:clash" | .guardsCycle .. => "no:cycle" | .guardsTree .. => "no:tree" | c => s!"no:{c.root.label}"
  | .hasResult .. => "yes"
  | _ => "open"

/-- Why the search of `guardsClash` stops, as in `REPORT-M12`. -/
def why : Shared → String
  | .found _ => "found" | .refuted _ => "refuted"
  | .undecided (.tooWide ..) _ => "ways" | .undecided (.pushesMore ..) _ => "three"
  | .undecided (.climbing ..) _ => "climbing" | .undecided .spent _ => "spent"

/-- The time of a computation in microseconds, beside its value. -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())


/-! ## The runs -/

/-- What `boundAt` reads: how raising from zero ends. -/
def ends (n : Nat) (gs : List Con) : String :=
  match solve (inClass gs) fuel (zeros n) with | .least _ => "least" | .clash .. => "clash" | .climbing => "climbing"

/-- The bounds again, under another name so that the compiler doesn't reuse them where they are timed. -/
@[noinline] def boundAgain (n : Nat) (gs : List Con) : List Nat := rootBound n gs

/-- The bounds by rounds alone, without the 200 steps of `solve` before them (`rounds_le` is their soundness). -/
def byRounds (n : Nat) (gs : List Con) : List Nat := Cleap.Bridge.Diff.rounds gs Cleap.Bridge.Diff.roundsDone (zeros n)

/-- **One list of vectors, each checked at zero, above the raised bounds, and above the bounds by rounds**: how many there are and
how many each check accepts, then the first accepted at zero and above the raised bounds. -/
def three (n : Nat) (gs : List Con) (r q : List Nat) (vs : List (List Int)) : String :=
  let at_ (p : List Nat) := vs.filter (sumOk gs p)
  let z := at_ (zeros n); let a := at_ r; let b := at_ q
  let lost := z.countP fun l => !a.contains l
  s!"{vs.length}/{z.length}/{a.length}/{b.length}{if lost == 0 then "" else "LOST"}\t{z.head?.elim "-" toString}\t{a.head?.elim "-" toString}"

@[noinline] def roundsAgain (n : Nat) (gs : List Con) : List Nat := byRounds n gs

def outcome (n : Nat) (gs : List Con) (P : Proposer) : String :=
  match searchAfter P true points n gs with
  | .found _ => "yes" | .undecided .. => "open"
  | .refuted ss => (if refutesSum n gs ss then "" else "WRONG") ++ match ss with
    | [.sum .start _] => "zero" | [.sum .raised _] => "raised"
    | _ => s!"tree{ss.length}"

def line (name : String) (n : Nat) (s : List (List Int × Int)) : IO String := do
  let e := query n s
  let gs := cons s
  let same := decide (system (Cleap.Bridge.SumFibre.numIx .nil) 0 e = (n, gs))
  let old := St.kind (reply pairs clash e)
  let r := rootBound n gs
  let q := byRounds n gs
  let rows := rowsAt gs (zeros n); let rowsR := rowsAt gs r
  let ps := pairProposer n rows
  let es := (elimRows rowLimit n rows).map (·.map (·.mult))
  -- the bounds change the constants of the rows and nothing that either proposer combines
  let obl := ps == pairProposer n rowsR && es == (elimRows rowLimit n rowsR).map (·.map (·.mult))
  let mut out := [name, toString n, if same && obl then "ok" else "WRONG", old,
    if old == "open" then why (searchFrom n gs) else "-", ends n gs, toString r, toString q,
    three n gs r q ps, match es with | none => "limit\t-\t-" | some vs => three n gs r q vs]
  if old == "open" then
    let x := St.kind (reply pairs clashSum e); let y := St.kind (reply elimination clashSum e)
    let fails := x == "open" && y == "open"
    let first (P : Proposer) := Cleap.Bridge.M16Root.find? P n gs .raised
    let (_, tb) ← timed fun _ => boundAgain n gs
    let (_, tq) ← timed fun _ => roundsAgain n gs
    let (pr, tp) ← timed fun _ => first pairProposer
    let (el, te) ← timed fun _ => first elim
    out := out ++ [x, y, if fails then outcome n gs pairProposer else "-", if fails then outcome n gs elim else "-",
      s!"{pr.isSome}/{el.isSome}", s!"{tb}/{tq}/{tp}/{te}"]
  else out := out ++ ["-", "-", "-", "-", "-", "-"]
  return "\t".intercalate (out ++ [toString s])

/-- Elimination with another limit, for one system: whether it ends, and what it finds at zero and above the raised bounds. -/
def wide (limit : Nat) (name : String) (n : Nat) (s : List (List Int × Int)) : String :=
  let gs := cons s
  let r := rootBound n gs
  match elimRows limit n (rowsAt gs (zeros n)) with
  | none => s!"{name}\tlimit"
  | some rs => s!"{name}\t{three n gs r (byRounds n gs) (rs.map (·.mult))}"

def main (args : List String) : IO Unit := do
  match args with
  | ["root", set, k, m] =>
    -- every `m`th system from the `k`th, so that several processes share a set
    let some k := k.toNat? | throw (.userError "a number")
    let some m := m.toNat? | throw (.userError "a number")
    let mut i := 0
    for (n, s) in systems set do
      if i % m == k then IO.println (← line s!"{set}:{i}" n s)
      i := i + 1
  | "wide" :: limit :: set :: is =>
    let some limit := limit.toNat? | throw (.userError "a number")
    let all := systems set
    for i in is.filterMap (·.toNat?) do
      if let some (n, s) := all[i]? then IO.println (wide limit s!"{set}:{i}" n s)
  | _ => throw (.userError "m16 root (A|B|C|D|E) K M | m16 wide LIMIT SET INDEX...")
