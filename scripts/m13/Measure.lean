import Cleap.Bridge.M13Sum
import Cleap.Bridge.M7Any
import Cleap.Bridge.M7Member

/-!
# The measurement of step M13 (doc/TASK-M13.md M13.1, M13.3)

`m13 gen SET` prints a set of systems, `m13 base SET` runs the tables and the two proposers on each of its systems, and
`m13 sums SET` runs the searches with sums where the search of `guardsClash` leaves a system open, and `m13 values SET` the same
for the requested values that every table leaves open. `m13 cycle SET` times the trials of the library with a cycle looked for
before raising. One line for each
system, its fields separated by tabs, the first one its name `SET:INDEX`. The sets A, B and C are those of the steps M10 to
M12, drawn in the same way from the same seeds.
-/

open Cleap.Source (Ctx Ty Tm Var Val Env Rel)
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases (natCtx lets Proposer pairProposer fmProposer fmStep FMRow unit pairTwo rowsOf refutesN)
open Cleap.Bridge.ValRule (libXV rsXV ValCert ValRoot)
open Cleap.Bridge.M13Sum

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

/-- The most rows that elimination may make at one step here. -/
def rowLimit : Nat := 5000

/-- **`fmProposer` with a limit on its rows**; past the limit it proposes nothing. The library's own has none: five unknowns with
seven guards took ten million rows. -/
def elim : Proposer := fun n rows =>
  let m := rows.length
  let start : List FMRow := (List.range m).flatMap fun i =>
    match rows.getD i ⟨[], none, .le⟩ with
    | ⟨co, some k, .le⟩ => [⟨co, k, unit m i 1⟩]
    | ⟨co, some k, .eq⟩ => [⟨co, k, unit m i 1⟩, ⟨co.map (- ·), -k, unit m i (-1)⟩]
    | _ => []
  let nonneg : List FMRow := (List.range n).map fun j => ⟨unit n j (-1), 0, List.replicate m 0⟩
  let final := (List.range n).foldl (init := some (start ++ nonneg)) fun rs j => rs.bind fun rs =>
    let pos := rs.countP fun r => 0 < r.co.getD j 0
    let neg := rs.countP fun r => r.co.getD j 0 < 0
    if pos * neg > rowLimit then none else some (fmStep j rs)
  ((final.getD []).filter fun r => 0 < r.k).map (·.mult)

def leaves : List libXV.Root := [.inl .guardAtom, .inl .letFree, .inr .guardsClash]
/-- The table of `gap`, and the table of `gapSum`. -/
def clash : Table libXV.Root := ⟨leaves, by decide⟩
def clashSum : Table libXV.Root := ⟨leaves ++ [.inl .freeN], by decide⟩
/-- For a requested value, with the rule for the value's equation. -/
def valued : Table libXV.Root := ⟨leaves ++ [.inr .valueClash], by decide⟩
def valuedSum : Table libXV.Root := ⟨leaves ++ [.inr .valueClash, .inl .freeN], by decide⟩

/-- The checker of the command, and the same with elimination as the proposer. -/
def pairs : TableChecker libXV := Cleap.Bridge.ValRule.libXVChecker
def elimination : TableChecker libXV := .ofRootSearch (rsXV elim)

abbrev St := AnyStatus libXV.Cert libXV.Root (Val .nat)

/-- The reply to "any result", as the command gives it: a generated witness first, then the table. -/
def reply (ck : TableChecker libXV) (tbl : Table libXV.Root) (e : Tm [] .nat) : St :=
  anyStatusAt ck tbl .nil e none ((Cleap.Bridge.AnyWitness.source e .nil).map fun w => (w.law, w.v))

/-- The reply about one value. -/
def replyValue (ck : TableChecker libXV) (tbl : Table libXV.Root) (e : Tm [] .nat) (v : Nat) : Status libXV.Cert libXV.Root :=
  statusAt ck tbl .nil e (.ofNat v) false false ((Cleap.Bridge.LineMember.source e .nil (.ofNat v)).map (·.unknowns))

def short {α : Type} [Repr α] (x : α) : String := ((reprStr x).replace "\n" " ").replace "Cleap.Bridge." ""

def St.kind : St → String
  | .absent (.inl c) => s!"no:{c.root.label}"
  | .absent (.inr c) => match c with
    | .guardsClash .. => "no:clash" | .guardsCycle .. => "no:cycle" | .guardsTree .. => "no:tree" | c => s!"no:{c.root.label}"
  | .hasResult .. => "yes"
  | _ => "open"

def valueKind : Status libXV.Cert libXV.Root → String
  | .hasResult .. => "yes"
  | .certified c _ => s!"no:{libXV.label (libXV.root c)}"
  | _ => "open"

/-- Why the search of `guardsClash` stops, as in `REPORT-M12`. -/
def why : Shared → String
  | .found _ => "found" | .refuted _ => "refuted"
  | .undecided (.tooWide ..) _ => "ways" | .undecided (.pushesMore ..) _ => "three"
  | .undecided (.climbing ..) _ => "climbing" | .undecided .spent _ => "spent"

/-! ## The runs -/

/-- The time of a computation in microseconds, beside its value. -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- What a proposer gives at the root: how many vectors, how many of them each check accepts (that of `freeN` on the
guards of the query, and that of this step above zero), the first accepted, and the times of proposing and of checking. -/
def atRoot (P : Proposer) (n : Nat) (e : Tm [] .nat) (gs : List Con) : IO String := do
  match Cleap.Bridge.AbsCases.peel n e with
  | none => return "unpeeled"
  | some body =>
    let as := Cleap.Bridge.AbsRules.leadAtoms body
    let (vs, t) ← timed fun _ => P n (rowsOf n .nil as)
    let ok := vs.filter (refutesN n .nil as)
    let (first, tc) ← timed fun _ => vs.find? (refutesN n .nil as)
    let zero := List.replicate n 0
    let differ := vs.countP fun ls => refutesN n .nil as ls && !sumOk gs zero ls
    -- `freeN` takes a negative multiplier for an equation only, and there is none here
    let differ' := vs.countP fun ls => !refutesN n .nil as ls && sumOk gs zero ls
    return s!"{vs.length}/{ok.length}/{differ + differ'}/{t}/{tc}/{first.elim "-" toString}"

def baseLine (name : String) (n : Nat) (s : List (List Int × Int)) : IO String := do
  let e := query n s
  let gs := cons s
  let same := decide (system (Cleap.Bridge.SumFibre.numIx .nil) 0 e = (n, gs))
  let (a, ta) ← timed fun _ => reply pairs clash e
  let (b, tb) ← timed fun _ => reply pairs clashSum e
  let (c, tc) ← timed fun _ => reply elimination clashSum e
  let keep (x : St) : Bool := St.kind a == "open" || decide (a = x)
  let p ← atRoot pairProposer n e gs
  let f ← atRoot elim n e gs
  let vals := [0, 3].map fun v =>
    let x := replyValue pairs valued e v; let y := replyValue pairs valuedSum e v
    let kept := valueKind x == "open" || decide (x = y)
    s!"{valueKind x}>{valueKind y}>{valueKind (replyValue elimination valuedSum e v)}{if kept then "" else "!"}"
  let w := if St.kind a == "open" then why (searchFrom n gs) else "-"
  return "\t".intercalate [name, toString n, s!"{same && keep b && keep c}", St.kind a, w, St.kind b, St.kind c, p, f,
    ",".intercalate vals, s!"{ta}/{tb}/{tc}", toString s]

/-- The largest multiplier, and how many leaves of each kind a tree has. -/
def shape (ss : List Node) : String :=
  let sums := ss.filterMap fun x => match x with | .sum b ls => some (b, ls) | _ => none
  let top := sums.foldl (fun m (_, ls) => ls.foldl (fun m l => max m l.natAbs) m) 0
  let splits := ss.countP fun x => match x with | .step (.split ..) => true | _ => false
  s!"{ss.length} nodes {splits} splits {sums.countP (·.1 == .start)}+{sums.countP (·.1 == .raised)} sums, multipliers to {top}"

def sumsLine (name : String) (n : Nat) (s : List (List Int × Int)) : IO (Option String) := do
  let gs := cons s
  let (o, t) ← timed fun _ => searchFrom n gs
  unless why o ∉ ["found", "refuted"] do return none
  let mut out := [name, toString n, why o, toString t]
  for (P, early) in [(pairProposer, false), (pairProposer, true), (elim, false), (elim, true)] do
    let (r, t) ← timed fun _ => searchAfter P early points n gs
    let txt ← match r with
      | .found x => pure s!"yes {if gs.all (·.holds x) then "" else "WRONG"}{x}"
      | .undecided .. => pure "open"
      | .refuted ss =>
        let (ok, tc) ← timed fun _ => refutesSum n gs ss
        pure s!"no {if ok then "" else "WRONG "}{shape ss}, checked in {tc}"
    out := out ++ [txt, toString t]
  return some ("\t".intercalate (out ++ [toString s]))

/-- A requested value that both tables leave open, with elimination too: whether its equation is one the rules read, and what the
search with sums says with that equation beside the guards; for a refutation, whether it is one sum from zero. -/
def valueLines (name : String) (n : Nat) (s : List (List Int × Int)) : IO (List String) := do
  let e := query n s
  let mut out := []
  for v in [0, 3] do
    let kind := valueKind (replyValue elimination valuedSum e v)
    if kind == "open" then
      let sys := valueSystem .nil e (.ofNat v)
      let r (P : Proposer) : String := match searchAfter P true points sys.1 sys.2 with
        | .found x => s!"yes {x}"
        | .undecided .. => "open"
        | .refuted ss => s!"no {if refutesSum sys.1 sys.2 ss then "" else "WRONG "}{shape ss}"
      out := out ++ [s!"{name}\t{v}\t{if (valueCons .nil e (.ofNat v)).isEmpty then "unread" else "read"}\t{r pairProposer}\t{r elim}\t{s}"]
  return out

/-! ## A cycle before the climb, in the trials only

A separate experiment (P3 of `REPORT-M12`). A trial gives numbers or nothing, so no certificate depends on the order. -/

/-- `look`, with the cycle looked for before raising. -/
def lookCycle (gs : List Con) (x : List Nat) : Look :=
  match Cleap.Bridge.Diff.cycleIn? (edgesFirst gs x) (Cleap.Bridge.Diff.extra gs x) x.length with
  | some p => .step (.cycle p.1 p.2) []
  | none => look gs x

/-- `trial` with either. -/
def trialBy (lk : List Con → List Nat → Look) (gs : List Con) (ps : Propose) : Nat → List (List (List Nat)) →
    (added : List (List (List Nat)) := []) → Option (List Nat)
  | 0, _, _ => none
  | k + 1, q, b => match pop q b with
    | none => none
    | some ([], q, b) => trialBy lk gs ps k q b
    | some (x :: xs, q, b) => match lk gs x with
      | .found y => some y
      | .step _ ys => trialBy lk gs ps k q ((ys ++ xs) :: b)
      | .stuck _ stop => trialBy lk gs ps k q (ps.at_ stop :: xs :: b)

/-- The four trials of `searchFrom`, in their order, after a search that is undecided. -/
def trialsBy (lk : List Con → List Nat → Look) (n : Nat) (gs : List Con) : Option (List Nat) :=
  let zero := [List.replicate n 0]
  let first : Unit → Option (List Nat) := fun _ =>
    let two := leftOpen gs Con.tries points zero
    if two.1.isEmpty then none else trialBy lk gs Con.tries trials (two.1 ++ [two.2])
  let second : Unit → Option (List Nat) := fun _ =>
    if gs.any Con.pushesMany then
      let many := leftOpen gs Con.both points zero
      trialBy lk gs Con.both trials (many.1 ++ [many.2])
    else none
  let third : Unit → Option (List Nat) := fun _ =>
    trialBy lk gs Con.both trials (((leftOpen gs Con.both points zero).2.take trials).map ([·]))
  let last : Unit → Option (List Nat) := fun _ =>
    if (leftOpen gs (Con.within gs) points zero).1.isEmpty then none else trialBy lk gs (Con.within gs) trials [zero]
  [first, second, third, last].firstM (· ())

/-- The time of the trials in either order, and whether they say the same. `trialsBy look` must agree with the library. -/
def cycleLine (name : String) (n : Nat) (s : List (List Int × Int)) : IO (Option String) := do
  let gs := cons s
  let .undecided .. := search gs points [List.replicate n 0] | return none
  let lib := match searchFrom n gs with | .found x => some x | _ => none
  let (a, ta) ← timed fun _ => trialsBy look n gs
  let (b, tb) ← timed fun _ => trialsBy lookCycle n gs
  let say (x : Option (List Nat)) := if x.isSome then "yes" else "open"
  return some s!"{name}\t{n}\t{if a == lib then "" else "WRONG"}{say a}\t{say b}\t{a == b}\t{ta}\t{tb}\t{why (searchFrom n gs)}\t{s}"

def main (args : List String) : IO Unit := do
  let (cmd, set, only) := match args with
    | [c, s] => (c, s, none) | [c, s, l] => (c, s, l.toNat?) | _ => ("", "", none)
  let mut i := 0
  for (n, s) in systems set do
    let name := s!"{set}:{i}"
    if only.elim true (· == i) then
      match cmd with
      | "gen" => IO.println s!"{name}\t{n}\t{s}"
      | "base" => IO.println (← baseLine name n s)
      | "sums" => if let some l ← sumsLine name n s then IO.println l
      | "cycle" => if let some l ← cycleLine name n s then IO.println l
      | "values" => for l in ← valueLines name n s do IO.println l
      | _ => throw (.userError "m13 (gen|base|sums|values|cycle) (A|B|C|D|E) [INDEX]")
    i := i + 1
