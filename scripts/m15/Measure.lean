import Cleap.Bridge.M15Sum
import Cleap.Bridge.M7Any
import Cleap.Bridge.M7Member

/-!
# The measurement of step M15 (doc/TASK-LEAN-AFTER-451.md, M15.3)

`m15 base SET FROM COUNT` asks each system of a set for the values 0 and 3, and prints one line for each request that the
tables leave open without `freeN`, and at the end how many requests had which reply. `scripts/m15/run.sh` says how the parts
are put together. The generator of the systems, the query and the tables are copies of those of `scripts/m13`, whose
sets A, B and C are measured here, so a request is named as there: `SET:INDEX` and the value.
-/

open Cleap.Source (Ctx Ty Tm Var Val Env Rel)
open Cleap.Bridge.LeastPoint
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases (natCtx lets Proposer pairProposer fmStep FMRow unit firstOk)
open Cleap.Bridge.ValRule (libXV rsXV ValCert ValRoot)
open Cleap.Bridge.M13Sum
open Cleap.Bridge.M15Sum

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
/-- For a requested value, with the rule for the value's equation. -/
def valued : Table libXV.Root := ⟨leaves ++ [.inr .valueClash], by decide⟩
def valuedSum : Table libXV.Root := ⟨leaves ++ [.inr .valueClash, .inl .freeN], by decide⟩

/-- The checker of the command, and the same with elimination as the proposer. -/
def pairs : TableChecker libXV := Cleap.Bridge.ValRule.libXVChecker
def elimination : TableChecker libXV := .ofRootSearch (rsXV elim)

/-! ## The runs -/

/-- The reply about one value. -/
def replyValue (ck : TableChecker libXV) (tbl : Table libXV.Root) (e : Tm [] .nat) (v : Nat) : Status libXV.Cert libXV.Root :=
  statusAt ck tbl .nil e (.ofNat v) false false ((Cleap.Bridge.LineMember.source e .nil (.ofNat v)).map (·.unknowns))

def kind : Status libXV.Cert libXV.Root → String
  | .hasResult .. => "yes"
  | .certified c _ => s!"no:{libXV.label (libXV.root c)}"
  | .noRule => "open, exact"
  | .noCertificate _ => "open, not exact"
  | _ => "other"

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- What one proposer gives for a request: the certificate or `-`, how many proposals, and the microseconds of proposing and of
checking until the first is accepted. -/
def tryOne (P : Proposer) (e : Tm [] .nat) (v : Nat) : IO String := do
  let s := valueSystem .nil e (.ofNat v)
  let (ps, t) ← timed fun _ => P s.1 (rowsAt s.2 (List.replicate s.1 0))
  let (c, tc) ← timed fun _ => firstOk (valueSumOk .nil e (.ofNat v)) ps
  return s!"{c.elim "-" toString}\t{ps.length}\t{t}\t{tc}"

/-- What the search with sums of step M13 says of the request: its counts are of these. A sum there may start from zero or from the
bounds that raising reaches, or be a leaf below a case; and the search
of the library, which runs first there, may end at once with a cycle or a climb. -/
def search (P : Proposer) (e : Tm [] .nat) (v : Nat) : String :=
  let s := valueSystem .nil e (.ofNat v)
  match searchAfter P true points s.1 s.2 with
  | .found x => s!"yes {x}"
  | .undecided .. => "open"
  | .refuted ss => if refutesSum s.1 s.2 ss then
      match ss with
      | [.sum .start _] => "no, one sum"
      | [.sum .raised ls] => s!"no, one raised sum {ls}"
      | [.step (.cycle ..)] => "no, one cycle"
      | [.step _] => "no, one climb"
      | _ => s!"no, {ss.length} nodes"
    else "WRONG"

def main (args : List String) : IO Unit := do
  let ["base", set, first, count] := args | throw (.userError "m15 base (A|B|C) FROM COUNT")
  let (some first, some count) := (first.toNat?, count.toNat?) | throw (.userError "two numbers")
  let all := systems set
  let mut kinds : List (String × Nat) := []
  for i in [first : min (first + count) all.size] do
    let some (n, s) := all[i]? | continue
    let e := query n s
    let guards := cons s
    for v in [0, 3] do
      let old := replyValue pairs valued e v
      let k := kind old
      kinds := match kinds.lookup k with
        | some c => (k, c + 1) :: kinds.filter (·.1 != k)
        | none => (k, 1) :: kinds
      if isOpen old then
        -- the rows are those of the text: the guards, then the result at most and at least the value
        let one := (List.range n).map fun j => if j == 0 then (1 : Int) else 0
        let expected := (n, guards ++ [⟨0, one, -v⟩, ⟨0, one.map (-·), v⟩])
        let same := decide (valueSystem .nil e (.ofNat v) = expected)
        let byPairs := kind (replyValue pairs valuedSum e v)
        let byElim := kind (replyValue elimination valuedSum e v)
        let p ← tryOne pairProposer e v
        let f ← tryOne elim e v
        -- the search is asked only where no table has an answer
        let left := byPairs.startsWith "open" && byElim.startsWith "open"
        let (c, d) := if left then (search pairProposer e v, search elim e v) else ("-", "-")
        IO.println ("\t".intercalate [s!"{set}:{i}", toString v, toString n, toString same, k, byPairs, byElim, p, f, c, d, toString s])
  for (k, c) in kinds do IO.println s!"#\t{set}\t{k}\t{c}"
