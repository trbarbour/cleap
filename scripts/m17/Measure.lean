import Cleap.Bridge.M17Both
import Cleap.Bridge.M7Any
import Cleap.Bridge.M7Member

/-!
# The measurement of step M17 (doc/TASK-LEAN-AFTER-476.md, M17)

* `m17 residual FILE`: the requests that `scripts/m15/residual.tsv` names, each built again from its seed, and the elimination with the
  equation alone at the limits 200 and 500. No table is asked.
* `m17 value SET FROM TO`: the combined path (`M17Both.both`) for the values 0 and 3, with four tables. One line for each request that a table
  leaves open, and at the end how many replies of each kind the tables gave.
* `m17 any SET FROM TO`: the same for any result, with two tables, and the systems that pairs refute and step M13's elimination didn't.
* `m17 stress SET INDEX`: both eliminations of one system, whatever the pairs say.

The fields are separated by tabs. The generator is a copy of `scripts/m14`, with its sets and seeds; the limited elimination is that of `scripts/m15`.
-/

open Cleap.Source (Ctx Ty Tm Var Val Env Rel)
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint (Con valueSystem valueCons)
open Cleap.Bridge.M13Sum (sumOk rowsAt)
open Cleap.Bridge.M15Sum (valueSumOk)
open Cleap.Bridge.AbsCases (natCtx lets Proposer pairProposer rowsOf refutesN firstOk peel chainLen Row fmStep FMRow unit)
open Cleap.Bridge.ValRule (libXV libXVChecker)
open Cleap.Bridge.M14Find (Budget Reply Limit elimSharp elimWithin answer afterTable)
open Cleap.Bridge.M17Both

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

/-- The time of a computation in microseconds, beside its value. -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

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

/-! ## Replies as text -/

def Limit.name : Limit → String | .rows => "rows" | .combos => "combos" | .size => "size"

def showWork (w : Cleap.Bridge.M14Find.Work) : String := s!"{w.combos}/{w.rows}/{w.size}"

/-- Three fields: how a stage ended, its vector, and what it used. -/
def showReply : Reply → String
  | .pair ls => s!"pair\t{ls}\t-"
  | .sum ls w => s!"sum\t{ls}\t{showWork w}"
  | .twoRows => "two\t-\t-"
  | .noSum _ w => s!"miss\t-\t{showWork w}"
  | .stopped l a k w => s!"stop:{Limit.name l}:{a.elim "-" toString}:{k}\t-\t{showWork w}"

def showStage : Stage → String
  | .notAsked .answered => "answered\t-\t-"
  | .notAsked .closed => "closed\t-\t-"
  | .notAsked .off => "off\t-\t-"
  | .notAsked .unread => "unread\t-\t-"
  | .asked r => showReply r

def round200 : Limits := ⟨⟨200, 200, 10 ^ 9⟩, ⟨200, 200, 10 ^ 9⟩⟩

/-! ## The residual requests of step M15 -/

def residual (file : String) : IO Unit := do
  let a := systems "A"; let b := systems "B"; let c := systems "C"
  for line in ← IO.FS.lines file do
    let name :: v :: _ := line.splitOn "\t" | throw (.userError line)
    let [set, i] := name.splitOn ":" | throw (.userError line)
    let (some v, some i) := (v.toNat?, i.toNat?) | throw (.userError line)
    let some (n, s) := (if set == "A" then a else if set == "B" then b else c)[i]? | throw (.userError line)
    let e := query n s
    let same := decide (valueSystem .nil e (.ofNat v) = textRows n s v)
    let mut out := [name, toString v, toString n, toString same]
    for L in [round200, advised] do
      let (r, t) ← timed fun _ => valueReply (elimSharp L.value) .nil e (.ofNat v)
      -- the check of step M15 builds the rows from the request again
      let ok := r.vector.all (valueSumOk .nil e (.ofNat v))
      out := out ++ [showReply r, toString ok, toString t]
    let (r, t) ← timed fun _ => firstOk (valueSumOk .nil e (.ofNat v)) (pairProposer n (rowsAt (textRows n s v).2 (List.replicate n 0)))
    out := out ++ [r.elim "-" toString, toString t, toString s]
    IO.println ("\t".intercalate out)

/-! ## The tables -/

def leaves : List libXV.Root := [.inl .guardAtom, .inl .letFree, .inr .guardsClash]

def valueLast : Table libXV.Root := ⟨leaves ++ [.inr .valueClash, .inl .freeN], by decide⟩
def anyLast : Table libXV.Root := ⟨leaves ++ [.inl .freeN], by decide⟩
def anyFirst : Table libXV.Root := ⟨.inl .freeN :: leaves, by decide⟩

/-- For a value: `freeN` last, `freeN` first, without `freeN`, and without `valueClash`. -/
def valueTables : List (String × Table libXV.Root) :=
  [("last", valueLast), ("first", ⟨.inl .freeN :: leaves ++ [.inr .valueClash], by decide⟩),
   ("noFree", ⟨leaves ++ [.inr .valueClash], by decide⟩), ("noValue", ⟨leaves ++ [.inl .freeN], by decide⟩)]

def anyTables : List (String × Table libXV.Root) :=
  [("last", anyLast), ("first", anyFirst)]

/-- The second pass of step M14 over a whole table, to compare with. -/
def m14 : TableChecker libXV := afterTable (elimSharp advised.guards)

def kind : Status libXV.Cert libXV.Root → String
  | .hasResult .. => "yes"
  | .certified c _ => s!"no:{libXV.label (libXV.root c)}"
  | .noRule => "open, exact"
  | .noCertificate _ => "open, not exact"
  | _ => "other"

def anyKind : AnyStatus libXV.Cert libXV.Root (Val .nat) → String
  | .hasResult .. => "yes"
  | .absent c => s!"no:{libXV.label (libXV.root c)}"
  | .noRule => "open, exact"
  | .noCertificate _ => "open, not exact"
  | _ => "other"

def count (kinds : List (String × Nat)) (k : String) : List (String × Nat) := match kinds.lookup k with
  | some c => (k, c + 1) :: kinds.filter (·.1 != k)
  | none => (k, 1) :: kinds

/-- Whether a table with the second pass of step M14 gives the certificate of stage 2, or none where stage 2 has none. -/
def agrees {ρ : Env []} {e : Tm [] .nat} (c : Option (GuardSum ρ e)) (r : Option libXV.Cert) : String :=
  match c, r with
  | none, none => "same"
  | some c, some c' => if c.cert = c' then "same" else "other certificate"
  | none, some c' => s!"only M14: {libXV.label (libXV.root c')}"
  | some _, none => "only here"

def valueLine (set : String) (i n : Nat) (s : List (List Int × Int)) (kinds : List (String × Nat)) : IO (List (String × Nat)) := do
  let e := query n s
  let mut kinds := kinds
  for v in [0, 3] do
    let member := (Cleap.Bridge.LineMember.source e .nil (.ofNat v)).map (·.unknowns)
    -- not counted: the first call to touch the system's data is slower
    let _ ← timed fun _ => kind (statusAt libXVChecker valueLast .nil e (.ofNat v) false false member)
    for (t, tbl) in valueTables do
      let (old, told) ← timed fun _ => statusAt libXVChecker tbl .nil e (.ofNat v) false false member
      let (r, tnew) ← timed fun _ => both advised tbl .nil e (.ofNat v) false member
      unless r.old = old do throw (.userError s!"{set}:{i} at {v}: the old reply changed")
      kinds := count kinds s!"{t}\t{kind old}"
      if Cleap.Bridge.M15Sum.isOpen old then
        let verdict := match r.verdict with | .kept => "open" | .noResult _ => "no result" | .excluded _ => "excluded"
        let guard := match r.verdict with | .noResult c => some c | _ => none
        let after := match m14.check tbl .nil e (.ofNat v) with | some c => some c | none => none
        -- what the guards' elimination and the equation's would say of the same request by themselves
        let (alone, talone) ← timed fun _ => valueReply (elimSharp advised.value) .nil e (.ofNat v)
        let (_, tguards) ← timed fun _ => guardReply (elimSharp advised.guards) .nil e
        let limited := firstOk (valueSumOk .nil e (.ofNat v)) (elim n (rowsAt (textRows n s v).2 (List.replicate n 0)))
        IO.println ("\t".intercalate [s!"{set}:{i}", toString v, t, kind old, verdict, showStage r.guards, showStage r.value, agrees guard after,
          showReply alone, limited.elim "-" toString, s!"{told}/{tnew}/{tguards}/{talone}", toString n, toString s])
  return kinds

def anyLine (set : String) (i n : Nat) (s : List (List Int × Int)) (kinds : List (String × Nat)) : IO (List (String × Nat)) := do
  let e := query n s
  let mut kinds := kinds
  let witness := (Cleap.Bridge.AnyWitness.source e .nil).map fun w => (w.law, w.v)
  let _ ← timed fun _ => anyKind (anyStatusAt libXVChecker anyLast .nil e none witness)
  for (t, tbl) in anyTables do
    let (old, told) ← timed fun _ => anyStatusAt libXVChecker tbl .nil e none witness
    let (r, tnew) ← timed fun _ => bothAny (elimSharp advised.guards) tbl .nil e witness
    unless r.old = old do throw (.userError s!"{set}:{i}: the old reply changed")
    kinds := count kinds s!"{t}\t{anyKind old}"
    if isOpenAny old then
      let guard := match r.verdict with | .noResult c => some c | .kept => none
      let (after, tafter) ← timed fun _ => m14.absent tbl .nil e
      let (_, tguards) ← timed fun _ => guardReply (elimSharp advised.guards) .nil e
      let whole := (peel (chainLen e) e).map fun body => rowsOf (chainLen e) .nil (Cleap.Bridge.AbsRules.leadAtoms body)
      let (_, twhole) ← timed fun _ => answer (elimSharp advised.guards) n (whole.getD [])
      IO.println ("\t".intercalate [s!"{set}:{i}", "any", t, anyKind old, if guard.isSome then "no result" else "open", showStage r.guards, agrees guard after,
        s!"{told}/{tnew}/{tguards}/{twhole}/{tafter}", toString n, toString s])
  -- the systems that pairs refute and the limited elimination of step M13 didn't
  if let some body := peel (chainLen e) e then
    let as := Cleap.Bridge.AbsRules.leadAtoms body
    let ok := refutesN (chainLen e) .nil as
    let rows := rowsOf (chainLen e) .nil as
    if let some ls := firstOk ok (pairProposer (chainLen e) rows) then
      if (firstOk ok (elim (chainLen e) rows)).isNone then
        let r := bothAny (elimSharp advised.guards) anyFirst .nil e witness
        IO.println s!"{set}:{i}\tpair only\tfirst\t{anyKind r.old}\t{ls}\t{match r.old with | .absent (.inl (.freeN _ ls')) => decide (ls = ls') | _ => false}\t{anyKind (anyStatusAt libXVChecker anyLast .nil e none witness)}"
  return kinds

/-- Whatever the pairs say, both eliminations of the guards at the advised limits, and the whole path for any result. -/
def stress (set : String) (i : Nat) : IO Unit := do
  let some (n, s) := (systems set)[i]? | throw (.userError "no such system")
  let e := query n s
  let some body := peel n e | throw (.userError "unpeeled")
  let rows := rowsOf n .nil (Cleap.Bridge.AbsRules.leadAtoms body)
  let (r, t) ← timed fun _ => rest (elimSharp advised.guards) n rows
  let (r', t') ← timed fun _ => rest (elimWithin advised.guards) n rows
  let witness := (Cleap.Bridge.AnyWitness.source e .nil).map fun w => (w.law, w.v)
  let (b, tb) ← timed fun _ => bothAny (elimSharp advised.guards) anyLast .nil e witness
  IO.println ("\t".intercalate [s!"{set}:{i}", toString n, toString s.length, showReply r, toString t, showReply r', toString t', anyKind b.old, showStage b.guards, toString tb])

def main (args : List String) : IO Unit := do
  let run (line : String → Nat → Nat → List (List Int × Int) → List (String × Nat) → IO (List (String × Nat))) (set a b : String) : IO Unit := do
    let (some a, some b) := (a.toNat?, b.toNat?) | throw (.userError "two numbers")
    let all := systems set
    let mut kinds := []
    for i in [a : min b all.size] do
      let (n, s) := all.getD i (0, [])
      kinds ← line set i n s kinds
    for (k, c) in kinds do IO.println s!"#\t{set}\t{k}\t{c}"
  match args with
  | ["residual", file] => residual file
  | ["value", set, a, b] => run valueLine set a b
  | ["any", set, a, b] => run anyLine set a b
  | ["stress", set, i] => stress set (i.toNat?.getD 0)
  | _ => throw (.userError "m17 residual FILE | (value|any) SET FROM TO | stress SET INDEX")
