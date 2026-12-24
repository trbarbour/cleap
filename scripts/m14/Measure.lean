import Cleap.Bridge.M14Find
import Cleap.Bridge.M7Any
import Cleap.Bridge.M7Member

/-!
# The measurement of step M14 (doc/TASK-LEAN-AFTER-451.md, M14)

`m14 gen SET` prints a set of systems. `m14 find SET` runs the finder on each, with the budget `ample`, and says what the elimination used:
from that the script `summary.py` reads what a smaller budget gives. `m14 table SET` compares four checkers, the command's, the one
with the finder inside `freeN`, and the finder after the table with either elimination, each with its budget (`wide`, `advised`). One line for each system, its fields
separated by tabs, the first one its name `SET:INDEX`. The sets are those of step M13; the generator is a copy of `scripts/m13`.
-/

open Cleap.Source (Ctx Ty Tm Var Val Env Rel)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases (natCtx lets Proposer pairProposer rowsOf refutesN firstOk peel)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M14Find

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

/-! ## The finder -/

/-- The time of a computation in microseconds, beside its value. -/
@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0) / 1000)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-- More than any use would allow: what a budget loses is read from what this one uses. -/
def ample : Budget := ⟨30000, 60000, 10 ^ 18⟩

/-- For the elimination of the library: the least round budget that loses none of the 194 systems of A, B and C. -/
def wide : Budget := ⟨5000, 5000, 10 ^ 9⟩

/-- **The budget that the report advises**, for the elimination with one combination for the last unknown. -/
def advised : Budget := ⟨500, 500, 10 ^ 9⟩

def Work.show (w : Work) : String := s!"{w.combos}/{w.rows}/{w.size}"

/-- One elimination: how it ends, what it used, how many vectors, the first accepted, and the times to propose and to check. -/
def oneElim (Q : Fallback) (n : Nat) (rows : List Cleap.Bridge.AbsCases.Row) (ok : List Int → Bool) : IO (Option (List Int) × List String) := do
  let (el, te) ← timed fun _ => Q n rows
  let (f, tf) ← timed fun _ => firstOk ok el.vectors
  let ending := match el with | .done .. => "done" | .stopped l a k _ => s!"stopped:{Limit.name l}:{a.elim "-" toString}:{k}"
  return (f, [ending, Work.show el.used, toString el.vectors.length, f.elim "-" toString, s!"{te}/{tf}"])
where
  Limit.name : Limit → String | .rows => "rows" | .combos => "combos" | .size => "size"

/-- The pairs and the two eliminations by themselves, each with its times in microseconds, and whether the finder says the same as the two
lists one after the other. The finder's own replies are `pair`, `sum`, `two`, `none` and `stopped`, for either elimination. -/
def findLine (b : Budget) (name : String) (n : Nat) (s : List (List Int × Int)) : IO String := do
  let some body := peel n (query n s) | return s!"{name}\tunpeeled"
  let as := Cleap.Bridge.AbsRules.leadAtoms body
  let rows := rowsOf n .nil as
  let ok := refutesN n .nil as
  let (ps, tp) ← timed fun _ => pairProposer n rows
  let (p, tc) ← timed fun _ => firstOk ok ps
  let (f, full) ← oneElim (elimWithin b) n rows ok
  let (g, last) ← oneElim (elimSharp b) n rows ok
  let r := answer (elimWithin b) n rows; let r' := answer (elimSharp b) n rows
  let kind : Reply → String | .pair _ => "pair" | .sum .. => "sum" | .twoRows => "two" | .noSum .. => "none" | .stopped .. => "stopped"
  return "\t".intercalate ([name, toString n, toString s.length, toString (r.vector == (p <|> f) && r'.vector == (p <|> g)), kind r, kind r',
    p.elim "-" toString, s!"{tp}/{tc}"] ++ full ++ last ++ [toString s])

/-! ## The tables -/

def leaves : List libXV.Root := [.inl .guardAtom, .inl .letFree, .inr .guardsClash]
/-- `freeN` after the clash of the guards, and before it. -/
def last : Table libXV.Root := ⟨leaves ++ [.inl .freeN], by decide⟩
def first : Table libXV.Root := ⟨.inl .freeN :: leaves, by decide⟩
/-- The same for a requested value, with the rule for its equation. -/
def lastV : Table libXV.Root := ⟨leaves ++ [.inr .valueClash, .inl .freeN], by decide⟩
def firstV : Table libXV.Root := ⟨.inl .freeN :: leaves ++ [.inr .valueClash], by decide⟩

abbrev St := AnyStatus libXV.Cert libXV.Root (Val .nat)

/-- The reply to "any result", as the command gives it: a generated witness first, then the table. -/
def reply (ck : TableChecker libXV) (tbl : Table libXV.Root) (e : Tm [] .nat) : St :=
  anyStatusAt ck tbl .nil e none ((Cleap.Bridge.AnyWitness.source e .nil).map fun w => (w.law, w.v))

/-- The reply about one value. -/
def replyValue (ck : TableChecker libXV) (tbl : Table libXV.Root) (e : Tm [] .nat) (v : Nat) : Status libXV.Cert libXV.Root :=
  statusAt ck tbl .nil e (.ofNat v) false false ((Cleap.Bridge.LineMember.source e .nil (.ofNat v)).map (·.unknowns))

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

def command : TableChecker libXV := Cleap.Bridge.ValRule.libXVChecker
def inside : TableChecker libXV := inserted (elimWithin wide)
def behind : TableChecker libXV := afterTable (elimWithin wide)
/-- The same with one combination for the last unknown. -/
def behindSharp : TableChecker libXV := afterTable (elimSharp advised)

/-- `old`, then the reply of each of the three others: `=` the same, certificate included, `!` another certificate of a rule, or the new
answer where the old table had none. -/
def versus {α : Type} [DecidableEq α] (kind : α → String) (a b c d : α) : String :=
  let one (x : α) : String := if x = a then "=" else if kind a == "open" then if kind x == "open" then "=" else kind x else s!"!{kind x}"
  s!"{kind a}>{one b}>{one c}>{one d}"

def tableLine (name : String) (n : Nat) (s : List (List Int × Int)) : IO String := do
  let e := query n s
  let mut out := [name, toString n]
  -- not counted: the first call to touch the system's data is slower, whichever it is
  let _ ← timed fun _ => St.kind (reply command last e)
  for t in [last, first] do
    let (a, ta) ← timed fun _ => reply command t e
    let (b, tb) ← timed fun _ => reply inside t e
    let (c, tc) ← timed fun _ => reply behind t e
    let (d, td) ← timed fun _ => reply behindSharp t e
    out := out ++ [versus St.kind a b c d, s!"{ta}/{tb}/{tc}/{td}"]
  for v in [0, 3] do
    for t in [lastV, firstV] do
      out := out ++ [versus valueKind (replyValue command t e v) (replyValue inside t e v) (replyValue behind t e v)
        (replyValue behindSharp t e v)]
  return "\t".intercalate out

/-- `m14 COMMAND SET [FROM TO]`: the systems from `FROM` up to `TO`, which isn't one of them; all of them without. -/
def main (args : List String) : IO Unit := do
  let line : Option (String → Nat → List (List Int × Int) → IO String) := match args.head? with
    | some "gen" => some fun name n s => pure s!"{name}\t{n}\t{s}"
    | some "find" => some (findLine ample)
    | some "table" => some tableLine
    | _ => none
  let some line := line | throw (.userError "m14 (gen|find|table) (A|B|C|E) [FROM TO]")
  let set := args.getD 1 ""
  let all := systems set
  let bound (i : Nat) (default : Nat) : Nat := ((args[i]?).bind String.toNat?).getD default
  for i in [bound 2 0 : min (bound 3 all.size) all.size] do
    let (n, s) := all.getD i (0, [])
    IO.println (← line s!"{set}:{i}" n s)
