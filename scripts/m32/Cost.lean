import Recorded
import Cleap.Bridge.M32Cache

/-!
# What a cache of checked rules costs and saves, in compiled code (step M32)

`m32 parts FILE`, `m32 loads FILE` and `m32 periods`; see `run.sh`. FILE is `scripts/m23/derivations.tsv`. The search is step M23's, with every row rounded.
-/

open Cleap.Source (Env Tm)
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M28Reuse
open Cleap.Bridge.M32Cache
open M28

/-- The search as the cache asks it: from the rows of a key alone. -/
def find : Finder := fun K v =>
  match (search K.unknowns (K.rows v) K.result.isSome .every .given).run #[] with
  | ((.found last, _), log) => some (prune log last)
  | _ => none

/-- Microseconds of one call, from `times` calls. The argument changes with each, so that none is shared. -/
@[noinline] def cost (times : Nat) (f : Nat → Nat) : IO Float := do
  let mut sum := 0
  let t0 ← IO.monoNanosNow
  for i in List.range times do
    sum := sum + (← call i)
  let t1 ← IO.monoNanosNow
  if sum = 1 then IO.eprintln ""
  return (t1 - t0).toFloat / 1000 / times.toFloat
where
  @[noinline] call (i : Nat) : IO Nat := pure (f i)

/-! ## Words of memory: a header and one word for each field; numbers below 2^63 have none -/

def wordsList {α : Type} (f : α → Nat) (xs : List α) : Nat := xs.foldl (fun n x => n + 3 + f x) 0
def wordsSrc : Src → Nat | _ => 2
def wordsRule : Rule → Nat
  | .sum ps => 2 + wordsList (fun p => 3 + wordsSrc p.2) ps
  | .div _ s => 3 + wordsSrc s
def wordsGraph (g : Graph) : Nat := 3 + wordsList wordsRule g.rules + wordsSrc g.last
def wordsKey (K : Key) : Nat :=
  5 + wordsList (fun c => 4 + wordsList (fun _ => 0) c.cs) K.guards + (K.result.elim 0 fun p => 5 + wordsList (fun _ => 0) p.1)
def wordsReach (R : Reach) : Nat := 3 + wordsList (fun | .none => 0 | .all => 0 | _ => 2) R.spans
def wordsEntry (E : Cleap.Bridge.M32Cache.Entry) : Nat := 4 + wordsKey E.key + wordsGraph E.graph + (E.set.elim 0 fun R => 2 + wordsReach R)
def wordsDerivation (D : Derivation) : Nat :=
  3 + wordsSrc D.last + wordsList (fun l => 3 + wordsRule l.how + 3 + wordsList (fun _ => 0) l.says.1) D.lines

def noLimit : Nat := 1000000

/-- For each request: the least period of M28 and that of `grow`, and the cost of each part. -/
def parts (x : M28.Entry) (times : Nat) : IO String := do
  let e := query x.n x.system
  let K := keyOf .nil e
  let g := graphOf x.D
  let some R := reachOf .nil e g | throw (.userError s!"{x.name}: no set")
  unless reachWithin .nil e g noLimit = some R do throw (.userError s!"{x.name}: another period")
  let E := Entry.of .nil e g noLimit
  let bare := Entry.of .nil e g 0
  unless E.covers x.value && bare.covers x.value && bare.set.isNone do throw (.userError s!"{x.name}: not covered")
  let some D := find K x.value | throw (.userError s!"{x.name}: not found")
  let tKey ← cost times fun i => (keyOf (.nil : Env []) (query x.n (if i = noLimit then [] else x.system))).guards.length
  let tFind ← cost times fun i => if (find K (if i = noLimit then 0 else x.value)).isSome then 2 else 0
  let tCheck ← cost times fun i => if (check K.unknowns (K.rows (if i = noLimit then 0 else x.value)) D).isSome then 2 else 0
  let tLeast ← cost (times / 10 + 1) fun i => (reachOf .nil e (if i = noLimit then ⟨[], .row 0⟩ else g)).elim 0 (·.period)
  let tGrow ← cost times fun i => (reachWithin .nil e g (noLimit - i)).elim 0 (·.period)
  let tSet ← cost times fun i => if E.answers K (if i = noLimit then 0 else x.value) then 2 else 0
  let tBare ← cost times fun i => if bare.answers K (if i = noLimit then 0 else x.value) then 2 else 0
  let show3 (t : Float) := toString ((t * 1000).round / 1000)
  return "\t".intercalate ([x.name, toString x.value, toString (product g.rules), toString R.period] ++
    [tKey, tFind, tCheck, tLeast, tGrow, tSet, tBare].map show3 ++ [wordsEntry E, wordsEntry bare, wordsDerivation D].map toString)

/-! ## Workloads -/

structure Load where
  name : String
  asks : List (Tm [] .nat × Nat)

def loads (xs : List M28.Entry) : List Load :=
  let es := (xs.map fun x => (x.name, x.n, x.system)).eraseDupsBy (·.1 == ·.1)
  let q := fun (_, n, s) => query n s
  [⟨"each recorded value once", xs.map fun x => (query x.n x.system, x.value)⟩,
   ⟨"the same value 10 times", xs.flatMap fun x => List.replicate 10 (query x.n x.system, x.value)⟩,
   ⟨"0 to 20, one request after another", es.flatMap fun x => (List.range 21).map fun v => (q x, v)⟩,
   ⟨"0 to 20, all requests in turn", (List.range 21).flatMap fun v => es.map fun x => (q x, v)⟩]

def runDirect (asks : List (Tm [] .nat × Nat)) : Nat :=
  asks.foldl (fun n (e, v) => if (direct find .nil e v).isExcluded then n + 1 else n) 0

/-- Excluded, answered from an entry, and the most words that the cache had. -/
def runCache (cap limit : Nat) (asks : List (Tm [] .nat × Nat)) : Nat × Nat × Cache cap :=
  asks.foldl (fun (n, hits, c) (e, v) =>
    let hit := c.entries.any (Entry.answers (keyOf .nil e) v)
    let (a, c') := serve find limit c .nil e v
    (if a.isExcluded then n + 1 else n, if hit then hits + 1 else hits, c')) (0, 0, .empty cap)

/-- The same without the count of hits, for the time. -/
def runTimed (cap limit : Nat) (asks : List (Tm [] .nat × Nat)) : Nat :=
  (asks.foldl (fun (n, c) (e, v) =>
    let (a, c') := serve find limit c .nil e v
    (if a.isExcluded then n + 1 else n, c')) (0, Cache.empty cap)).1

def ms (f : Unit → Nat) : IO (Nat × Float) := do
  let (r, t) ← timed f
  return (r, t.toFloat / 1000)

def main : List String → IO Unit
  | ["parts", file] => do
    for x in ← entries file do IO.println (← parts x 50)
  | ["loads", file] => do
    for l in loads (← entries file) do
      let (n, t) ← ms fun _ => runDirect l.asks
      IO.println s!"{l.name}\t{l.asks.length}\tdirect\t-\t{n}\t0\t{t}\t0\t0"
      for (cap, limit) in [(1, 64), (16, 64), (256, 64), (2000, 64), (2000, 0)] do
        let (m, t) ← ms fun _ => runTimed cap limit l.asks
        let (m', hits, c) := runCache cap limit l.asks
        unless m = m' ∧ n ≤ m do throw (.userError s!"{l.name}: {n} and {m} excluded")
        IO.println s!"{l.name}\t{l.asks.length}\tcache {cap}\t{limit}\t{m}\t{hits}\t{t}\t{c.entries.length}\t{(c.entries.map wordsEntry).foldl (· + ·) 0}"
  | ["periods"] => do
    -- `x + m·u = m + 1`: a value is excluded unless it leaves the remainder 1 by m. One division has the period m.
    for m in ([2, 8, 32, 128, 512, 2048] : List Nat) do
      let s := [([1, (m : Int)], -((m : Int) + 1)), ([-1, -(m : Int)], (m : Int) + 1)]
      let e := query 2 s
      let K := keyOf .nil e
      let some D := find K 0 | throw (.userError s!"{m}: not found")
      let g := graphOf D
      let E := Entry.of .nil e g noLimit
      let bare := Entry.of .nil e g 0
      let some R := E.set | throw (.userError s!"{m}: no set")
      unless (List.range 50).all (fun v => R.has v == bare.covers v) do throw (.userError s!"{m}: differs")
      let tDirect ← cost 200 fun i => if (direct find .nil e (if i = noLimit then 1 else 0)).isExcluded then 2 else 0
      let tGrow ← cost 5 fun i => (reachWithin .nil e g (noLimit - i)).elim 0 (·.period)
      let tSet ← cost 200 fun i => if E.answers K (m * (i + 1)) then 2 else 0
      let tBare ← cost 200 fun i => if bare.answers K (m * (i + 1)) then 2 else 0
      IO.println s!"{m}\t{R.period}\t{R.spans.countP (· == .all)}\t{tDirect}\t{tGrow}\t{tSet}\t{tBare}\t{wordsEntry E}\t{wordsEntry bare}"
  | _ => throw (.userError "m32 parts FILE | m32 loads FILE | m32 periods")
