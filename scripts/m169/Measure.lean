import Cleap.Bridge.M169Rescue

/-!
# The measurement of step M169 (doc/TASK-LEAN-AFTER-1258.md, M169)

`m169 FILE LIMIT TIMES` answers each stream of FILE in all ways of `PROTOCOL.md`, and prints a line for each stream and rate. `m169 trace FILE LIMIT` prints what happens at each moment.
`m169 hold FILE WAY 0|1 COPIES EDITS` keeps the states of all streams after so many edits and prints how much the process grew.
With `all` before that, step M53 takes out the first unknown too. `m169 orders FILE LIMIT TIMES` compares both orders.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (check Rule Derivation)
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range (consOf)
open Cleap.Bridge.M53Mixed (run)
open Cleap.Bridge.M125Lazy (Edit Asked)
open Cleap.Bridge.M114Keep (Good)
open Cleap.Bridge.M142Edits (Keep)
open Cleap.Bridge.M160Replay (Wide EditWide Wide.on)
open Cleap.Bridge

namespace M169Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Row := do
  let [cs, k] := s.splitOn ":" | throw s
  return (← (cs.splitOn ",").mapM integer, ← integer k)

structure Stream where
  name : String
  unknowns : Nat
  /-- The unknowns that step M53 takes out, in this order. -/
  order : List Nat
  start : List Row
  edits : List (String × { e : Edit // EditWide unknowns e })
  wide : Wide unknowns start

def readEdit (s : String) : Except String (String × Edit) := do
  match s.splitOn "@" with
  | [kind, "add", r] => return (kind, .add (← readRow r))
  | [kind, "drop", i] => return (kind, .drop (← number i))
  | [kind, "put", i, r] => return (kind, .put (← number i) (← readRow r))
  | _ => throw s

/-- Steps M125 to M160 take out all unknowns but the first. With `all` that one is taken out too, at the end. -/
def orderOf (all : Bool) (n : Nat) : List Nat := List.range' 1 (n - 1) ++ if all then [0] else []

def readStream (all : Bool) (s : String) : Except String Stream := do
  let name :: n :: start :: edits := s.splitOn "\t" | throw s
  let n ← number n
  let start ← (start.splitOn ";").mapM readRow
  let edits ← edits.mapM fun e => do
    let (kind, e) ← readEdit e
    if h : EditWide n e then pure (kind, (⟨e, h⟩ : { e : Edit // EditWide n e })) else throw s!"{name}: an edit with a wrong number of unknowns"
  if h : Wide n start then return ⟨name, n, orderOf all n, start, edits, h⟩ else throw s!"{name}: a row with a wrong number of unknowns"

/-- **A way to go through edits.** The states are its own, but the type of a derivation is the same for all: step M23's check accepts it for the rows of the moment. Each row is about the `n` unknowns. That is
checked once, when a stream is read. -/
structure Way where
  name : String
  State : (limit n : Nat) → (order : List Nat) → (rows : List Row) → Type
  start : (wanted : Bool) → (limit n : Nat) → (order : List Nat) → (rows : List Row) → Wide n rows → State limit n order rows × Option (Good n rows)
  turn : {limit n : Nat} → {order : List Nat} → {rows : List Row} → (wanted : Bool) → (e : Edit) → Wide n rows → Wide n (e.on rows) → State limit n order rows → State limit n order (e.on rows) × Option (Good n (e.on rows))
  gone : {limit n : Nat} → {order : List Nat} → {rows : List Row} → State limit n order rows → Bool
  /-- What is known: nothing (`.`), a contradiction (`b`), an outcome (`o`), names (`n`), a derivation (`h`), or both (`2`). -/
  known : {limit n : Nat} → {order : List Nat} → {rows : List Row} → State limit n order rows → String
  /-- What is done for the reply without a derivation: nothing (`k`), a run on all rows (`r`), old evidence tried again with success instead of that run (`s`) or after it (`t`). -/
  runs : {limit n : Nat} → {order : List Nat} → {rows : List Row} → (e : Edit) → Wide n rows → Wide n (e.on rows) → State limit n order rows → String
  /-- The old rows that are kept, with their places: the support. Those of the names if there are names, else those of the derivation. -/
  support : {limit n : Nat} → {order : List Nat} → {rows : List Row} → State limit n order rows → List (Nat × Row)

/-- Step M142's ways. -/
def old (name : String) (keep : Keep) : Way where
  name
  State := M142Edits.State
  start w l n o rs _ := M142Edits.start keep w l n o rs
  turn w e _ _ := M142Edits.turn keep w e
  gone := M142Edits.State.gone
  known
    | .quiet _ => "."
    | .bare _ => "b"
    | .known (.names _) => "n"
    | .known (.how _) => "h"
    | .known (.both ..) => "2"
  runs e _ _ st := match st with
    | .known k => if (k.turn e).isNone then "r" else "k"
    | _ => "r"
  support
    | .known (.names a) | .known (.both a _) => a.needed
    | .known (.how s) => (M151Names.names s).needed
    | _ => []

/-- Step M151's. -/
def newer (name : String) (way : M151Names.Way) : Way where
  name
  State := M151Names.State
  start w l n o rs _ := M151Names.start way w l n o rs
  turn w e _ _ := M151Names.turn way w e
  gone := M151Names.State.gone
  known
    | .quiet _ => "."
    | .known (.outcome _) => "o"
    | .known (.names _) => "n"
    | .known (.both ..) => "2"
  runs e _ _ st := match st with
    | .known k => if (k.turn e).isNone then "r" else "k"
    | _ => "r"
  support
    | .known (.names a) | .known (.both a _) => a.needed
    | _ => []

/-- Step M160's. -/
def new (name : String) (way : M160Replay.Way) : Way where
  name
  State := M160Replay.State
  start := M160Replay.start way
  turn w e _ := M160Replay.turn way w e
  gone := M160Replay.State.gone
  known
    | .quiet _ => "."
    | .names _ => "n"
    | .proof _ => "h"
  runs e _ hw st := if (st.turn e hw).isNone then "r" else "k"
  support
    | .quiet _ => []
    | .names a => a.needed
    | .proof p => p.needed

/-- Those of this step: step M160's `kept`, where old evidence is tried again. -/
def rescuing (name : String) (when_ : M169Rescue.When) : Way :=
  { new name .kept with
    turn := M169Rescue.turn when_
    runs := fun e hw hw' st =>
      if (st.turn e hw').isSome then "k"
      else if (M169Rescue.rescue st hw e hw').isNone then "r"
      else match when_ with
        | .never => "r"
        | .before => "s"
        | .after => if (M169Rescue.turn .never false e hw hw' st).1.gone then "r" else "t" }

/-- No memory: a run at each moment, with step M160's derivation. -/
def oneShot : Way where
  name := "once"
  State := M169Rescue.Once
  start := M169Rescue.once
  turn w _ _ hw _ := M169Rescue.once w _ _ _ _ hw
  gone b := b.1
  known b := if b.1 then "b" else "."
  runs _ _ _ _ := "r"
  support _ := []

def ways : Array Way :=
  #[old "fresh" .fresh, old "names" .names, old "how" .how, old "both" .both, newer "regain" ⟨false, false⟩, newer "shared" ⟨false, true⟩, newer "late" ⟨true, false⟩,
    new "kept" .kept, new "rebuilt" .rebuilt, oneShot, rescuing "early" .before, rescuing "spare" .after]

/-- Someone asks at one moment in so many, 0 for never. The start is moment 0. -/
def rates : List (String × Nat) := [("0", 0), ("10", 10), ("100", 1)]

/-- The number of the stream moves the moments, so that all moments are asked for about equally often. -/
def asks (every j i : Nat) : Bool := every != 0 && (j + i) % every == 0

variable {limit n : Nat} {order : List Nat} {rows : List Row}

/-- **What the one who asks does with a derivation**: step M23's check, on the rows of the moment. -/
def replays (d : Option (Good n rows)) : Nat := match d with
  | some g => if check n (consOf rows) g.1 = none then 1 else 0
  | none => 0

/-- The replies of a stream, folded into a number, so that nothing is left out. -/
def go (w : Way) (every j : Nat) : List (String × { e : Edit // EditWide n e }) → Nat → {rows : List Row} → Wide n rows → w.State limit n order rows → Nat → Nat
  | [], _, _, _, _, sum => sum
  | (_, e) :: es, i, _, hw, st, sum =>
    let hw' := hw.on e.2
    let (st, d) := w.turn (asks every j i) e.1 hw hw' st
    go w every j es (i + 1) hw' st (sum + (w.gone st).toNat + replays d)

def whole (w : Way) (every limit j : Nat) (s : Stream) : Nat :=
  let (st, d) := w.start (asks every j 0) limit s.unknowns s.order s.start s.wide
  go w every j s.edits 1 s.wide st ((w.gone st).toNat + replays d)

@[noinline] def force {α : Type} (f : Unit → α) : IO α := pure (f ())

def timed {α : Type} (f : Unit → α) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let _ ← force f
  return (← IO.monoNanosNow) - t0

def counted {α : Type} (f : Unit → α) : IO Nat := do
  let t0 ← IO.getNumHeartbeats
  let _ ← force f
  return (← IO.getNumHeartbeats) - t0

def median (xs : List Nat) : Nat := (xs.toArray.qsort (· < ·))[xs.length / 2]?.getD 0

/-- A line for each rate. In each place there is a way, and whether the first unknown is taken out too; `none` leaves the order as it was read. -/
def measure (cases : Array (Way × Option Bool)) (limit times j : Nat) (s : Stream) : IO Unit := do
  let ordered (all : Option Bool) : Stream := all.elim s fun all => { s with order := orderOf all s.unknowns }
  for (rate, every) in rates do
    let mut ts : Array (List Nat) := cases.map fun _ => []
    for turn in List.range times do
      for k in List.range cases.size do
        let at_ := (k + turn) % cases.size
        if h : at_ < cases.size then
          let t ← timed fun _ => whole cases[at_].1 every limit j (ordered cases[at_].2)
          ts := ts.modify at_ (t :: ·)
    let objects ← cases.toList.mapM fun (w, all) => counted fun _ => whole w every limit j (ordered all)
    IO.println ("\t".intercalate ([s.name, rate] ++ ts.toList.map (toString ∘ median) ++ objects.map toString))

/-- Both orders in one run: the ways that `orders` compares. -/
def both : Array (Way × Option Bool) := [false, true].toArray.flatMap fun all => (ways.filter fun w => ["fresh", "shared", "kept", "spare"].contains w.name).map (·, some all)

/-! ## What happens -/

/-- The reply to the one who asks: nobody asks, there is no contradiction, a derivation, or none although there is a contradiction. -/
def answer (asked gone : Bool) (d : Option (Good n rows)) : IO String := do
  unless asked do
    if d.isSome then throw (.userError "a derivation that nobody asked for")
    return "-"
  match gone, d with
  | false, none => return "."
  | false, some _ => throw (.userError "a derivation without a contradiction")
  | true, none => return "x"
  | true, some g => if check n (consOf rows) g.1 = none then return s!"p{g.1.lines.length}" else throw (.userError "a derivation is refused")

def size (c : Int) : Nat := if c = 0 then 0 else Nat.log2 c.natAbs + 1

/-- The bits of the largest number in rows. -/
def bits (rs : List Row) : Nat := rs.foldl (fun m r => r.1.foldl (fun m c => max m (size c)) (max m (size r.2))) 0

/-- The bits of the largest factor or divisor. -/
def operands : Rule → Nat
  | .sum ps => ps.foldl (fun m p => max m (size p.1)) 0
  | .div d _ => size d

/-- The largest number of a derivation, in bits, with its factors and its divisors. -/
def largest (D : Derivation) : Nat := D.lines.foldl (fun m l => max m (max (operands l.how) (bits [l.says]))) 0

/-- **A line for each stream, rate and way.** For each moment: what is known, what was done for it (`Way.runs`), the answer, the number of rows in the support, and for a derivation its
largest number in bits. Then the classes of the edits. -/
def trace (limit j : Nat) (s : Stream) : IO Unit := do
  for (rate, every) in rates do
    for w in ways do
      let one {limit n : Nat} {order : List Nat} {rows : List Row} (ran : String) (asked : Bool) (st : w.State limit n order rows) (d : Option (Good n rows)) : IO String := do
        return s!"{w.known st}{ran}{← answer asked (w.gone st) d}/{(w.support st).length}/{(d.map fun g => largest g.1).getD 0}"
      let rec loop {limit n : Nat} {order : List Nat} {rows : List Row} (es : List (String × { e : Edit // EditWide n e })) (i : Nat) (hw : Wide n rows) (st : w.State limit n order rows)
          (out : List String) : IO (List String) := do
        match es with
        | [] => return out.reverse
        | (_, e) :: es =>
          let hw' := hw.on e.2
          let ran := w.runs e.1 hw hw' st
          let (st, d) := w.turn (asks every j i) e.1 hw hw' st
          loop es (i + 1) hw' st ((← one ran (asks every j i) st d) :: out)
      let (st, d) := w.start (asks every j 0) limit s.unknowns s.order s.start s.wide
      let out ← loop s.edits 1 s.wide st [← one "r" (asks every j 0) st d]
      IO.println ("\t".intercalate [s.name, rate, w.name, " ".intercalate out, " ".intercalate (s.edits.map (·.1))])

/-! ## Memory -/

structure Held (way : Way) where
  {limit n : Nat}
  {order : List Nat}
  {rows : List Row}
  st : way.State limit n order rows

def resident : IO Nat := do
  let text ← IO.FS.readFile "/proc/self/statm"
  let some pages := (text.splitOn " ")[1]?.bind (·.toNat?) | throw (.userError "statm")
  return pages * 4096

/-- The state after these edits, where someone asks at each moment or nobody does. -/
def after (w : Way) (asked : Bool) : List (String × { e : Edit // EditWide n e }) → {rows : List Row} → Wide n rows → w.State limit n order rows → Held w
  | [], _, _, st => ⟨st⟩
  | (_, e) :: es, _, hw, st => after w asked es (hw.on e.2) (w.turn asked e.1 hw (hw.on e.2) st).1

/-- `WAY` is one of `ways`, or `nothing` to do the same as `shared` and keep nothing. -/
def hold (streams : Array Stream) (way : String) (asked : Bool) (copies edits : Nat) : IO Unit := do
  let some w := ways.find? (·.name == if way == "nothing" then "shared" else way) | throw (.userError s!"no way: {way}")
  let before ← resident
  let mut held : Array (Held w) := #[]
  let mut gone := 0
  for _ in List.range copies do
    for s in streams do
      let h ← force fun _ => after w asked (s.edits.take edits) s.wide (w.start asked 200 s.unknowns s.order s.start s.wide).1
      if w.gone h.st then
        gone := gone + 1
        if way != "nothing" then held := held.push h
  let after ← resident
  IO.println s!"{way}\t{if asked then 1 else 0}\t{edits}\t{gone}\t{after - before}\t{held.size}"

/-- **Where a new run stops**, at each moment of a stream: `!` for a contradiction, `c` if all unknowns of the order are out and nothing shows, `r` beside a condition on remainders, `w` over the limit of rows. -/
def ends (limit : Nat) (s : Stream) : IO Unit := do
  let letter := fun (rows : List Row) =>
    let o := run limit s.unknowns s.order rows
    if M125Lazy.shows o then "!" else match o.fin with
      | .complete => "c"
      | .residual .. => "r"
      | .wide .. => "w"
      | .absent _ => "a"
  let moments := s.edits.foldl (fun (rows, said) e => (e.2.1.on rows, said ++ letter (e.2.1.on rows))) (s.start, letter s.start)
  IO.println s!"{s.name}\t{moments.2}"

def main (args : List String) : IO Unit := do
  let (all, args) := match args with
    | "all" :: rest => (true, rest)
    | _ => (false, args)
  let streams := fun (file : String) => do (← IO.FS.lines file).mapM fun t => IO.ofExcept (readStream all t)
  let numeral := fun (s : String) => IO.ofExcept (number s)
  match args with
  | ["trace", file, limit] => for (s, j) in (← streams file).zipIdx do trace (← numeral limit) j s
  | ["ends", file, limit] => for s in ← streams file do ends (← numeral limit) s
  | ["hold", file, way, asked, copies, edits] => hold (← streams file) way (asked == "1") (← numeral copies) (← numeral edits)
  | ["orders", file, limit, times] => for (s, j) in (← streams file).zipIdx do measure both (← numeral limit) (← numeral times) j s
  | [file, limit, times] => for (s, j) in (← streams file).zipIdx do measure (ways.map (·, none)) (← numeral limit) (← numeral times) j s
  | _ => throw (.userError "m169 [all] FILE LIMIT TIMES | m169 orders FILE LIMIT TIMES | m169 [all] trace FILE LIMIT | m169 [all] ends FILE LIMIT | m169 hold FILE WAY 0|1 COPIES EDITS")

end M169Measure

def main := M169Measure.main
