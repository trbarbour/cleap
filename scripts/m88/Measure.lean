import Cleap.Bridge.M46Allow
import Cleap.Bridge.M88Size

/-!
# The measurement of step M88 (doc/TASK-LEAN-AFTER-811.md, M88)

`m88 FILE LIMIT copied|shared` runs step M70's `chain` with at most LIMIT rows on all requests of FILE and carries each contradiction back to the original rows, both ways, the named one first. A line of the output: the
name, the reply, and for a case the columns of `heads`. `PROTOCOL.md` says what they are. The checks of the kernel's theorems are done again here on each case.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M53Mixed (Chain)
open Cleap.Bridge

namespace M88Measure

def integer (s : String) : Except String Int := (s.toInt?).elim (.error s!"not a number: {s}") .ok
def number (s : String) : Except String Nat := (s.toNat?).elim (.error s!"not a number: {s}") .ok

def readRow (s : String) : Except String Con := do
  let [cs, k] := s.splitOn ":" | throw s
  return ⟨0, ← (cs.splitOn ",").mapM integer, ← integer k⟩

structure Request where
  name : String
  unknowns : Nat
  rows : List Con

def readRequest (s : String) : Except String Request := do
  let [name, _, n, rows] := s.splitOn "\t" | throw s
  return ⟨name, ← number n, ← (rows.splitOn ";").mapM readRow⟩

def showSrc : Src → String
  | .row i => s!"r{i}"
  | .line i => s!"l{i}"
  | .unknown j => s!"u{j}"

def showLine (l : Line) : String :=
  let how := match l.how with
    | .sum ps => "+".intercalate (ps.map fun (p : Int × Src) => s!"{p.1}{showSrc p.2}")
    | .div d s => s!"/{d}{showSrc s}"
  s!"{how}={",".intercalate (l.says.1.map toString)}:{l.says.2}"

def showDerivation (D : Derivation) : String := ";".intercalate (D.lines.map showLine ++ [s!"!{showSrc D.last}"])

@[noinline] def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← force f
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)
where
  @[noinline] force {α : Type} (f : Unit → α) : IO α := pure (f ())

/-! ## Largest numbers -/

def largest (xs : List Nat) : Nat := xs.foldl max 0
def ofRow (r : Row) : Nat := max (largest (r.1.map Int.natAbs)) r.2.natAbs
def ofRows (rs : List Row) : Nat := largest (rs.map ofRow)
def ofLines (D : Derivation) : Nat := ofRows (D.lines.map (·.says))
def ofRules (D : Derivation) : Nat := largest (D.lines.map fun l => match l.how with
  | .sum ps => largest (ps.map (·.1.natAbs))
  | .div d _ => d)
def ofChain : {n m : Nat} → {rows out : List Row} → Chain n rows m out → Nat
  | _, _, rows, _, .done => ofRows rows
  | _, _, rows, _, .take _ _ _ _ rest => max (ofRows rows) (ofChain rest)

def digits (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

/-! ## The run -/

def reason {m : Nat} {rows : List Row} : M53Mixed.End m rows → String
  | .complete => "complete"
  | .residual .. => "residual"
  | .wide .. => "wide"
  | .absent .. => "absent"

/-- The finder's derivation, if it excludes. -/
def excluded (n : Nat) (gs : List Con) : Except String Derivation :=
  match (M46Allow.find { pivots := 1000 } n gs).1 with
  | .replied (.excluded D _) => .ok D
  | .replied (.point ..) => .error "point"
  | .replied (.stopped _) => .error "stopped"
  | .short .. => .error "short"

def ensure (ok : Bool) (what : String) : IO Unit := unless ok do throw (.userError what)

structure Side where
  lines : Nat
  number : Nat
  make : Nat
  verify : Nat
  text : String

def side (n : Nat) (gs : List Con) {m : Nat} {out : List Row} (c : Chain n (M70Before.pairs gs) m out) (D : Derivation) (share : Bool) : IO Side := do
  let (E, make) ← timed fun _ => M88Plan.translate share c D
  ensure (E.lines.length ≤ 1000000000) "lines"
  let (r, verify) ← timed fun _ => check n gs E
  ensure (r = none) "refused"
  let u := (M88Plan.named D).length
  let k := c.counts.length
  ensure (E.lines.length + 2 * u ≤ 2 * (2 ^ k * u) + D.lines.length) "by_depth"
  ensure (!share || E.lines.length ≤ 2 * c.counts.sum + D.lines.length) "by_rows"
  ensure (ofLines E ≤ max (ofChain c) (ofLines D)) "numbers"
  ensure (ofRules E ≤ max (largest c.magnitudes) (ofRules D)) "multipliers"
  ensure (ofChain c ≤ M88Size.grown (ofRows (M70Before.pairs gs)) c.magnitudes) "grown"
  return ⟨E.lines.length, digits (ofLines E), make, verify, showDerivation E⟩

def heads : List String := ["name", "reply", "links", "uses", "rows", "last", "direct", "copied", "shared", "digits0", "digitsChain", "digitsLast", "digitsNew", "grown", "find", "makeCopied",
  "checkCopied", "makeShared", "checkShared", "textCopied", "textShared"]

def one (r : Request) (limit : Nat) (sharedFirst : Bool) : IO String := do
  let n := r.unknowns
  let rows := M70Before.pairs r.rows
  ensure (r.rows.all fun g => g.cs.length = n) "length"
  let ((o, d), search) ← timed fun _ =>
    let o := M53Mixed.run limit n ((List.range n).drop 1) rows
    (o, excluded o.m (M29Range.consOf o.out))
  match d with
  | .error e => return s!"{r.name}\t{e}"
  | .ok D =>
    let k := o.chain.counts.length
    if k = 0 then return s!"{r.name}\tno link, {reason o.fin}"
    let a ← side n r.rows o.chain D sharedFirst
    let b ← side n r.rows o.chain D !sharedFirst
    let (copied, shared) := if sharedFirst then (b, a) else (a, b)
    let direct := match excluded n r.rows with
      | .ok D => toString D.lines.length
      | .error e => e
    let nums := [k, (M88Plan.named D).length, o.chain.counts.sum, D.lines.length]
    let more := [copied.lines, shared.lines, digits (ofRows rows), digits (ofChain o.chain), digits (ofLines D), max copied.number shared.number,
      digits (M88Size.grown (ofRows rows) o.chain.magnitudes), search, copied.make, copied.verify, shared.make, shared.verify]
    return "\t".intercalate ([r.name, "case"] ++ nums.map toString ++ [direct] ++ more.map toString ++ [copied.text, shared.text])

end M88Measure

open M88Measure in
def main (args : List String) : IO Unit := do
  let [file, limit, first] := args | throw (.userError "m88 FILE LIMIT copied|shared")
  let limit ← IO.ofExcept (number limit)
  let rs ← (← IO.FS.lines file).mapM fun s => IO.ofExcept (readRequest s)
  IO.println ("\t".intercalate heads)
  for r in rs do IO.println (← one r limit (first == "shared"))
