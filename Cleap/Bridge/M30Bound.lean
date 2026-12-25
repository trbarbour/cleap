import Cleap.Bridge.M23Round
import Cleap.Bridge.M26Answer

/-!
# Cleap.Bridge.M30Bound: a finder for derivations by bounds and rounding (step M30, an experiment)

doc/TASK-LEAN-AFTER-562.md M30; doc/reports/REPORT-M30.md. Step M23 has the derivations and their check. Its search eliminates the unknowns and
rounds what comes out. The finder here eliminates nothing. It works in rounds, on the guards and on the facts derived so far:

1. Is there a sum of facts that can't hold? Then the derivation is complete.
2. For each unknown, the least upper bound that a sum of facts gives, rounded down (`Tab.bound`).
3. Each fact divided by each number up to its largest coefficient, with every coefficient rounded down as well (`cuts`). That is a sum with `0 ≤ y`
   for some unknowns, and then an exact division, so step M23's format has it.

What isn't implied by one other fact is added to the facts, and the next round begins. The sums come from the simplex method on whole numbers.
**None of this is trusted, and nothing is proved about it**: the reply carries its evidence.

* `Reply n gs`: a derivation that step M23's check accepts, or numbers that satisfy the rows, each with the proof, or the reason why the finder
  stopped. **A stop says nothing about the rows** (`M30Tests`).
* `find`: the finder, for rows. `seek`, `seekValue`: for the guards of a request, and for one requested value.
* `seek_excl`, `seekValue_excl`, `seek_result`: what the replies say of the original term.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M30Bound

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round

/-! ## Replies -/

/-- **Why there is no answer.** None of these says anything about the rows. -/
inductive Stop where
  /-- A round found no new fact. -/
  | closed
  | rounds
  | pivots
  /-- As `closed`, but some facts were left out at the limit. -/
  | facts
  /-- What was put together isn't accepted: an error in this module. -/
  | refused (why : Option Refused)
  deriving DecidableEq, Repr

inductive Reply (n : Nat) (gs : List Con) where
  | excluded (D : Derivation) (ok : check n gs D = none)
  | point (y : List Nat) (length : y.length = n) (solves : Sol gs y)
  | stopped (why : Stop)

structure Limits where
  rounds : Nat := 8
  /-- Steps of the simplex method, in all rounds together. -/
  pivots : Nat := 1000
  /-- Guards and derived facts together. -/
  facts : Nat := 60

structure Work where
  /-- Rounds that were finished. -/
  rounds : Nat
  pivots : Nat
  facts : Nat
  deriving DecidableEq, Repr

/-! ## The simplex method on whole numbers -/

/-- `den · owner + Σ entries · columns = const`, where a fact stands for its slack, `-(Σ c · y + k)`. -/
structure Eqn where
  owner : Src
  entries : List Int
  const : Int

/-- The equations share the unknowns and slacks that are zero at the present corner, and one positive denominator. -/
structure Tab where
  den : Int
  columns : List Src
  eqns : List Eqn

/-- An order, so that the method can't run in a circle (Bland's rule). -/
def Src.key : Src → Nat × Nat
  | .unknown j => (0, j)
  | .row i => (1, i)
  | .line i => (2, i)

def Src.before (s t : Src) : Bool :=
  let (a, i) := Src.key s; let (b, j) := Src.key t
  a < b || (a == b && i < j)

def start (n : Nat) (facts : List (Src × Row)) : Tab :=
  ⟨1, (List.range n).map Src.unknown, facts.map fun (s, r) => ⟨s, r.1, -r.2⟩⟩

/-- The column `q` and the owner of the equation `p` change places. -/
def Tab.pivot (t : Tab) (p : Eqn) (q : Nat) : Tab :=
  let a := p.entries.getD q 0
  let enters := t.columns.getD q p.owner
  let sign : Int := if a < 0 then -1 else 1
  let eqns := t.eqns.map fun r =>
    if r.owner = p.owner then ⟨enters, (p.entries.set q t.den).map (sign * ·), sign * p.const⟩ else
    let b := r.entries.getD q 0
    let entries := (r.entries.zipWith (fun x y => (x * a - b * y) / t.den) p.entries).set q (-b)
    ⟨r.owner, entries.map (sign * ·), sign * ((r.const * a - b * p.const) / t.den)⟩
  ⟨sign * a, t.columns.set q p.owner, eqns⟩

/-- The first column in the order whose entry satisfies `ok`. -/
def Tab.enters (t : Tab) (p : Eqn) (ok : Int → Bool) : Option Nat :=
  let found := (t.columns.zip p.entries).zipIdx.foldl (init := (none : Option (Src × Nat))) fun best ((s, x), q) =>
    if !ok x then best else match best with
    | some (s', _) => if Src.before s s' then some (s, q) else best
    | none => some (s, q)
  found.map (·.2)

/-- The corner, if its numbers are whole. -/
def Tab.corner (t : Tab) (n : Nat) : Option (List Nat) :=
  (List.range n).mapM fun j => match t.eqns.find? (·.owner == .unknown j) with
    | some r => if r.const % t.den = 0 then some (r.const / t.den).toNat else none
    | none => some 0

/-- An equation as a sum of facts, which says that the owner's part is at most the constant. -/
def Tab.parts (t : Tab) (r : Eqn) : List (Int × Src) :=
  (r.entries.zip t.columns).filter (·.1 ≠ 0)

inductive Corner where
  /-- An equation that no numbers of 0 or more satisfy. -/
  | clash (t : Tab) (r : Eqn)
  | reached (t : Tab)
  | spent

/-- To a corner that satisfies all facts, in fractions. With it, the steps that are left. -/
def Tab.settle : Nat → Tab → Corner × Nat
  | fuel, t =>
    let bad := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
      if 0 ≤ r.const then best else match best with
      | some b => if Src.before r.owner b.owner then some r else best
      | none => some r
    match bad with
    | none => (.reached t, fuel)
    | some r => match t.enters r (· < 0) with
      | none => (.clash t r, fuel)
      | some q => match fuel with
        | 0 => (.spent, 0)
        | fuel + 1 => (t.pivot r q).settle fuel

inductive Best where
  | bounded (t : Tab) (r : Eqn)
  | unbounded (t : Tab)
  | spent

/-- From a corner to one where the unknown `j` is largest. The equation that has it there gives its bound. -/
def Tab.bound (j : Nat) : Nat → Tab → Best × Nat
  | fuel, t =>
    let owned : Option Eqn := t.eqns.find? (·.owner == .unknown j)
    let enters : Option Nat := match owned with
      | some r => t.enters r (· < 0)
      | none => t.columns.findIdx? (· == Src.unknown j)
    match enters, owned with
    | none, some r => (.bounded t r, fuel)
    | none, none => (.unbounded t, fuel)
    | some q, _ =>
      let leaves := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
        let x := r.entries.getD q 0
        if x ≤ 0 then best else match best with
        | none => some r
        | some b =>
          let y := b.entries.getD q 0
          if r.const * y < b.const * x || (r.const * y == b.const * x && Src.before r.owner b.owner) then some r else best
      match leaves, fuel with
      | none, _ => (.unbounded t, fuel)
      | some _, 0 => (.spent, 0)
      | some p, fuel + 1 => (t.pivot p q).bound j fuel

/-! ## Facts -/

/-- The derivation so far, and the facts that the next round uses: the guards, and the lines worth keeping. -/
structure State where
  lines : List Line
  facts : List (Src × Row)
  /-- Whether a fact was left out at the limit. -/
  full : Bool

/-- `r` follows from `t` alone, for numbers of 0 or more. -/
def implied (r t : Row) : Bool := r.2 ≤ t.2 && (r.1.zip t.1).all fun (a, b) => a ≤ b

/-- One more line, where the rule gives a row. The row is worked out as step M23's check does it. -/
def push (n : Nat) (gs : List Con) (lines : List Line) (how : Rule) : Option (List Line × Src × Row) :=
  match derive n (M23Round.find n gs lines lines.length) how with
  | .ok r => some (lines ++ [⟨how, r⟩], .line lines.length, r)
  | .error _ => none

/-- A sum with smaller multipliers, if they have a common divisor. -/
def lowest (parts : List (Int × Src)) : List (Int × Src) :=
  let g : Nat := parts.foldl (fun g p => g.gcd p.1.natAbs) 0
  if g ≤ 1 then parts else parts.map fun (m, s) => (m / g, s)

/-- The sum, divided by `divisor` of its row, as a new fact, unless one fact that is there implies it. -/
def State.add (n : Nat) (gs : List Con) (limit : Nat) (st : State) (parts : List (Int × Src)) (divisor : Row → Nat) : State :=
  let summed := match parts with
    | [(1, s)] => match M23Round.find n gs st.lines st.lines.length s with
      | .ok r => some (st.lines, s, r)
      | .error _ => none
    | _ => push n gs st.lines (.sum parts)
  let fact := summed.bind fun (lines, s, r) => if divisor r ≤ 1 then some (lines, s, r) else push n gs lines (.div (divisor r) s)
  match fact with
  | none => st
  | some (lines, s, r) =>
    if st.facts.any (implied r ·.2) then st
    else if limit ≤ st.facts.length then { st with full := true }
    else { st with lines, facts := st.facts ++ [(s, r)] }

/-- Every fact divided by each number from 2 to its largest coefficient. The remainders go first, as multiples of `0 ≤ y`. -/
def cuts (facts : List (Src × Row)) : List (List (Int × Src) × Nat) :=
  facts.flatMap fun (s, r) =>
    (List.range ((r.1.foldl (fun m c => max m c.natAbs) 0) - 1)).map fun i =>
      ((1, s) :: (r.1.zipIdx.filterMap fun (c, j) => if c % ((i + 2 : Nat) : Int) = 0 then none else some (c % ((i + 2 : Nat) : Int), .unknown j)), i + 2)

/-! ## The derivation -/

/-- The lines that a source names. -/
def named : Src → List Nat
  | .line i => [i]
  | _ => []

def Rule.named : Rule → List Nat
  | .sum ps => ps.flatMap (M30Bound.named ·.2)
  | .div _ s => M30Bound.named s

/-- Only the lines that the last one needs, with their new numbers. -/
def pruned (D : Derivation) : Derivation :=
  let used := D.lines.zipIdx.foldr (init := named D.last) fun (l, i) used => if used.contains i then M30Bound.Rule.named l.how ++ used else used
  let kept := D.lines.zipIdx.filter (used.contains ·.2)
  let src : Src → Src
    | .line i => .line ((kept.findIdx? (·.2 = i)).getD 0)
    | s => s
  let rule : Rule → Rule
    | .sum ps => .sum (ps.map fun (m, s) => (m, src s))
    | .div d s => .div d (src s)
  ⟨kept.map fun (l, _) => { l with how := rule l.how }, src D.last⟩

variable {n : Nat} {gs : List Con}

/-- **The only way to an exclusion**: step M23's check accepts the derivation. -/
def accept (n : Nat) (gs : List Con) (D : Derivation) : Reply n gs :=
  match h : check n gs D with
  | none => .excluded D h
  | some why => .stopped (.refused (some why))

/-- **The only way to a point**: it satisfies the rows. -/
def tryPoint (n : Nat) (gs : List Con) (y : List Nat) : Option (Reply n gs) :=
  if h : y.length = n ∧ gs.all (·.holds y) = true then some (.point y h.1 (List.all_eq_true.mp h.2)) else none

/-- The bounds of the unknowns `js`, one after another, or a point on the way. -/
def bounds (n : Nat) (gs : List Con) (limit : Nat) : List Nat → Nat → Tab → State → (Reply n gs ⊕ State) × Nat
  | [], fuel, _, st => (.inr st, fuel)
  | j :: js, fuel, t, st =>
    let next := fun (t : Tab) (st : State) (fuel : Nat) => match (t.corner n).bind (tryPoint n gs) with
      | some r => (.inl r, fuel)
      | none => bounds n gs limit js fuel t st
    match t.bound j fuel with
    | (.spent, fuel) => (.inl (.stopped .pivots), fuel)
    | (.unbounded t, fuel) => next t st fuel
    | (.bounded t r, fuel) => next t (st.add n gs limit (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat) fuel

/-- The rounds. With the reply, the number of rounds and steps that are left, and of facts. -/
def rounds (n : Nat) (gs : List Con) (limit : Nat) : Nat → Nat → State → Reply n gs × Nat × Nat × Nat
  | 0, fuel, st => (.stopped .rounds, 0, fuel, st.facts.length)
  | k + 1, fuel, st =>
    match (start n st.facts).settle fuel with
    | (.spent, fuel) => (.stopped .pivots, k + 1, fuel, st.facts.length)
    | (.clash t r, fuel) =>
      let reply := match push n gs st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
        | some (lines, s, _) => accept n gs (pruned ⟨lines, s⟩)
        | none => .stopped (.refused none)
      (reply, k + 1, fuel, st.facts.length)
    | (.reached t, fuel) => match (t.corner n).bind (tryPoint n gs) with
      | some r => (r, k + 1, fuel, st.facts.length)
      | none => match bounds n gs limit (List.range n) fuel t st with
        | (.inl r, fuel) => (r, k + 1, fuel, st.facts.length)
        | (.inr st', fuel) =>
          let st' := (cuts st.facts).foldl (fun st (parts, d) => st.add n gs limit parts fun _ => d) st'
          if st'.facts.length = st.facts.length then (.stopped (if st'.full then .facts else .closed), k + 1, fuel, st.facts.length)
          else rounds n gs limit k fuel st'

/-- **The finder**, for `n` unknowns and the rows `gs`. -/
def find (lim : Limits) (n : Nat) (gs : List Con) : Reply n gs × Work :=
  let (r, k, fuel, facts) := rounds n gs lim.facts lim.rounds lim.pivots ⟨[], gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k)), false⟩
  (r, ⟨lim.rounds - k, lim.pivots - fuel, facts⟩)

/-! ## What a reply says -/

/-- Whether the rows were found to have no solution. -/
def Reply.excludes : Reply n gs → Bool
  | .excluded .. => true
  | _ => false

def Reply.solves : Reply n gs → Bool
  | .point .. => true
  | _ => false

theorem Reply.unsolvable {r : Reply n gs} (h : r.excludes = true) (y : List Nat) : ¬ Sol gs y := by
  cases r with
  | excluded D ok => exact check_sound ok
  | point | stopped => cases h

theorem Reply.solvable {r : Reply n gs} (h : r.solves = true) : ∃ y : List Nat, y.length = n ∧ Sol gs y := by
  cases r with
  | point y hl hy => exact ⟨y, hl, hy⟩
  | excluded | stopped => cases h

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {lim : Limits}

/-- The finder on the guards of a request, for any value. -/
def seek (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) : Reply (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 × Work := find lim _ _

/-- The finder on the rows of one requested value. -/
def seekValue (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Reply (valueSystem ρ e v).1 (valueSystem ρ e v).2 × Work := find lim _ _

/-- **An exclusion is one of the original term**: it has no total value. -/
theorem seek_excl (h : (seek lim ρ e).1.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  Reply.unsolvable h y hy

theorem seekValue_excl (h : (seekValue lim ρ e v).1.excludes = true) (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨y, _, hy⟩ := valueSystem_sol hv hd
  Reply.unsolvable h y hy

/-- **A point is a result**, in the grammar of step M26. Outside it the rows can leave out what the term needs. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek lim ρ e).1.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Reply.solvable h)

end Request

end Cleap.Bridge.M30Bound
