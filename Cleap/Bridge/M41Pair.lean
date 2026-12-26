import Cleap.Bridge.M30Bound

/-!
# Cleap.Bridge.M41Pair: a finder that also rounds sums of two unknowns (step M41, an experiment)

doc/TASK-LEAN-AFTER-625.md M41; doc/reports/REPORT-M41.md. Step M30's finder rounds the upper bound of each single unknown. It stops where only a bound on
a sum such as `a + b` can be rounded with profit (step M34, P2). The finder here asks step M30 first. If that stops, it goes through the same rounds again,
and in each it also asks for the most that `y + z`, `y - z`, `z - y` and `-y - z` can be, for each two unknowns, and `-y` for each one. A bound in fractions is
rounded to a whole one.

**The evidence stays step M23's**: a list of sums and exact divisions, which `M23Round.check` works out again. **Nothing here is trusted**, and no rule,
table or command reads this module.

* `directions`: what is bounded. For `n` unknowns these are `2 * n * (n - 1)` sums and `n` lower bounds, in each round.
* `objective`: one more equation in the table of the simplex method, for the sum. It uses the place `n`, which no unknown has, and so step M30's `Tab.bound` can
  be used as it is.
* `find`, `seek`, `seekValue`: the finder. **It keeps every answer of step M30** (`find_keeps`), with the same evidence.
* `seek_excl`, `seekValue_excl`, `seek_result`: what the replies say of the original term.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M41Pair

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound

structure Limits where
  /-- For step M30's finder, and again for the rounds here. -/
  rounds : Nat := 8
  /-- Steps of the simplex method, for both together. -/
  pivots : Nat := 2000
  /-- Guards and derived facts together. -/
  facts : Nat := 60
  /-- Whether sums and differences of two unknowns are bounded. -/
  pairs : Bool := true
  /-- Whether each unknown is bounded from below as well. -/
  lower : Bool := true

/-! ## What is bounded -/

/-- A sum of unknowns with coefficients. -/
abbrev Direction := List (Int × Nat)

/-- The four sums of two unknowns. -/
def signs (j i : Nat) : List Direction := [[(1, j), (1, i)], [(1, j), (-1, i)], [(-1, j), (1, i)], [(-1, j), (-1, i)]]

def directions (lim : Limits) (n : Nat) : List Direction :=
  (if lim.lower then (List.range n).map fun j => [(-1, j)] else []) ++
  (if lim.pairs then (List.range n).flatMap fun i => (List.range i).flatMap fun j => signs j i else [])

/-- The sum as an equation in the table, at the present corner. Its owner is the place `n`, after all unknowns. -/
def objective (n : Nat) (t : Tab) (dir : Direction) : Eqn :=
  dir.foldl (init := ⟨.unknown n, t.columns.map fun _ => 0, 0⟩) fun z (c, j) => match t.eqns.find? (·.owner == .unknown j) with
    | some r => ⟨z.owner, z.entries.zipWith (fun x y => x + c * y) r.entries, z.const + c * r.const⟩
    | none => ⟨z.owner, z.entries.zipWith (fun x s => if s == Src.unknown j then x - c * t.den else x) t.columns, z.const⟩

/-- The largest number that divides every coefficient. -/
def common (r : Row) : Nat := r.1.foldl (fun g c => g.gcd c.natAbs) 0

/-! ## The finder -/

/-- The bounds of the sums, one after another, or a point on the way. Each becomes a fact, divided by what its coefficients have in common. -/
def sums (n : Nat) (gs : List Con) (limit : Nat) : List Direction → Nat → Tab → State → (Reply n gs ⊕ State) × Nat
  | [], fuel, _, st => (.inr st, fuel)
  | dir :: dirs, fuel, t, st =>
    let next := fun (t : Tab) (st : State) (fuel : Nat) =>
      let t := { t with eqns := t.eqns.filter (·.owner != .unknown n) }
      match (t.corner n).bind (tryPoint n gs) with
      | some r => (.inl r, fuel)
      | none => sums n gs limit dirs fuel t st
    match ({ t with eqns := t.eqns ++ [objective n t dir] } : Tab).bound n fuel with
    | (.spent, fuel) => (.inl (.stopped .pivots), fuel)
    | (.unbounded t, fuel) => next t st fuel
    | (.bounded t r, fuel) => next t (st.add n gs limit (lowest (t.parts r)) common) fuel

/-- Step M30's rounds with the sums in each. With the reply, the number of rounds and steps that are left, and of facts. -/
def rounds (lim : Limits) (n : Nat) (gs : List Con) : Nat → Nat → State → Reply n gs × Nat × Nat × Nat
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
      | none => match bounds n gs lim.facts (List.range n) fuel t st with
        | (.inl r, fuel) => (r, k + 1, fuel, st.facts.length)
        | (.inr st', fuel) => match sums n gs lim.facts (directions lim n) fuel t st' with
          | (.inl r, fuel) => (r, k + 1, fuel, st.facts.length)
          | (.inr st', fuel) =>
            let st' := (cuts st.facts).foldl (fun st (parts, d) => st.add n gs lim.facts parts fun _ => d) st'
            if st'.facts.length = st.facts.length then (.stopped (if st'.full then .facts else .closed), k + 1, fuel, st.facts.length)
            else rounds lim n gs k fuel st'

/-- **The finder**, for `n` unknowns and the rows `gs`: step M30's, and the rounds with sums where that stops. -/
def find (lim : Limits) (n : Nat) (gs : List Con) : Reply n gs × Work :=
  match M30Bound.find { rounds := lim.rounds, pivots := lim.pivots, facts := lim.facts } n gs with
  | (.stopped _, w) =>
    let (r, k, fuel, facts) := rounds lim n gs lim.rounds (lim.pivots - w.pivots) ⟨[], gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k)), false⟩
    (r, ⟨w.rounds + (lim.rounds - k), lim.pivots - fuel, facts⟩)
  | r => r

/-- **Step M30's answers stay**, with their evidence and their work. -/
theorem find_keeps {lim : Limits} {n : Nat} {gs : List Con}
    (h : (M30Bound.find { rounds := lim.rounds, pivots := lim.pivots, facts := lim.facts } n gs).1.excludes = true ∨
      (M30Bound.find { rounds := lim.rounds, pivots := lim.pivots, facts := lim.facts } n gs).1.solves = true) :
    find lim n gs = M30Bound.find { rounds := lim.rounds, pivots := lim.pivots, facts := lim.facts } n gs := by
  unfold find
  generalize M30Bound.find _ n gs = r at h ⊢
  obtain ⟨r, w⟩ := r
  cases r with
  | excluded | point => rfl
  | stopped => cases h with | inl h => cases h | inr h => cases h

/-! ## What a reply says -/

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

/-- **A request with a result is never excluded**, whatever the rounding here does. -/
theorem seek_of_derives (hv : Total v) (hd : Derives ρ e v) : (seek lim ρ e).1.excludes = false :=
  Bool.eq_false_iff.mpr fun h => seek_excl h v hv hd

/-- **A point is a result**, in the grammar of step M26. Outside it the rows can leave out what the term needs. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek lim ρ e).1.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Reply.solvable h)

end Request

end Cleap.Bridge.M41Pair
