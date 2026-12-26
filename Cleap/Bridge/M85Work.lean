import Cleap.Bridge.M63Joined
import Cleap.Bridge.M75Once

/-!
# Cleap.Bridge.M85Work: what a finder's report stands for (step M85)

doc/TASK-LEAN-AFTER-811.md M85; doc/reports/REPORT-M85.md; `scripts/m85`. Step M63's finder reports rounds, simplex steps and divisors. Here is a twin of it that
returns a bill as well: each call and operation of a kind is counted where the program makes it (`Cost`).

* `find_value`: **the twin is the finder**: the same reply, evidence, report and state.
* `find_bill`: **the equations between report and bill**, on every exit. Reported simplex steps and divisors are the calls that were made, over both parts. Reported
  rounds are those that are over, so there were one or two more tables. The replay isn't in the report.
* `opening_cost`, `rounds_cost`: the same for each part, from any point of it (`Settled`). `first_lines`, `later_lines`: a replay that accepts works out each line of the evidence
  once.
* `duplicate`: **the negative control**. Step M51 reports the same steps as step M75 and makes those of its first part twice.

**Three things are kept apart.** A call is an event of the program, and an operation is one entry or line within it. Both are counted here. Time isn't. That the compiled finders make these calls is
an observation from outside (`scripts/m85/counts.py`), and not a theorem. An equality of values says nothing about it, as `duplicate` shows.

An experiment: no rule, table or default changes, and the finders are imported as they are.
-/

open Cleap.Source (Ctx Ty Tm Env)

namespace Cleap.Bridge.M85Work

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Stop Tab Eqn Corner Best start push accept pruned lowest tryPoint cuts)
open Cleap.Bridge.M41Pair (Direction directions objective common)
open Cleap.Bridge.M46Allow (Cut)
open Cleap.Bridge.M51Retire (Fact quiet)
open Cleap.Bridge.M63Joined (Left Done Limits Early walk counted walk_paid conclude)

/-! ## What is counted -/

/-- **Calls and operations of a run.** The finder reports three numbers of its own (`M63Joined.Used`), and these are what they stand for or leave out. -/
structure Cost where
  /-- Calls that make a first table of a round. -/
  tables : Nat := 0
  /-- Calls of the simplex step. -/
  pivots : Nat := 0
  /-- Operations: the entries that those steps work out, each with two products and a division. The constant of each row comes on top. -/
  cells : Nat := 0
  /-- Points that are tried in the guards. -/
  points : Nat := 0
  /-- Facts offered to the search, whether or not they are taken. -/
  offers : Nat := 0
  /-- Divisors that are tried. Each is an offer too. -/
  divisors : Nat := 0
  /-- Calls of the replay, step M23's check. -/
  replays : Nat := 0
  /-- Operations: the lines that a replay works out again. -/
  lines : Nat := 0
  deriving DecidableEq, Repr

def Cost.plus (a b : Cost) : Cost :=
  ⟨a.tables + b.tables, a.pivots + b.pivots, a.cells + b.cells, a.points + b.points, a.offers + b.offers, a.divisors + b.divisors, a.replays + b.replays,
    a.lines + b.lines⟩

instance : Add Cost := ⟨Cost.plus⟩

/-- A value, and what the way to it cost. -/
abbrev Costed (α : Type) := α × Cost

/-- What came before is added. -/
def after {α : Type} (c : Cost) (x : Costed α) : Costed α := (x.1, c + x.2)

/-! ## The simplex method -/

/-- One pivot, with an entry for each column of the other equations. -/
def pivotCost (t : Tab) (p : Eqn) : Cost :=
  { pivots := 1, cells := ((t.eqns.filter (·.owner ≠ p.owner)).map fun r => (r.entries.zip p.entries).length).sum }

/-- `Tab.settle`. -/
def settle : Nat → Tab → Costed (Corner × Nat)
  | fuel, t =>
    let bad := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
      if 0 ≤ r.const then best else match best with
      | some b => if M30Bound.Src.before r.owner b.owner then some r else best
      | none => some r
    match bad with
    | none => ((.reached t, fuel), {})
    | some r => match t.enters r (· < 0) with
      | none => ((.clash t r, fuel), {})
      | some q => match fuel with
        | 0 => ((.spent, 0), {})
        | fuel + 1 => after (pivotCost t r) (settle fuel (t.pivot r q))

/-- `Tab.bound`. -/
def bound (j : Nat) : Nat → Tab → Costed (Best × Nat)
  | fuel, t =>
    let owned : Option Eqn := t.eqns.find? (·.owner == .unknown j)
    let enters : Option Nat := match owned with
      | some r => t.enters r (· < 0)
      | none => t.columns.findIdx? (· == Src.unknown j)
    match enters, owned with
    | none, some r => ((.bounded t r, fuel), {})
    | none, none => ((.unbounded t, fuel), {})
    | some q, _ =>
      let leaves := t.eqns.foldl (init := (none : Option Eqn)) fun best r =>
        let x := r.entries.getD q 0
        if x ≤ 0 then best else match best with
        | none => some r
        | some b =>
          let y := b.entries.getD q 0
          if r.const * y < b.const * x || (r.const * y == b.const * x && M30Bound.Src.before r.owner b.owner) then some r else best
      match leaves, fuel with
      | none, _ => ((.unbounded t, fuel), {})
      | some _, 0 => ((.spent, 0), {})
      | some p, fuel + 1 => after (pivotCost t p) (bound j fuel (t.pivot p q))

/-! ## The replay -/

/-- The lines that `M23Round.firstWrong` works out: up to the first wrong one, or all. -/
def linesRead (n : Nat) (gs : List Con) (all : List Line) : Nat → List Line → Nat
  | _, [] => 0
  | i, l :: ls => match wrong n (M23Round.find n gs all i) l with
    | some _ => 1
    | none => 1 + linesRead n gs all (i + 1) ls

section Finder

variable (n : Nat) (gs : List Con)

def acceptance (D : Derivation) : Costed (Reply n gs) := (accept n gs D, { replays := 1, lines := linesRead n gs D.lines 0 D.lines })

/-- A round that ends with an equation without a solution. The sum isn't replayed if it can't be made. -/
def clash (lines : List Line) (t : Tab) (r : Eqn) : Costed (Reply n gs) :=
  match push n gs lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
  | some (lines, s, _) => acceptance n gs (pruned ⟨lines, s⟩)
  | none => (.stopped (.refused none), {})

def try? (t : Tab) : Costed (Option (Reply n gs)) := ((t.corner n).bind (tryPoint n gs), { points := if (t.corner n).isSome then 1 else 0 })

/-! ## The first part -/

/-- `M30Bound.bounds`. -/
def bounds₁ (limit : Nat) : List Nat → Nat → Tab → M30Bound.State → Costed ((Reply n gs ⊕ M30Bound.State) × Nat)
  | [], fuel, _, st => ((.inr st, fuel), {})
  | j :: js, fuel, t, st =>
    let next := fun (t : Tab) (st : M30Bound.State) (fuel : Nat) => match try? n gs t with
      | (some r, c) => ((.inl r, fuel), c)
      | (none, c) => after c (bounds₁ limit js fuel t st)
    match bound j fuel t with
    | ((.spent, fuel), c) => ((.inl (.stopped .pivots), fuel), c)
    | ((.unbounded t, fuel), c) => after c (next t st fuel)
    | ((.bounded t r, fuel), c) =>
      after c (after { offers := 1 } (next t (st.add n gs limit (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat) fuel))

/-- `M46Allow.before`: a round up to its divisors. -/
def before (limit fuel : Nat) (st : M30Bound.State) : Costed (M46Allow.Before n gs) :=
  after { tables := 1 } <| match settle fuel (start n st.facts) with
  | ((.spent, fuel), c) => (.done (.stopped .pivots) fuel, c)
  | ((.clash t r, fuel), c) => after c (let x := clash n gs st.lines t r; (.done x.1 fuel, x.2))
  | ((.reached t, fuel), c) => after c <| match try? n gs t with
    | (some r, c) => (.done r fuel, c)
    | (none, c) => after c <| match bounds₁ n gs limit (List.range n) fuel t st with
      | ((.inl r, fuel), c) => (.done r fuel, c)
      | ((.inr st', fuel), c) => (.go st' fuel, c)

/-- What `k` divisors cost. -/
def cutCost (k : Nat) : Cost := { offers := k, divisors := k }

/-- `M63Joined.opening`. -/
def opening (limit : Nat) (stop : M30Bound.State → Bool) : (k fuel allow : Nat) → Option Left → M30Bound.State → Costed (Done (Reply n gs) M30Bound.State)
  | 0, fuel, allow, left, st => (⟨.stopped .rounds, 0, fuel, allow, left, st⟩, {})
  | k + 1, fuel, allow, left, st => match before n gs limit fuel st with
    | (.done r fuel, c) => (⟨r, k + 1, fuel, allow, left, st⟩, c)
    | (.go st' fuel, c) =>
      let w := counted stop (M46Allow.keep n gs limit) st.facts allow st'
      let c := c + cutCost w.1.2
      if w.1.1.facts.length = st.facts.length then (⟨.stopped (if w.1.1.full then .facts else .closed), k + 1, fuel, w.2.1, left <|> w.2.2, st⟩, c)
      else after c (opening limit stop k fuel w.2.1 (left <|> w.2.2) w.1.1)

/-! ## The second part -/

/-- `M51Retire.bounds`. -/
def bounds₂ (lim : M51Retire.Limits) : List Nat → Nat → Tab → M51Retire.State → Costed (Option (Reply n gs) × Nat × M51Retire.State)
  | [], fuel, _, st => ((none, fuel, st), {})
  | j :: js, fuel, t, st =>
    let next := fun (t : Tab) (st : M51Retire.State) (fuel : Nat) => match try? n gs t with
      | (some r, c) => ((some r, fuel, st), c)
      | (none, c) => after c (bounds₂ lim js fuel t st)
    match bound j fuel t with
    | ((.spent, fuel), c) => ((some (.stopped .pivots), fuel, st), c)
    | ((.unbounded t, fuel), c) => after c (next t st fuel)
    | ((.bounded t r, fuel), c) =>
      after c (after { offers := 1 } (next t ((st.touch (t.parts r)).add lim n gs (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat) fuel))

/-- `M51Retire.sums`. -/
def sums (lim : M51Retire.Limits) : List Direction → Nat → Tab → M51Retire.State → Costed (Option (Reply n gs) × Nat × M51Retire.State)
  | [], fuel, _, st => ((none, fuel, st), {})
  | dir :: dirs, fuel, t, st =>
    let next := fun (t : Tab) (st : M51Retire.State) (fuel : Nat) =>
      let t := { t with eqns := t.eqns.filter (·.owner != .unknown n) }
      match try? n gs t with
      | (some r, c) => ((some r, fuel, st), c)
      | (none, c) => after c (sums lim dirs fuel t st)
    match bound n fuel { t with eqns := t.eqns ++ [objective n t dir] } with
    | ((.spent, fuel), c) => ((some (.stopped .pivots), fuel, st), c)
    | ((.unbounded t, fuel), c) => after c (next t st fuel)
    | ((.bounded t r, fuel), c) => after c (after { offers := 1 } (next t ((st.touch (t.parts r)).add lim n gs (lowest (t.parts r)) common) fuel))

/-- `M63Joined.rounds`. -/
def rounds (lim : M51Retire.Limits) (stop : M51Retire.State → Bool) :
    (k fuel allow : Nat) → Option Left → M51Retire.State → Costed (Done (M51Retire.Found n gs) M51Retire.State)
  | 0, fuel, allow, left, st => (⟨.replied (.stopped .rounds), 0, fuel, allow, left, st⟩, {})
  | k + 1, fuel, allow, left, st => after { tables := 1 } <|
    match settle fuel (start n (st.facts.map Fact.pair)) with
    | ((.spent, fuel), c) => (⟨.replied (.stopped .pivots), k + 1, fuel, allow, left, st⟩, c)
    | ((.clash t r, fuel), c) => after c (let x := clash n gs st.lines t r; (⟨.replied x.1, k + 1, fuel, allow, left, st⟩, x.2))
    | ((.reached t, fuel), c) => after c <| match try? n gs t with
      | (some r, c) => (⟨.replied r, k + 1, fuel, allow, left, st⟩, c)
      | (none, c) => after c <| match bounds₂ n gs lim (List.range n) fuel t st with
        | ((some r, fuel, st'), c) => (⟨.replied r, k + 1, fuel, allow, left, st'⟩, c)
        | ((none, fuel, st'), c) => after c <| match sums n gs lim (directions {} n) fuel t st' with
          | ((some r, fuel, st'), c) => (⟨.replied r, k + 1, fuel, allow, left, st'⟩, c)
          | ((none, fuel, st'), c) =>
            let w := counted stop (M63Joined.keep n gs lim) (st.facts.map Fact.pair) allow st'
            let c := c + cutCost w.1.2
            if w.1.1.added = st.added then (⟨quiet n gs w.1.1, k + 1, fuel, w.2.1, left <|> w.2.2, w.1.1⟩, c)
            else after c (rounds lim stop k fuel w.2.1 (left <|> w.2.2) w.1.1)

/-! ## The finder -/

/-- What each part cost. The second one is there if it ran. -/
structure Bill where
  first : Cost
  second : Option Cost
  deriving DecidableEq, Repr

def Bill.total (b : Bill) : Cost := b.first + b.second.getD {}

/-- `M63Joined.first`. -/
def first (lim : Limits) : Costed (Done (Reply n gs) M30Bound.State) :=
  opening n gs lim.facts (lim.early.test₁ lim.facts) lim.rounds lim.pivots lim.divisors none (M46Allow.initial gs)

/-- `M63Joined.later`. -/
def later (lim : Limits) (d : Done (Reply n gs) M30Bound.State) : Costed (Done (M51Retire.Found n gs) M51Retire.State) :=
  rounds n gs lim.toLimits (lim.early.test lim.toLimits) lim.rounds (lim.pivots - (lim.pivots - d.pivots)) (lim.given d) none (M51Retire.initial gs)

/-- **The finder with its bill.** -/
def find (lim : Limits) : (M63Joined.Found n gs × M63Joined.Used × Option (Done (M51Retire.Found n gs) M51Retire.State)) × Bill :=
  let (d, c) := first n gs lim
  match d.found with
  | .stopped _ =>
    let (e, c') := later n gs lim d
    ((conclude e, ⟨⟨(lim.rounds - d.rounds) + (lim.rounds - e.rounds), lim.pivots - e.pivots, e.last.facts.length⟩,
      (lim.divisors - d.divisors) + (lim.given d - e.divisors)⟩, some e), ⟨c, some c'⟩)
  | r => ((.whole (.replied r), ⟨⟨lim.rounds - d.rounds, lim.pivots - d.pivots, d.last.facts.length⟩, lim.divisors - d.divisors⟩, none), ⟨c, none⟩)

end Finder

/-! ## Steps that are charged -/

/-- Between two marks of the simplex allowance: **the pivots are what is gone**, and nothing else is charged. -/
structure Step (c : Cost) (fuel left : Nat) : Prop where
  pivots : c.pivots + left = fuel
  tables : c.tables = 0
  divisors : c.divisors = 0
  replays : c.replays = 0
  lines : c.lines = 0

theorem Step.free (fuel p o : Nat) : Step { points := p, offers := o } fuel fuel := ⟨Nat.zero_add _, rfl, rfl, rfl, rfl⟩

theorem Step.trans {a b : Cost} {f g h : Nat} (x : Step a f g) (y : Step b g h) : Step (a + b) f h := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := x
  obtain ⟨y1, y2, y3, y4, y5⟩ := y
  exact ⟨show a.pivots + b.pivots + h = f by omega, show a.tables + b.tables = 0 by omega, show a.divisors + b.divisors = 0 by omega,
    show a.replays + b.replays = 0 by omega, show a.lines + b.lines = 0 by omega⟩

theorem Step.pivot {c : Cost} {fuel left : Nat} (t : Tab) (p : Eqn) (h : Step c fuel left) : Step (pivotCost t p + c) (fuel + 1) left :=
  Step.trans (g := fuel) ⟨Nat.add_comm 1 fuel, rfl, rfl, rfl, rfl⟩ h

theorem settle_cost : ∀ (fuel : Nat) (t : Tab), (settle fuel t).1 = t.settle fuel ∧ Step (settle fuel t).2 fuel (t.settle fuel).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro t
    unfold settle Tab.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨rfl, .free ..⟩
    | some r => dsimp only; cases t.enters r (· < 0) <;> exact ⟨rfl, .free ..⟩
  | succ fuel ih =>
    intro t
    unfold settle Tab.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨rfl, .free ..⟩
    | some r =>
      dsimp only
      cases t.enters r (· < 0) with
      | none => exact ⟨rfl, .free ..⟩
      | some q => exact ⟨(ih _).1, (ih _).2.pivot t r⟩

theorem bound_cost (j : Nat) : ∀ (fuel : Nat) (t : Tab), (bound j fuel t).1 = t.bound j fuel ∧ Step (bound j fuel t).2 fuel (t.bound j fuel).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro t
    unfold bound Tab.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨rfl, .free ..⟩
      | some q =>
        dsimp only
        generalize t.eqns.foldl _ _ = leaves
        cases leaves <;> exact ⟨rfl, .free ..⟩
  | succ fuel ih =>
    intro t
    unfold bound Tab.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨rfl, .free ..⟩
      | some q =>
        dsimp only
        generalize t.eqns.foldl _ _ = leaves
        cases leaves with
        | none => exact ⟨rfl, .free ..⟩
        | some p => exact ⟨(ih _).1, (ih _).2.pivot t p⟩

/-- A twin's result, with the function's in the place of its value. -/
theorem split {α : Type} {x : Costed α} {y : α} {P : Cost → Prop} (h : x.1 = y ∧ P x.2) : ∃ c, x = (y, c) ∧ P c := ⟨x.2, by rw [← h.1], h.2⟩

variable {n : Nat} {gs : List Con}

/-! ## What an exit was charged -/

/-- How many tables were begun beyond the rounds that are over: none if all rounds are over, and one if the search ended in a round. -/
def begun : Reply n gs → Nat
  | .stopped .rounds => 0
  | _ => 1

/-- Whether the reply comes from a replay: an exclusion, or a derivation that was refused. -/
def replayed : Reply n gs → Nat
  | .excluded .. | .stopped (.refused (some _)) => 1
  | _ => 0

/-- How many lines the replay of an exclusion works out: **each line of the evidence once**. -/
def Lines (r : Reply n gs) (c : Cost) : Prop := match r with
  | .excluded D _ => c.lines = D.lines.length
  | .stopped (.refused (some _)) => True
  | _ => c.lines = 0

/-- **The equation for an exit of a round**, with the allowance for simplex steps before and after. The round made one table. -/
structure Exit (r : Reply n gs) (c : Cost) (fuel left : Nat) : Prop where
  pivots : c.pivots + left = fuel
  tables : c.tables = 0
  divisors : c.divisors = 0
  begun : begun r = 1
  replays : c.replays = replayed r
  lines : Lines r c

theorem Step.exit {a b : Cost} {f g h : Nat} {r : Reply n gs} (x : Step a f g) (y : Exit r b g h) : Exit r (a + b) f h := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := x
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := y
  refine ⟨show a.pivots + b.pivots + h = f by omega, show a.tables + b.tables = 0 by omega, show a.divisors + b.divisors = 0 by omega, y4,
    show a.replays + b.replays = _ by omega, ?_⟩
  have e : (a + b).lines = b.lines := by show a.lines + b.lines = _; omega
  unfold Lines at y6 ⊢
  rw [e]; exact y6

theorem Step.spent {c : Cost} {f g : Nat} (x : Step c f g) : Exit (.stopped .pivots : Reply n gs) c f g := ⟨x.pivots, x.tables, x.divisors, rfl, x.replays, x.lines⟩

theorem linesRead_all {all : List Line} : ∀ {ls : List Line} {i : Nat}, firstWrong n gs all i ls = none → linesRead n gs all i ls = ls.length
  | [], _, _ => rfl
  | l :: ls, i, h => by
    unfold firstWrong at h
    unfold linesRead
    generalize wrong n (M23Round.find n gs all i) l = w at h ⊢
    cases w with
    | some w => cases h
    | none => dsimp only at h ⊢; rw [linesRead_all h, List.length_cons, Nat.add_comm]

theorem check_lines {D : Derivation} (h : check n gs D = none) : linesRead n gs D.lines 0 D.lines = D.lines.length := by
  refine linesRead_all ?_
  unfold check at h
  split at h
  · cases h
  · next e => exact e

theorem acceptance_cost (D : Derivation) (fuel : Nat) : Exit (accept n gs D) (acceptance n gs D).2 fuel fuel := by
  unfold accept
  split
  · next h => exact ⟨Nat.zero_add _, rfl, rfl, rfl, rfl, check_lines h⟩
  · exact ⟨Nat.zero_add _, rfl, rfl, rfl, rfl, trivial⟩

/-- A sum that can't be made is refused without a replay. -/
theorem unmade (fuel : Nat) : Exit (.stopped (.refused none) : Reply n gs) {} fuel fuel := ⟨Nat.zero_add _, rfl, rfl, rfl, rfl, rfl⟩

theorem tried {y : List Nat} {r : Reply n gs} {fuel p : Nat} (h : tryPoint n gs y = some r) : Exit r { points := p } fuel fuel := by
  unfold tryPoint at h
  split at h
  · cases h; exact ⟨Nat.zero_add _, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- After a try, or without one. -/
theorem try_cost (t : Tab) (fuel : Nat) : ∃ c, try? n gs t = ((t.corner n).bind (tryPoint n gs), c) ∧ Step c fuel fuel ∧
    ∀ r, (t.corner n).bind (tryPoint n gs) = some r → Exit r c fuel fuel :=
  ⟨_, rfl, .free .., fun _ h => let ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h; tried h⟩

/-! ### The first part -/

/-- Up to the divisors, a round is over or goes on. -/
def Upto {σ : Type} (x : (Reply n gs ⊕ σ) × Nat) (c : Cost) (fuel : Nat) : Prop := match x.1 with
  | .inl r => Exit r c fuel x.2
  | .inr _ => Step c fuel x.2

theorem Upto.after {σ : Type} {x : (Reply n gs ⊕ σ) × Nat} {a b : Cost} {f g : Nat} (h : Step a f g) (y : Upto x b g) : Upto x (a + b) f := by
  obtain ⟨x | x, l⟩ := x
  · exact h.exit y
  · exact h.trans y

theorem bounds₁_cost (limit : Nat) : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (st : M30Bound.State),
    (bounds₁ n gs limit js fuel t st).1 = M30Bound.bounds n gs limit js fuel t st ∧
    Upto (M30Bound.bounds n gs limit js fuel t st) (bounds₁ n gs limit js fuel t st).2 fuel := by
  intro js
  induction js with
  | nil => intro fuel t st; exact ⟨rfl, .free ..⟩
  | cons j js ih =>
    intro fuel t st
    unfold bounds₁ M30Bound.bounds
    dsimp only
    obtain ⟨c, e, h⟩ := split (P := fun c => Step c fuel (t.bound j fuel).2) (bound_cost j fuel t)
    rw [e]
    generalize t.bound j fuel = b at h ⊢
    obtain ⟨b, left⟩ := b
    cases b with
    | spent => exact ⟨rfl, h.spent⟩
    | unbounded t =>
      dsimp only
      obtain ⟨c', e, h1, h2⟩ := try_cost (n := n) (gs := gs) t left
      rw [e]
      generalize (t.corner n).bind (tryPoint n gs) = x at h2 ⊢
      cases x with
      | some r => exact ⟨rfl, h.exit (h2 r rfl)⟩
      | none => exact ⟨(ih ..).1, Upto.after h (Upto.after h1 (ih ..).2)⟩
    | bounded t r =>
      dsimp only
      obtain ⟨c', e, h1, h2⟩ := try_cost (n := n) (gs := gs) t left
      rw [e]
      generalize (t.corner n).bind (tryPoint n gs) = x at h2 ⊢
      cases x with
      | some r => exact ⟨rfl, h.exit ((Step.free left 0 1).exit (h2 r rfl))⟩
      | none => exact ⟨(ih ..).1, Upto.after h (Upto.after (Step.free left 0 1) (Upto.after h1 (ih ..).2))⟩

/-- `tables` is the one table that the round begins with. -/
theorem before_cost (limit fuel : Nat) (st : M30Bound.State) : ∃ c, before n gs limit fuel st = (M46Allow.before n gs limit fuel st, { tables := 1 } + c) ∧
    match M46Allow.before n gs limit fuel st with
    | .done r left => Exit r c fuel left
    | .go _ left => Step c fuel left := by
  unfold before M46Allow.before
  obtain ⟨c, e, h⟩ := split (P := fun c => Step c fuel ((start n st.facts).settle fuel).2) (settle_cost fuel (start n st.facts))
  rw [e]
  generalize (start n st.facts).settle fuel = b at h ⊢
  obtain ⟨b, left⟩ := b
  cases b with
  | spent => exact ⟨_, rfl, h.spent⟩
  | clash t r =>
    dsimp only
    unfold clash
    cases push n gs st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
    | none => exact ⟨_, rfl, h.exit (unmade left)⟩
    | some x => exact ⟨_, rfl, h.exit (acceptance_cost ..)⟩
  | reached t =>
    dsimp only
    obtain ⟨c', e, h1, h2⟩ := try_cost (n := n) (gs := gs) t left
    rw [e]
    generalize (t.corner n).bind (tryPoint n gs) = x at h2 ⊢
    cases x with
    | some r => exact ⟨_, rfl, h.exit (h2 r rfl)⟩
    | none =>
      dsimp only
      obtain ⟨c'', e, h3⟩ := split (P := fun c => Upto _ c left) (bounds₁_cost (n := n) (gs := gs) limit (List.range n) left t st)
      rw [e]
      generalize M30Bound.bounds n gs limit (List.range n) left t st = x at h3 ⊢
      obtain ⟨x | x, l⟩ := x
      · exact ⟨_, rfl, h.exit (h1.exit h3)⟩
      · exact ⟨_, rfl, h.trans (h1.trans h3)⟩

/-- **What a part was charged, against what it says is left.** With `k` rounds, `fuel` simplex steps and `allow` divisors to begin with:
the simplex steps and divisors made are those that are gone. Tables are made for the rounds that are over, and for the one that the search ended in. -/
structure Settled {σ : Type} (d : Done (Reply n gs) σ) (c : Cost) (k fuel allow : Nat) : Prop where
  pivots : c.pivots + d.pivots = fuel
  divisors : c.divisors + d.divisors = allow
  tables : c.tables + d.rounds = k + begun d.found
  rounds : d.rounds ≤ k
  replays : c.replays = replayed d.found
  lines : Lines d.found c

/-- A round before `d`, which went on. -/
theorem Settled.more {σ : Type} {d : Done (Reply n gs) σ} {c x : Cost} {k f g a b w : Nat} (h : Step c f g) (hw : w + b = a) (y : Settled d x k g b) :
    Settled d ({ tables := 1 } + c + cutCost w + x) (k + 1) f a := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := h
  obtain ⟨y1, y2, y3, y6, y4, y5⟩ := y
  refine ⟨show 0 + c.pivots + 0 + x.pivots + d.pivots = f by omega, show 0 + c.divisors + w + x.divisors + d.divisors = a by omega,
    show 1 + c.tables + 0 + x.tables + d.rounds = _ by omega, Nat.le_succ_of_le y6, show 0 + c.replays + 0 + x.replays = _ by omega, ?_⟩
  have e : ({ tables := 1 } + c + cutCost w + x : Cost).lines = x.lines := by show 0 + c.lines + 0 + x.lines = _; omega
  unfold Lines at y5 ⊢
  rw [e]; exact y5

/-- A round that ended with a reply. -/
theorem Settled.last {σ : Type} {r : Reply n gs} {st : σ} {l : Option Left} {c : Cost} {k f g a : Nat} (h : Exit r c f g) :
    Settled ⟨r, k + 1, g, a, l, st⟩ ({ tables := 1 } + c) (k + 1) f a := by
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := h
  refine ⟨show 0 + c.pivots + g = f by omega, show 0 + c.divisors + a = a by omega, ?_, Nat.le_refl _, show 0 + c.replays = replayed r by omega, ?_⟩
  · show 1 + c.tables + (k + 1) = k + 1 + M85Work.begun r
    omega
  · have e : ({ tables := 1 } + c : Cost).lines = c.lines := Nat.zero_add _
    show Lines r _
    unfold Lines at x6 ⊢
    rw [e]; exact x6

/-- A round without a new fact. -/
theorem Settled.quiet {σ : Type} {r : Reply n gs} {st : σ} {l : Option Left} {c : Cost} {k f g a b w : Nat} (h : Step c f g) (hw : w + b = a)
    (hr : r = .stopped .closed ∨ r = .stopped .facts) : Settled ⟨r, k + 1, g, b, l, st⟩ ({ tables := 1 } + c + cutCost w) (k + 1) f a := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := h
  have h1 : M85Work.begun r = 1 ∧ replayed r = 0 ∧ ∀ c, Lines r c = (c.lines = 0) := by rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, fun _ => rfl⟩
  refine ⟨show 0 + c.pivots + 0 + g = f by omega, show 0 + c.divisors + w + b = a by omega, ?_, Nat.le_refl _, ?_, ?_⟩
  · show 1 + c.tables + 0 + (k + 1) = k + 1 + M85Work.begun r
    rw [h1.1]; omega
  · show 0 + c.replays + 0 = replayed r
    rw [h1.2.1]; omega
  · show Lines r _
    rw [h1.2.2]; show 0 + c.lines + 0 = 0; omega

theorem opening_cost {limit : Nat} {stop : M30Bound.State → Bool} : ∀ (k fuel allow : Nat) (left : Option Left) (st : M30Bound.State),
    (opening n gs limit stop k fuel allow left st).1 = M63Joined.opening n gs limit stop k fuel allow left st ∧
    Settled (M63Joined.opening n gs limit stop k fuel allow left st) (opening n gs limit stop k fuel allow left st).2 k fuel allow := by
  intro k
  induction k with
  | zero => intro fuel allow left st; exact ⟨rfl, Nat.zero_add _, Nat.zero_add _, rfl, Nat.le_refl _, rfl, rfl⟩
  | succ k ih =>
    intro fuel allow left st
    unfold opening M63Joined.opening
    obtain ⟨c, e, h⟩ := before_cost (n := n) (gs := gs) limit fuel st
    rw [e]
    generalize M46Allow.before n gs limit fuel st = b at h ⊢
    cases b with
    | done r g => exact ⟨rfl, .last h⟩
    | go st' g =>
      dsimp only at h ⊢
      obtain ⟨h1, h2, h3⟩ := walk_paid (stop := stop) (f := M46Allow.keep n gs limit) st.facts allow st'
      rw [h1, h2]
      generalize (counted stop (M46Allow.keep n gs limit) st.facts allow st').1.2 = w at h3 ⊢
      generalize walk stop (M46Allow.keep n gs limit) st.facts allow st' = x at h3 ⊢
      by_cases hl : x.1.facts.length = st.facts.length
      · rw [ite_eq_left hl, ite_eq_left hl]
        refine ⟨rfl, .quiet h h3 ?_⟩
        cases x.1.full
        · exact .inl rfl
        · exact .inr rfl
      · rw [ite_eq_right hl, ite_eq_right hl]
        exact ⟨(ih ..).1, .more h h3 (ih ..).2⟩

/-! ### The second part -/

/-- The reply of step M51's rounds. The limit of the archive is a stop of its own, and like `closed` for the bill. -/
def reply : M51Retire.Found n gs → Reply n gs
  | .replied r => r
  | .archive => .stopped .closed

/-- The end of the second part, with its reply. -/
def plain (d : Done (M51Retire.Found n gs) M51Retire.State) : Done (Reply n gs) M51Retire.State := ⟨reply d.found, d.rounds, d.pivots, d.divisors, d.left, d.last⟩

/-- `Upto` for step M51's shape of a result. -/
def side (x : Option (Reply n gs) × Nat × M51Retire.State) : (Reply n gs ⊕ M51Retire.State) × Nat := (match x.1 with | some r => .inl r | none => .inr x.2.2, x.2.1)

theorem bounds₂_cost {lim : M51Retire.Limits} : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (st : M51Retire.State),
    (bounds₂ n gs lim js fuel t st).1 = M51Retire.bounds lim n gs js fuel t st ∧
    Upto (side (M51Retire.bounds lim n gs js fuel t st)) (bounds₂ n gs lim js fuel t st).2 fuel := by
  intro js
  induction js with
  | nil => intro fuel t st; exact ⟨rfl, .free ..⟩
  | cons j js ih =>
    intro fuel t st
    unfold bounds₂ M51Retire.bounds
    dsimp only
    obtain ⟨c, e, h⟩ := split (P := fun c => Step c fuel (t.bound j fuel).2) (bound_cost j fuel t)
    rw [e]
    generalize t.bound j fuel = b at h ⊢
    obtain ⟨b, left⟩ := b
    cases b with
    | spent => exact ⟨rfl, h.spent⟩
    | unbounded t =>
      dsimp only
      obtain ⟨c', e, h1, h2⟩ := try_cost (n := n) (gs := gs) t left
      rw [e]
      generalize (t.corner n).bind (tryPoint n gs) = x at h2 ⊢
      cases x with
      | some r => exact ⟨rfl, h.exit (h2 r rfl)⟩
      | none => exact ⟨(ih ..).1, Upto.after h (Upto.after h1 (ih ..).2)⟩
    | bounded t r =>
      dsimp only
      obtain ⟨c', e, h1, h2⟩ := try_cost (n := n) (gs := gs) t left
      rw [e]
      generalize (t.corner n).bind (tryPoint n gs) = x at h2 ⊢
      cases x with
      | some r => exact ⟨rfl, h.exit ((Step.free left 0 1).exit (h2 r rfl))⟩
      | none => exact ⟨(ih ..).1, Upto.after h (Upto.after (Step.free left 0 1) (Upto.after h1 (ih ..).2))⟩

theorem sums_cost {lim : M51Retire.Limits} : ∀ (dirs : List Direction) (fuel : Nat) (t : Tab) (st : M51Retire.State),
    (sums n gs lim dirs fuel t st).1 = M51Retire.sums lim n gs dirs fuel t st ∧
    Upto (side (M51Retire.sums lim n gs dirs fuel t st)) (sums n gs lim dirs fuel t st).2 fuel := by
  intro dirs
  induction dirs with
  | nil => intro fuel t st; exact ⟨rfl, .free ..⟩
  | cons dir dirs ih =>
    intro fuel t st
    unfold sums M51Retire.sums
    dsimp only
    obtain ⟨c, e, h⟩ := split (P := fun c => Step c fuel (Tab.bound n fuel _).2) (bound_cost n fuel { t with eqns := t.eqns ++ [objective n t dir] })
    rw [e]
    generalize Tab.bound n fuel _ = b at h ⊢
    obtain ⟨b, left⟩ := b
    cases b with
    | spent => exact ⟨rfl, h.spent⟩
    | unbounded t =>
      dsimp only
      obtain ⟨c', e, h1, h2⟩ := try_cost (n := n) (gs := gs) { t with eqns := t.eqns.filter (·.owner != .unknown n) } left
      rw [e]
      generalize (Tab.corner _ n).bind (tryPoint n gs) = x at h2 ⊢
      cases x with
      | some r => exact ⟨rfl, h.exit (h2 r rfl)⟩
      | none => exact ⟨(ih ..).1, Upto.after h (Upto.after h1 (ih ..).2)⟩
    | bounded t r =>
      dsimp only
      obtain ⟨c', e, h1, h2⟩ := try_cost (n := n) (gs := gs) { t with eqns := t.eqns.filter (·.owner != .unknown n) } left
      rw [e]
      generalize (Tab.corner _ n).bind (tryPoint n gs) = x at h2 ⊢
      cases x with
      | some r => exact ⟨rfl, h.exit ((Step.free left 0 1).exit (h2 r rfl))⟩
      | none => exact ⟨(ih ..).1, Upto.after h (Upto.after (Step.free left 0 1) (Upto.after h1 (ih ..).2))⟩

theorem cost_assoc (a b c : Cost) : a + (b + c) = a + b + c := by
  show Cost.plus a (Cost.plus b c) = Cost.plus (Cost.plus a b) c
  unfold Cost.plus
  simp only [Nat.add_assoc]

theorem rounds_cost {lim : M51Retire.Limits} {stop : M51Retire.State → Bool} : ∀ (k fuel allow : Nat) (left : Option Left) (st : M51Retire.State),
    (rounds n gs lim stop k fuel allow left st).1 = M63Joined.rounds n gs lim stop k fuel allow left st ∧
    Settled (plain (M63Joined.rounds n gs lim stop k fuel allow left st)) (rounds n gs lim stop k fuel allow left st).2 k fuel allow := by
  intro k
  induction k with
  | zero => intro fuel allow left st; exact ⟨rfl, Nat.zero_add _, Nat.zero_add _, rfl, Nat.le_refl _, rfl, rfl⟩
  | succ k ih =>
    intro fuel allow left st
    unfold rounds M63Joined.rounds
    obtain ⟨c, e, h⟩ := split (P := fun c => Step c fuel ((start n (st.facts.map Fact.pair)).settle fuel).2) (settle_cost fuel (start n (st.facts.map Fact.pair)))
    rw [e]
    generalize (start n (st.facts.map Fact.pair)).settle fuel = b at h ⊢
    obtain ⟨b, g⟩ := b
    cases b with
    | spent => exact ⟨rfl, .last h.spent⟩
    | clash t r =>
      dsimp only
      unfold clash
      cases push n gs st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
      | none => exact ⟨rfl, .last (h.exit (unmade g))⟩
      | some x => exact ⟨rfl, .last (h.exit (acceptance_cost ..))⟩
    | reached t =>
      dsimp only
      obtain ⟨c', e, h1, h2⟩ := try_cost (n := n) (gs := gs) t g
      rw [e]
      generalize (t.corner n).bind (tryPoint n gs) = x at h2 ⊢
      cases x with
      | some r => exact ⟨rfl, .last (h.exit (h2 r rfl))⟩
      | none =>
        dsimp only
        obtain ⟨c₂, e, h3⟩ := split (P := fun c => Upto _ c g) (bounds₂_cost (n := n) (gs := gs) (lim := lim) (List.range n) g t st)
        rw [e]
        generalize M51Retire.bounds lim n gs (List.range n) g t st = x at h3 ⊢
        obtain ⟨_ | r, g₁, s₁⟩ := x
        · dsimp only
          obtain ⟨c₃, e, h4⟩ := split (P := fun c => Upto _ c g₁) (sums_cost (n := n) (gs := gs) (lim := lim) (directions {} n) g₁ t s₁)
          rw [e]
          generalize M51Retire.sums lim n gs (directions {} n) g₁ t s₁ = x at h4 ⊢
          obtain ⟨_ | r, g₂, s₂⟩ := x
          · dsimp only
            have hs : Step (c + (c' + (c₂ + c₃))) fuel g₂ := h.trans (h1.trans (Step.trans h3 h4))
            obtain ⟨p1, p2, p3⟩ := walk_paid (stop := stop) (f := M63Joined.keep n gs lim) (st.facts.map Fact.pair) allow s₂
            rw [p1, p2]
            generalize (counted stop (M63Joined.keep n gs lim) (st.facts.map Fact.pair) allow s₂).1.2 = w at p3 ⊢
            generalize walk stop (M63Joined.keep n gs lim) (st.facts.map Fact.pair) allow s₂ = x at p3 ⊢
            by_cases hl : x.1.added = st.added
            · rw [ite_eq_left hl, ite_eq_left hl]
              refine ⟨rfl, ?_⟩
              show Settled _ ({ tables := 1 } + (c + (c' + (c₂ + (c₃ + cutCost w))))) _ _ _
              have a : ({ tables := 1 } + (c + (c' + (c₂ + (c₃ + cutCost w)))) : Cost) = { tables := 1 } + (c + (c' + (c₂ + c₃))) + cutCost w := by
                simp only [cost_assoc]
              rw [a]
              refine .quiet hs p3 ?_
              show reply (quiet n gs x.1) = _ ∨ reply (quiet n gs x.1) = _
              unfold quiet
              cases x.1.spent
              · cases x.1.full
                · exact .inl rfl
                · exact .inr rfl
              · exact .inl rfl
            · rw [ite_eq_right hl, ite_eq_right hl]
              refine ⟨(ih ..).1, ?_⟩
              have y := Settled.more hs p3 (ih g₂ x.2.1 (left <|> x.2.2) x.1).2
              refine (congrArg (fun c => Settled _ c _ _ _) ?_).mp y
              show _ = ({ tables := 1 } + (c + (c' + (c₂ + (c₃ + cutCost w + _)))) : Cost)
              simp only [cost_assoc]
          · exact ⟨rfl, .last (h.exit (h1.exit (Step.exit h3 h4)))⟩
        · exact ⟨rfl, .last (h.exit (h1.exit h3))⟩

/-! ### The whole finder -/

variable {lim : Limits}

theorem first_cost : (first n gs lim).1 = M63Joined.first n gs lim ∧
    Settled (M63Joined.first n gs lim) (first n gs lim).2 lim.rounds lim.pivots lim.divisors := opening_cost ..

theorem later_cost (d : Done (Reply n gs) M30Bound.State) : (later n gs lim d).1 = M63Joined.later n gs lim d ∧
    Settled (plain (M63Joined.later n gs lim d)) (later n gs lim d).2 lim.rounds (lim.pivots - (lim.pivots - d.pivots)) (lim.given d) := rounds_cost ..

/-- **Counting changes nothing**: the reply, its evidence, the report and the state are step M63's, for all requests and limits. -/
theorem find_value : (find n gs lim).1 = M63Joined.find n gs lim := by
  unfold find M63Joined.find
  dsimp only
  rw [first_cost.1]
  generalize M63Joined.first n gs lim = d
  cases d.found with
  | stopped => dsimp only; rw [(later_cost d).1]
  | excluded | point => rfl

/-- What the finder returned, by parts: the reply of the first, and of the second if it ran. -/
def replies : List (Reply n gs) := (M63Joined.first n gs lim).found :: match (M63Joined.find n gs lim).2.2 with
  | some e => [reply e.found]
  | none => []

/-- **What the finder reports, and what it did**, on every exit:

* the reported simplex steps and divisors are the calls that were made, over both parts;
* the reported rounds are those that are over. There was one more table for each part that ended in a round;
* there was one replay for each part that ended with an exclusion or a refused derivation, which the report doesn't say. -/
theorem find_bill : let b := (find n gs lim).2.total; let u := (M63Joined.find n gs lim).2.1
    b.pivots = u.pivots ∧ b.divisors = u.divisors ∧ b.tables = u.rounds + ((replies (n := n) (gs := gs) (lim := lim)).map begun).sum ∧
    b.replays = ((replies (n := n) (gs := gs) (lim := lim)).map replayed).sum := by
  unfold replies find M63Joined.find Bill.total
  dsimp only
  obtain ⟨e, a1, a2, a3, a5, a4, _⟩ := first_cost (n := n) (gs := gs) (lim := lim)
  rw [e]
  generalize M63Joined.first n gs lim = d at a1 a2 a3 a4 a5 ⊢
  generalize (first n gs lim).2 = c at a1 a2 a3 a4 a5 ⊢
  cases hf : d.found with
  | stopped w =>
    rw [hf] at a3 a4
    dsimp only
    obtain ⟨_, b1, b2, b3, b5, b4, _⟩ := later_cost (lim := lim) d
    generalize M63Joined.later n gs lim d = x at b1 b2 b3 b4 b5 ⊢
    generalize (later n gs lim d).2 = c' at b1 b2 b3 b4 b5 ⊢
    change c'.pivots + x.pivots = _ at b1
    change c'.divisors + x.divisors = _ at b2
    change c'.tables + x.rounds = lim.rounds + begun (reply x.found) at b3
    change c'.replays = replayed (reply x.found) at b4
    refine ⟨show c.pivots + c'.pivots = lim.pivots - x.pivots by omega,
      show c.divisors + c'.divisors = (lim.divisors - d.divisors) + (lim.given d - x.divisors) by omega, ?_, ?_⟩
    · show c.tables + c'.tables = (lim.rounds - d.rounds) + (lim.rounds - x.rounds) + (begun (.stopped w : Reply n gs) + (begun (reply x.found) + 0))
      change x.rounds ≤ lim.rounds at b5
      omega
    · show c.replays + c'.replays = replayed (.stopped w : Reply n gs) + (replayed (reply x.found) + 0)
      omega
  | excluded D ok =>
    rw [hf] at a3 a4
    refine ⟨show c.pivots + 0 = lim.pivots - d.pivots by omega, show c.divisors + 0 = lim.divisors - d.divisors by omega, ?_, a4⟩
    show c.tables + 0 = (lim.rounds - d.rounds) + (1 + 0)
    change c.tables + d.rounds = lim.rounds + 1 at a3
    omega
  | point y hl hy =>
    rw [hf] at a3 a4
    refine ⟨show c.pivots + 0 = lim.pivots - d.pivots by omega, show c.divisors + 0 = lim.divisors - d.divisors by omega, ?_, a4⟩
    show c.tables + 0 = (lim.rounds - d.rounds) + (1 + 0)
    change c.tables + d.rounds = lim.rounds + 1 at a3
    omega

/-- **An accepting replay works out each line of the evidence once**, in either part. -/
theorem first_lines {D : Derivation} {ok : check n gs D = none} (h : (M63Joined.first n gs lim).found = .excluded D ok) :
    (first n gs lim).2.lines = D.lines.length := by
  have := (first_cost (n := n) (gs := gs) (lim := lim)).2.lines
  rw [h] at this; exact this

theorem later_lines {D : Derivation} {ok : check n gs D = none} {d : Done (Reply n gs) M30Bound.State}
    (h : (M63Joined.later n gs lim d).found = .replied (.excluded D ok)) : (later n gs lim d).2.lines = D.lines.length := by
  have := (later_cost (lim := lim) d).2.lines
  unfold plain at this
  dsimp only at this
  rw [h] at this; exact this

/-! ## Step M51 pays for its first part twice -/

/-- A value and its cost, as a monad, so that the twins of step M75 can run in it. -/
def Meter (α : Type) : Type := Costed α

instance : Monad Meter where
  pure a := (a, {})
  bind x f := after x.2 (f x.1)

/-- Step M51's first part, with its bill if no divisor is left out. -/
def stage (n : Nat) (gs : List Con) (lim : Limits) : Meter (Reply n gs × M30Bound.Work) := (M51Retire.first lim.toLimits n gs, (first n gs lim).2)

/-- **The negative control.** `M75Once.original` does what the compiled step M51 does. If no divisor is left out, steps M51, M75 and M63 report the same simplex steps.
For step M75 the report is what was done. Step M51 also did those of its first part once more, and its report doesn't say so. -/
theorem duplicate (h₁ : (M63Joined.first n gs lim).left = none) (h₂ : (M63Joined.after n gs lim).left = none) :
    let second := ((find n gs lim).2.second.getD {}).pivots
    let reported := (M51Retire.find lim.toLimits n gs).2.1.pivots
    Cost.pivots (M75Once.once lim.toLimits n gs (stage n gs lim)).2 + second = reported ∧
    Cost.pivots (M75Once.original lim.toLimits n gs (stage n gs lim)).2 + second = reported + (first n gs lim).2.pivots := by
  have h := (find_bill (n := n) (gs := gs) (lim := lim)).1
  have hf : (find n gs lim).2.first = (first n gs lim).2 := by
    unfold find
    dsimp only
    split <;> rfl
  have e : (M51Retire.find lim.toLimits n gs).2.1.pivots = (first n gs lim).2.pivots + ((find n gs lim).2.second.getD {}).pivots := by
    rw [← (M63Joined.find_whole h₁ h₂).2.1, ← hf]
    exact h.symm
  have e1 : Cost.pivots (M75Once.once lim.toLimits n gs (stage n gs lim)).2 = (first n gs lim).2.pivots := Nat.add_zero _
  have e2 : Cost.pivots (M75Once.original lim.toLimits n gs (stage n gs lim)).2 = (first n gs lim).2.pivots + (first n gs lim).2.pivots := by
    have key : ∀ x : Reply n gs × M30Bound.Work, ∀ c : Cost,
        Cost.pivots (M75Once.original (m := Meter) lim.toLimits n gs (x, c)).2 = c.pivots + c.pivots := by
      rintro ⟨x, w⟩ c
      cases x <;> exact congrArg (c.pivots + ·) (Nat.add_zero _)
    exact key _ _
  dsimp only
  rw [e, e1, e2]
  exact ⟨rfl, by omega⟩

/-! ## Clients -/

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}

/-- The finder with its bill, on the guards of a request. -/
def seek (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) := find (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 lim

theorem seek_value : (seek lim ρ e).1 = M63Joined.seek lim ρ e := find_value

/-- An exclusion is one of the original term, with or without a bill. -/
theorem seek_excl (h : (seek lim ρ e).1.1.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := M63Joined.seek_excl (seek_value ▸ h)

end Request

end Cleap.Bridge.M85Work
