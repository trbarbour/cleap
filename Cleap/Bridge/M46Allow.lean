import Cleap.Bridge.M30Bound

/-!
# Cleap.Bridge.M46Allow: step M30's finder with an allowance for divisors (step M46, an experiment)

doc/TASK-LEAN-AFTER-654.md M46; doc/reports/REPORT-M46.md. In each round step M30's finder divides each fact by each number from 2 to its largest coefficient,
and it makes the list of all these cuts first. A coefficient of 10⁹ so needs a list of 10⁹ entries, and no limit is looked at before that.

Here the cuts are made one at a time, in the same order. **Each one is paid for before its terms are made**, from one allowance for all facts and all rounds.
When nothing is left, the finder goes on without further cuts, and a stop then names the first divisor that wasn't tried.

* `walk`: the cuts, handed to a function one after another. `walk_eq`: that is step M30's list, as far as the allowance goes. `walk_missed`: a divisor was missed
  exactly if the list is longer. `made_length`: no more cuts are made than are paid for.
* `find`, `seek`, `seekValue`: the finder, whose answers are those of step M30's type `Reply`, with the same evidence.
* `need`: how many divisors step M30's finder tries. `find_enough`, `find_short`: with that allowance or more, the two finders agree in everything. With
  less, the reply of a stop says so.
* `seek_excl`, `seekValue_excl`, `seek_result`: what the answers say of the original term, for each allowance.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M46Allow

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound hiding find seek seekValue seek_excl seekValue_excl seek_result Limits Work

/-! ## The cuts, one at a time -/

/-- The terms of a sum, and what it is divided by. -/
abbrev Cut := List (Int × Src) × Nat

def largest (r : Row) : Nat := r.1.foldl (fun m c => max m c.natAbs) 0

/-- One entry of step M30's list. -/
def cut (s : Src) (r : Row) (d : Nat) : Cut :=
  ((1, s) :: (r.1.zipIdx.filterMap fun (c, j) => if c % (d : Int) = 0 then none else some (c % (d : Int), .unknown j)), d)

/-- A divisor that wasn't tried, and the fact that it was meant for. -/
structure Missed where
  fact : Src
  divisor : Nat
  deriving DecidableEq, Repr

section Walk

variable {σ : Type} (f : σ → Cut → σ)

/-- The divisors of one fact from `d` on, `todo` of them. The recursion is on the allowance, so a large coefficient costs nothing by itself. -/
def divisors (s : Src) (r : Row) : (allow todo d : Nat) → σ → σ × Nat × Option Missed
  | allow, 0, _, st => (st, allow, none)
  | 0, _ + 1, d, st => (st, 0, some ⟨s, d⟩)
  | allow + 1, todo + 1, d, st => divisors s r allow todo (d + 1) (f st (cut s r d))
termination_by structural allow => allow

/-- All facts. With the result, what is left of the allowance, and the first divisor that it didn't reach. -/
def walk : List (Src × Row) → Nat → σ → σ × Nat × Option Missed
  | [], allow, st => (st, allow, none)
  | (s, r) :: facts, allow, st => match divisors f s r allow (largest r - 1) 2 st with
    | (st, left, none) => walk facts left st
    | (st, left, some m) => (st, left, some m)

end Walk

/-! ## The finder -/

structure Limits where
  rounds : Nat := 8
  /-- Steps of the simplex method, in all rounds together. -/
  pivots : Nat := 1000
  /-- Guards and derived facts together. -/
  facts : Nat := 60
  /-- Divisors tried, for all facts and rounds together. -/
  divisors : Nat := 1000

def Limits.old (lim : Limits) : M30Bound.Limits := ⟨lim.rounds, lim.pivots, lim.facts⟩

structure Work extends M30Bound.Work where
  divisors : Nat
  deriving DecidableEq, Repr

/-- **What comes back**: a reply as step M30's finder has it, where no divisor was missed or an answer was found all the same. Or a stop after a divisor was
missed. That isn't the stop of a finder that tried everything, even if no new fact was found (`why`). -/
inductive Found (n : Nat) (gs : List Con) where
  | replied (r : Reply n gs)
  | short (first : Missed) (why : Stop)

variable {n : Nat} {gs : List Con}

def conclude : Reply n gs → Option Missed → Found n gs
  | .stopped why, some m => .short m why
  | r, _ => .replied r

/-- A round up to its cuts: it is over, or the bounds of the unknowns are among the facts. Both have the steps that are left. -/
inductive Before (n : Nat) (gs : List Con) where
  | done (r : Reply n gs) (fuel : Nat)
  | go (st : State) (fuel : Nat)

/-- As in step M30. -/
def before (n : Nat) (gs : List Con) (limit fuel : Nat) (st : State) : Before n gs :=
  match (start n st.facts).settle fuel with
  | (.spent, fuel) => .done (.stopped .pivots) fuel
  | (.clash t r, fuel) => .done (match push n gs st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
    | some (lines, s, _) => accept n gs (pruned ⟨lines, s⟩)
    | none => .stopped (.refused none)) fuel
  | (.reached t, fuel) => match (t.corner n).bind (tryPoint n gs) with
    | some r => .done r fuel
    | none => match bounds n gs limit (List.range n) fuel t st with
      | (.inl r, fuel) => .done r fuel
      | (.inr st', fuel) => .go st' fuel

/-- What step M30 does with a cut. -/
def keep (n : Nat) (gs : List Con) (limit : Nat) (st : State) (c : Cut) : State := st.add n gs limit c.1 fun _ => c.2

/-- What the rounds leave: the reply, then what is left of rounds, steps and divisors, and the number of facts. -/
structure Rest (n : Nat) (gs : List Con) where
  reply : Reply n gs
  rounds : Nat
  fuel : Nat
  allow : Nat
  facts : Nat
  missed : Option Missed

/-- The rounds. `missed` is the first divisor that was missed so far. -/
def rounds (n : Nat) (gs : List Con) (limit : Nat) : (k fuel allow : Nat) → Option Missed → State → Rest n gs
  | 0, fuel, allow, missed, st => ⟨.stopped .rounds, 0, fuel, allow, st.facts.length, missed⟩
  | k + 1, fuel, allow, missed, st => match before n gs limit fuel st with
    | .done r fuel => ⟨r, k + 1, fuel, allow, st.facts.length, missed⟩
    | .go st' fuel =>
      let (st', allow, m) := walk (keep n gs limit) st.facts allow st'
      let missed := missed <|> m
      if st'.facts.length = st.facts.length then ⟨.stopped (if st'.full then .facts else .closed), k + 1, fuel, allow, st.facts.length, missed⟩
      else rounds n gs limit k fuel allow missed st'

/-- The guards as facts. -/
def initial (gs : List Con) : State := ⟨[], gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k)), false⟩

/-- **The finder**, for `n` unknowns and the rows `gs`. -/
def find (lim : Limits) (n : Nat) (gs : List Con) : Found n gs × Work :=
  let e := rounds n gs lim.facts lim.rounds lim.pivots lim.divisors none (initial gs)
  (conclude e.reply e.missed, ⟨⟨lim.rounds - e.rounds, lim.pivots - e.fuel, e.facts⟩, lim.divisors - e.allow⟩)

/-! ## The cuts are step M30's -/

section Walk

variable {σ : Type} {f : σ → Cut → σ}

/-- The part of step M30's list that belongs to one fact, from `d` on. -/
def cutsFrom (s : Src) (r : Row) (d todo : Nat) : List Cut := (List.range' d todo).map (cut s r)

theorem cuts_cons (s : Src) (r : Row) (facts : List (Src × Row)) : cuts ((s, r) :: facts) = cutsFrom s r 2 (largest r - 1) ++ cuts facts := by
  show _ ++ cuts facts = _
  congr 1
  rw [cutsFrom, List.range'_eq_map_range, List.map_map]
  exact List.map_congr_left fun i _ => by simp only [Function.comp, cut, Nat.add_comm 2 i]

theorem cutsFrom_length (s : Src) (r : Row) (d todo : Nat) : (cutsFrom s r d todo).length = todo := by simp [cutsFrom]

theorem divisors_eq (s : Src) (r : Row) (allow todo d : Nat) (st : σ) :
    (divisors f s r allow todo d st).1 = ((cutsFrom s r d todo).take allow).foldl f st ∧
    (divisors f s r allow todo d st).2.1 = allow - todo ∧
    ((divisors f s r allow todo d st).2.2 = none ↔ todo ≤ allow) := by
  induction allow generalizing todo d st with
  | zero => cases todo <;> simp [divisors, cutsFrom]
  | succ allow ih => cases todo with
    | zero => simp [divisors, cutsFrom]
    | succ todo =>
      have h := ih todo (d + 1) (f st (cut s r d))
      rw [divisors]
      exact ⟨by rw [h.1]; simp [cutsFrom, List.range'_succ], by rw [h.2.1]; omega, h.2.2.trans ⟨Nat.succ_le_succ, Nat.le_of_succ_le_succ⟩⟩

/-- The three claims below, together. -/
theorem walk_spec (facts : List (Src × Row)) (allow : Nat) (st : σ) :
    (walk f facts allow st).1 = ((cuts facts).take allow).foldl f st ∧
    (walk f facts allow st).2.1 = allow - (cuts facts).length ∧
    ((walk f facts allow st).2.2 = none ↔ (cuts facts).length ≤ allow) := by
  induction facts generalizing allow st with
  | nil => simp [walk, cuts]
  | cons x facts ih =>
    obtain ⟨s, r⟩ := x
    obtain ⟨h1, h2, h3⟩ := divisors_eq (f := f) s r allow (largest r - 1) 2 st
    rw [walk, cuts_cons, List.take_append, List.foldl_append, List.length_append, cutsFrom_length, ← h1]
    generalize divisors f s r allow (largest r - 1) 2 st = e at h1 h2 h3 ⊢
    obtain ⟨st', left, m⟩ := e
    cases m with
    | none =>
      have h := ih left st'
      dsimp only at h2 ⊢
      rw [h2] at h
      have := h3.mp rfl
      clear h3
      obtain ⟨g1, g2, g3⟩ := h
      rw [h2]
      exact ⟨g1, by clear g3; omega, g3.trans ⟨fun _ => by clear g3; omega, fun _ => by clear g3; omega⟩⟩
    | some m =>
      have : ¬ largest r - 1 ≤ allow := fun h => nomatch h3.mpr h
      clear h3
      dsimp only at h2 ⊢
      refine ⟨?_, by omega, nofun, fun _ => by omega⟩
      rw [show allow - (largest r - 1) = 0 by omega]; rfl

/-- **The cuts are the first ones of step M30's list**, as many as the allowance has, in the same order, for each use `f` that is made of them. -/
theorem walk_eq (facts : List (Src × Row)) (allow : Nat) (st : σ) : (walk f facts allow st).1 = ((cuts facts).take allow).foldl f st :=
  (walk_spec facts allow st).1

/-- **A divisor is reported missing exactly if one is.** An allowance that is just enough isn't a stop. -/
theorem walk_missed (facts : List (Src × Row)) (allow : Nat) (st : σ) : (walk f facts allow st).2.2 = none ↔ (cuts facts).length ≤ allow :=
  (walk_spec facts allow st).2.2

theorem walk_left (facts : List (Src × Row)) (allow : Nat) (st : σ) : (walk f facts allow st).2.1 = allow - (cuts facts).length :=
  (walk_spec facts allow st).2.1

end Walk

/-- All cuts that a walk makes. -/
def made (facts : List (Src × Row)) (allow : Nat) : List Cut := (walk (fun cs c => cs ++ [c]) facts allow []).1

/-- **Each cut that is made was paid for**, so there are never more than the allowance. -/
theorem made_length (facts : List (Src × Row)) (allow : Nat) :
    (made facts allow).length + (walk (fun cs c => cs ++ [c]) facts allow []).2.1 = allow := by
  have h : ∀ (cs ds : List Cut), cs.foldl (fun cs c => cs ++ [c]) ds = ds ++ cs := fun cs => by
    induction cs with
    | nil => simp
    | cons c cs ih => intro ds; simp [ih]
  rw [made, walk_eq, walk_left, h, List.nil_append, List.length_take]
  omega

/-! ## Agreement with step M30's finder -/

/-- The divisors that step M30's finder tries from here on. This is a specification: nobody runs it. -/
def needRounds (n : Nat) (gs : List Con) (limit : Nat) : (k fuel : Nat) → State → Nat
  | 0, _, _ => 0
  | k + 1, fuel, st => match before n gs limit fuel st with
    | .done .. => 0
    | .go st' fuel =>
      let st' := (cuts st.facts).foldl (keep n gs limit) st'
      (cuts st.facts).length + if st'.facts.length = st.facts.length then 0 else needRounds n gs limit k fuel st'

/-- One round of step M30's finder, with `before` in it. -/
theorem old_succ (n : Nat) (gs : List Con) (limit k fuel : Nat) (st : State) :
    M30Bound.rounds n gs limit (k + 1) fuel st = match before n gs limit fuel st with
      | .done r fuel => (r, k + 1, fuel, st.facts.length)
      | .go st' fuel =>
        let st' := (cuts st.facts).foldl (keep n gs limit) st'
        if st'.facts.length = st.facts.length then (.stopped (if st'.full then .facts else .closed), k + 1, fuel, st.facts.length)
        else M30Bound.rounds n gs limit k fuel st' := by
  rw [M30Bound.rounds, before]
  generalize (start n st.facts).settle fuel = c
  obtain ⟨c, fuel⟩ := c
  cases c with
  | spent | clash => rfl
  | reached t =>
    dsimp only
    generalize (t.corner n).bind (tryPoint n gs) = p
    cases p with
    | some r => rfl
    | none =>
      dsimp only
      generalize bounds n gs limit (List.range n) fuel t st = b
      obtain ⟨b, fuel⟩ := b
      cases b <;> rfl

/-- What was missed stays missed. -/
theorem rounds_some (limit k fuel allow : Nat) (m : Missed) (st : State) : (rounds n gs limit k fuel allow (some m) st).missed = some m := by
  induction k generalizing fuel allow st with
  | zero => rfl
  | succ k ih =>
    rw [rounds]
    split
    · rfl
    · dsimp only
      split
      · rfl
      · exact ih ..

theorem rounds_enough (limit k fuel allow : Nat) (st : State) (h : needRounds n gs limit k fuel st ≤ allow) :
    let e := rounds n gs limit k fuel allow none st
    (e.reply, e.rounds, e.fuel, e.facts) = M30Bound.rounds n gs limit k fuel st ∧ e.missed = none ∧ e.allow = allow - needRounds n gs limit k fuel st := by
  induction k generalizing fuel allow st with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rw [needRounds] at h
    rw [old_succ, rounds, needRounds]
    generalize before n gs limit fuel st = b at h ⊢
    cases b with
    | done r fuel => exact ⟨rfl, rfl, rfl⟩
    | go st' fuel =>
      dsimp only at h ⊢
      have hw := walk_spec (f := keep n gs limit) st.facts allow st'
      rw [List.take_of_length_le (by omega)] at hw
      generalize walk (keep n gs limit) st.facts allow st' = w at hw ⊢
      obtain ⟨st'', left, m⟩ := w
      obtain ⟨h1, h2, h3⟩ := hw
      dsimp only at h1 h2 h3 ⊢
      cases h3.mpr (by omega)
      subst h1 h2
      split
      · exact ⟨rfl, rfl, rfl⟩
      · rename_i hs
        rw [ite_eq_right hs] at h
        obtain ⟨g1, g2, g3⟩ := ih fuel (allow - (cuts st.facts).length) ((cuts st.facts).foldl (keep n gs limit) st') (by omega)
        exact ⟨g1, g2, g3.trans (Nat.sub_sub ..)⟩

theorem rounds_short (limit k fuel allow : Nat) (st : State) (h : allow < needRounds n gs limit k fuel st) :
    (rounds n gs limit k fuel allow none st).missed.isSome = true := by
  induction k generalizing fuel allow st with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    rw [needRounds] at h
    rw [rounds]
    generalize before n gs limit fuel st = b at h ⊢
    cases b with
    | done r fuel => exact absurd h (Nat.not_lt_zero _)
    | go st' fuel =>
      dsimp only at h ⊢
      have hw := walk_spec (f := keep n gs limit) st.facts allow st'
      generalize walk (keep n gs limit) st.facts allow st' = w at hw ⊢
      obtain ⟨st'', left, m⟩ := w
      obtain ⟨h1, h2, h3⟩ := hw
      dsimp only at h1 h2 h3 ⊢
      cases m with
      | some m =>
        split
        · rfl
        · show (rounds n gs limit k fuel left (some m) st'').missed.isSome = true
          rw [rounds_some]; rfl
      | none =>
        have hle := h3.mp rfl
        rw [List.take_of_length_le hle] at h1
        subst h1 h2
        split
        · rename_i hs; rw [ite_eq_left hs] at h; omega
        · rename_i hs; rw [ite_eq_right hs] at h; exact ih _ _ _ (by omega)

/-- **How many divisors step M30's finder tries** on these rows. -/
def need (lim : Limits) (n : Nat) (gs : List Con) : Nat := needRounds n gs lim.facts lim.rounds lim.pivots (initial gs)

/-- **With an allowance that suffices, the two finders agree**: the same reply with the same evidence, after the same work. -/
theorem find_enough {lim : Limits} (h : need lim n gs ≤ lim.divisors) :
    find lim n gs = (.replied (M30Bound.find lim.old n gs).1, ⟨(M30Bound.find lim.old n gs).2, need lim n gs⟩) := by
  obtain ⟨h1, h2, h3⟩ := rounds_enough lim.facts lim.rounds lim.pivots lim.divisors (initial gs) h
  have hf : M30Bound.find lim.old n gs = (let (r, k, fuel, facts) := M30Bound.rounds n gs lim.facts lim.rounds lim.pivots (initial gs);
    (r, ⟨lim.rounds - k, lim.pivots - fuel, facts⟩)) := rfl
  rw [hf, ← h1, find]
  dsimp only
  rw [h2, h3]
  have : lim.divisors - (lim.divisors - needRounds n gs lim.facts lim.rounds lim.pivots (initial gs)) = need lim n gs := by
    unfold need at h ⊢; omega
  rw [this]
  generalize Rest.reply _ = r
  cases r <;> rfl

/-- **With less, a stop says that a divisor was missed**, and never that everything was tried. -/
theorem find_short {lim : Limits} (h : lim.divisors < need lim n gs) (why : Stop) : (find lim n gs).1 ≠ .replied (.stopped why) := by
  have hm := rounds_short lim.facts lim.rounds lim.pivots lim.divisors (initial gs) h
  rw [find]
  dsimp only
  generalize rounds n gs lim.facts lim.rounds lim.pivots lim.divisors none (initial gs) = e at hm ⊢
  obtain ⟨r, _, _, _, _, m⟩ := e
  cases m with
  | none => cases hm
  | some m => cases r <;> intro h <;> cases h

/-- The work never passes the allowance. -/
theorem find_work (lim : Limits) : (find lim n gs).2.divisors ≤ lim.divisors := Nat.sub_le ..

/-- **Once the facts are at their limit, a cut changes no fact and no line.** At most it notes that something was left out. So the rest of the walk is work for
nothing (doc/reports/REPORT-M46.md, P1). -/
theorem keep_full {limit : Nat} {st : State} (c : Cut) (h : limit ≤ st.facts.length) :
    (keep n gs limit st c).facts = st.facts ∧ (keep n gs limit st c).lines = st.lines := by
  unfold keep State.add
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

theorem keep_full_all {limit : Nat} (cs : List Cut) {st : State} (h : limit ≤ st.facts.length) :
    (cs.foldl (keep n gs limit) st).facts = st.facts ∧ (cs.foldl (keep n gs limit) st).lines = st.lines := by
  induction cs generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    have h1 := keep_full (n := n) (gs := gs) c h
    have h2 := ih (st := keep n gs limit st c) (by rw [h1.1]; exact h)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-! ## What an answer says -/

def Found.excludes : Found n gs → Bool
  | .replied r => r.excludes
  | .short .. => false

def Found.solves : Found n gs → Bool
  | .replied r => r.solves
  | .short .. => false

theorem Found.unsolvable {r : Found n gs} (h : r.excludes = true) (y : List Nat) : ¬ Sol gs y := by
  cases r with
  | replied r => exact Reply.unsolvable h y
  | short => cases h

theorem Found.solvable {r : Found n gs} (h : r.solves = true) : ∃ y : List Nat, y.length = n ∧ Sol gs y := by
  cases r with
  | replied r => exact Reply.solvable h
  | short => cases h

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {lim : Limits}

/-- The finder on the guards of a request, for any value. -/
def seek (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) : Found (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 × Work := find lim _ _

/-- The finder on the rows of one requested value. -/
def seekValue (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Found (valueSystem ρ e v).1 (valueSystem ρ e v).2 × Work := find lim _ _

/-- **An exclusion is one of the original term**, whatever the allowance was. -/
theorem seek_excl (h : (seek lim ρ e).1.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  Found.unsolvable h y hy

theorem seekValue_excl (h : (seekValue lim ρ e v).1.excludes = true) (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨y, _, hy⟩ := valueSystem_sol hv hd
  Found.unsolvable h y hy

/-- **A point is a result**, in the grammar of step M26. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek lim ρ e).1.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Found.solvable h)

end Request

end Cleap.Bridge.M46Allow
