import Cleap.Bridge.M57Bits

/-!
# Cleap.Bridge.M76Loop: a limit on the numbers of a whole run of the simplex method (step M76)

doc/TASK-LEAN-AFTER-754.md M76; doc/reports/REPORT-M76.md; `scripts/m76`.

Step M57 checks each pivot and each comparison of ratios before it is done. Nothing checks the table that a round starts with, so its numbers can have any
length, and a round that needs no pivot never notices. Here the starting table of each round is checked too. Then **every table of the run** is within the
limit, and not only the products (`find_covered`): a table is a starting one, or the result of a pivot that was allowed on a table within the limit.

* `Meter`: the limit, and what is noted of each table at the start of a round and of each operation.
* `solve`: from facts to a corner, with an allowance of digits and a number of pivots.
* `find`: step M30's finder on it. `find_same`: a reply is the one of step M30, with the same work. `find_m57`: step M57 gives it too.
  `find_more`: a higher limit keeps it.
* `corner_fits`, `parts_fits`: what is read off a table within the limit is within the limit: the corner, and the multipliers of a sum.

**Outside** the limit are the sums that make a fact and their check (`State.add`, `push`, `accept`), the test of a point on the rows (`tryPoint`), and the
number of divisors. A stop at the limit says nothing about the rows.

An experiment: no rule, table or default changes, and the steps M30 and M57 are imported as they are.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M76Loop

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound hiding find seek seekValue seek_excl seekValue_excl seek_result bounds rounds
open Cleap.Bridge.M57Bits hiding find seek seekValue seek_excl seekValue_excl seek_result find_same find_more

/-! ## The limit -/

/-- Why a run stopped at the limit. -/
inductive Halt where
  /-- The table that a round starts with has a number of so many digits. -/
  | start (size : Nat)
  /-- Step M57's stop before an operation. -/
  | step (h : M57Bits.Halt)
  deriving DecidableEq, Repr

/-- Step M57's gauge, which also notes the tables that the rounds start with. -/
structure Meter (σ : Type) extends Gauge σ where
  begin : Tab → σ → σ

abbrev Run (σ α : Type) := Except (Halt × σ) (α × σ)

def lift {σ α : Type} : M57Bits.Run σ α → Run σ α
  | .ok r => .ok r
  | .error (h, s) => .error (.step h, s)

variable {σ : Type}

/-- **The check of a starting table**, before anything is done with it. -/
def Meter.enter (g : Meter σ) (t : Tab) (s : σ) : Run σ Unit :=
  if Tab.size t ≤ g.digits then .ok ((), g.begin t s) else .error (.start (Tab.size t), s)

/-- **From a table to a corner**, with at most `fuel` pivots and with all numbers within the limit. -/
def Meter.solve (g : Meter σ) (fuel : Nat) (t : Tab) (s : σ) : Run σ (Corner × Nat) :=
  match g.enter t s with
  | .error e => .error e
  | .ok (_, s) => lift (g.settle fuel t s)

variable {n : Nat} {gs : List Con}

/-- Step M30's rounds. **Each one is a restart**: its table is made from the facts, the new ones included, and is checked again. -/
def Meter.rounds (g : Meter σ) (n : Nat) (gs : List Con) (limit : Nat) : Nat → Nat → State → σ → Run σ (Reply n gs × Nat × Nat × Nat)
  | 0, fuel, st, s => .ok ((.stopped .rounds, 0, fuel, st.facts.length), s)
  | k + 1, fuel, st, s =>
    match g.solve fuel (start n st.facts) s with
    | .error e => .error e
    | .ok ((.spent, fuel), s) => .ok ((.stopped .pivots, k + 1, fuel, st.facts.length), s)
    | .ok ((.clash t r, fuel), s) =>
      let reply := match push n gs st.lines (.sum (lowest ((t.den, r.owner) :: t.parts r))) with
        | some (lines, l, _) => accept n gs (pruned ⟨lines, l⟩)
        | none => .stopped (.refused none)
      .ok ((reply, k + 1, fuel, st.facts.length), s)
    | .ok ((.reached t, fuel), s) => match (t.corner n).bind (tryPoint n gs) with
      | some r => .ok ((r, k + 1, fuel, st.facts.length), s)
      | none => match g.bounds n gs limit (List.range n) fuel t st s with
        | .error (h, s) => .error (.step h, s)
        | .ok ((.inl r, fuel), s) => .ok ((r, k + 1, fuel, st.facts.length), s)
        | .ok ((.inr st', fuel), s) =>
          let st' := (cuts st.facts).foldl (fun st (parts, d) => st.add n gs limit parts fun _ => d) st'
          if st'.facts.length = st.facts.length then .ok ((.stopped (if st'.full then .facts else .closed), k + 1, fuel, st.facts.length), s)
          else g.rounds n gs limit k fuel st' s

def initial (gs : List Con) : State := ⟨[], gs.zipIdx.map fun (c, i) => (.row i, (c.cs, c.k)), false⟩

/-- **The finder**, for `n` unknowns and the rows `gs`. A halt is no reply. -/
def find (g : Meter σ) (s : σ) (lim : Limits) (n : Nat) (gs : List Con) : Run σ (Reply n gs × Work) :=
  match g.rounds n gs lim.facts lim.rounds lim.pivots (initial gs) s with
  | .error e => .error e
  | .ok ((r, k, fuel, facts), s) => .ok ((r, ⟨lim.rounds - k, lim.pivots - fuel, facts⟩), s)

/-! ## A reply is the old one -/

section Agreement

variable {τ υ α : Type} {g : Meter σ} {g' : Meter τ} {f : Gauge υ}

/-- A run that ends: with the result `o` of step M30, and so do step M57 and the run with a higher limit. Of a halt nothing is said. -/
def Agrees (r : Run σ α) (o : α) (m : M57Bits.Run υ α) (r' : Run τ α) : Prop :=
  match r with
  | .ok (x, _) => x = o ∧ (∃ s, m = .ok (x, s)) ∧ ∃ s, r' = .ok (x, s)
  | .error _ => True

theorem enter_cases (g : Meter σ) (t : Tab) (s : σ) :
    (Tab.size t ≤ g.digits ∧ g.enter t s = .ok ((), g.begin t s)) ∨ (g.digits < Tab.size t ∧ g.enter t s = .error (.start (Tab.size t), s)) := by
  unfold Meter.enter
  by_cases h : Tab.size t ≤ g.digits
  · exact .inl ⟨h, ite_eq_left h⟩
  · exact .inr ⟨Nat.not_le.mp h, ite_eq_right h⟩

theorem solve_agrees (le : g.digits ≤ g'.digits) (lf : g.digits ≤ f.digits) (fuel : Nat) (t : Tab) (s : σ) (s' : τ) (u : υ) :
    Agrees (g.solve fuel t s) (t.settle fuel) (f.settle fuel t u) (g'.solve fuel t s') := by
  unfold Meter.solve
  rcases enter_cases g t s with ⟨h, e⟩ | ⟨_, e⟩
  · rcases enter_cases g' t s' with ⟨_, e'⟩ | ⟨h', _⟩
    · rw [e, e']
      have a := settle_agrees (g := g.toGauge) (g' := g'.toGauge) le fuel t (g.begin t s) (g'.begin t s')
      have b := settle_agrees (g := g.toGauge) (g' := f) lf fuel t (g.begin t s) u
      dsimp only
      generalize g.settle fuel t (g.begin t s) = r at a b ⊢
      match r, a, b with
      | .error _, _, _ => trivial
      | .ok (x, _), ⟨o, _, a⟩, ⟨_, b⟩ => rw [a]; exact ⟨o, b, _, rfl⟩
    · exact absurd (Nat.le_trans h le) (Nat.not_le.mpr h')
  · rw [e]; trivial

theorem rounds_agrees (le : g.digits ≤ g'.digits) (lf : g.digits ≤ f.digits) (limit : Nat) : ∀ (k fuel : Nat) (st : State) (s : σ) (s' : τ) (u : υ),
    Agrees (g.rounds n gs limit k fuel st s) (M30Bound.rounds n gs limit k fuel st) (f.rounds n gs limit k fuel st u) (g'.rounds n gs limit k fuel st s') := by
  intro k
  induction k with
  | zero => intro fuel st s s' u; exact ⟨rfl, ⟨_, rfl⟩, _, rfl⟩
  | succ k ih =>
    intro fuel st s s' u
    unfold Meter.rounds M30Bound.rounds Gauge.rounds
    dsimp only
    have b := solve_agrees le lf fuel (start n st.facts) s s' u
    generalize g.solve fuel (start n st.facts) s = r at b ⊢
    match r, b with
    | .error _, _ => trivial
    | .ok ((corner, fuel), s₁), ⟨e, ⟨u₁, em⟩, s₂, e'⟩ =>
      rw [← e, em, e']
      cases corner with
      | spent => exact ⟨rfl, ⟨_, rfl⟩, _, rfl⟩
      | clash t r => exact ⟨rfl, ⟨_, rfl⟩, _, rfl⟩
      | reached t =>
        dsimp only
        cases (t.corner n).bind (tryPoint n gs) with
        | some r => exact ⟨rfl, ⟨_, rfl⟩, _, rfl⟩
        | none =>
          dsimp only
          have a := bounds_agrees (n := n) (gs := gs) (g := g.toGauge) (g' := g'.toGauge) le limit (List.range n) fuel t st s₁ s₂
          have b := bounds_agrees (n := n) (gs := gs) (g := g.toGauge) (g' := f) lf limit (List.range n) fuel t st s₁ u₁
          generalize g.bounds n gs limit (List.range n) fuel t st s₁ = r at a b ⊢
          match r, a, b with
          | .error _, _, _ => trivial
          | .ok ((.inl r, fuel), s₁), ⟨e, _, a⟩, ⟨_, _, b⟩ => rw [← e, a, b]; exact ⟨rfl, ⟨_, rfl⟩, _, rfl⟩
          | .ok ((.inr st', fuel), s₁), ⟨e, _, a⟩, ⟨_, _, b⟩ =>
            rw [← e, a, b]
            dsimp only
            generalize (cuts st.facts).foldl _ st' = st''
            by_cases c : st''.facts.length = st.facts.length
            · simp only [c, ↓reduceIte]; exact ⟨rfl, ⟨_, rfl⟩, _, rfl⟩
            · simp only [c, ↓reduceIte]; exact ih ..

theorem find_agrees (le : g.digits ≤ g'.digits) (lf : g.digits ≤ f.digits) (lim : Limits) (n : Nat) (gs : List Con) (s : σ) (s' : τ) (u : υ) :
    Agrees (find g s lim n gs) (M30Bound.find lim n gs) (M57Bits.find f u lim n gs) (find g' s' lim n gs) := by
  unfold find M30Bound.find M57Bits.find
  have b := rounds_agrees (n := n) (gs := gs) le lf lim.facts lim.rounds lim.pivots (initial gs) s s' u
  unfold initial at b ⊢
  generalize g.rounds n gs lim.facts lim.rounds lim.pivots _ s = r at b ⊢
  match r, b with
  | .error _, _ => trivial
  | .ok ((r, k, fuel, facts), s₁), ⟨e, ⟨_, em⟩, _, e'⟩ => rw [← e, em, e']; exact ⟨rfl, ⟨_, rfl⟩, _, rfl⟩

/-- **A reply is the one of step M30**, with the same work. -/
theorem find_same {lim : Limits} {s s₁ : σ} {r : Reply n gs × Work} (h : find g s lim n gs = .ok (r, s₁)) : r = M30Bound.find lim n gs := by
  have := find_agrees (g := g) (g' := g) (f := g.toGauge) (Nat.le_refl _) (Nat.le_refl _) lim n gs s s s
  rw [h] at this
  exact this.1

/-- **Step M57 has it too.** So the new check only takes answers away. -/
theorem find_m57 {lim : Limits} {s s₁ : σ} (u : υ) {r : Reply n gs × Work} (lf : g.digits ≤ f.digits) (h : find g s lim n gs = .ok (r, s₁)) :
    ∃ u₁, M57Bits.find f u lim n gs = .ok (r, u₁) := by
  have := find_agrees (g := g) (g' := g) (f := f) (Nat.le_refl _) lf lim n gs s s u
  rw [h] at this
  exact this.2.1

/-- **A higher limit keeps it.** -/
theorem find_more {lim : Limits} {s s₁ : σ} (s' : τ) {r : Reply n gs × Work} (le : g.digits ≤ g'.digits) (h : find g s lim n gs = .ok (r, s₁)) :
    ∃ s₂, find g' s' lim n gs = .ok (r, s₂) := by
  have := find_agrees (g := g) (g' := g') (f := g.toGauge) le (Nat.le_refl _) lim n gs s s' s
  rw [h] at this
  exact this.2.2

end Agreement

/-! ## Every table is within the limit -/

/-- What a run has worked with. -/
inductive Event where
  | start (t : Tab)
  | op (o : Op)

def tableOf : Op → Tab
  | .pivot t _ _ => t
  | .ratio t _ => t

/-- **Every number that is covered**: a table, what an operation makes on the way, and the table that a pivot leaves. -/
def Event.numbers : Event → List Int
  | .start t => Tab.all t
  | .op (.pivot t p q) => Tab.all t ++ (Op.pivot t p q).touched ++ Tab.all (t.pivot p q)
  | .op (.ratio t q) => Tab.all t ++ (Op.ratio t q).touched

/-- Notes everything. -/
def Meter.all (digits : Nat) : Meter (List Event) := ⟨⟨digits, fun o s => .op o :: s⟩, fun t s => .start t :: s⟩

/-- Notes nothing. -/
def Meter.plain (digits : Nat) : Meter Unit := ⟨⟨digits, fun _ s => s⟩, fun _ s => s⟩

def Covered (d : Nat) (es : List Event) : Prop := ∀ e ∈ es, ∀ z ∈ e.numbers, len z ≤ d

theorem Covered.cons {d : Nat} {e : Event} {es : List Event} (h : ∀ z ∈ e.numbers, len z ≤ d) (hs : Covered d es) : Covered d (e :: es) :=
  fun _ he => (List.mem_cons.mp he).elim (fun k => k ▸ h) (hs _)

/-- What the run has noted, also when it halted. -/
def notes {α : Type} : Run σ α → σ
  | .ok (_, s) => s
  | .error (_, s) => s

section Covering

variable {d : Nat}

theorem ratio_covered {t : Tab} {q : Nat} (h : Tab.size t ≤ d) (k : (Op.ratio t q).need ≤ d) : ∀ z ∈ (Event.op (.ratio t q)).numbers, len z ≤ d := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact longest_le.mp h z hz
  · exact Nat.le_trans (need_fits _ z hz) k

/-- **The step of the induction**: a pivot that is allowed on a table within the limit leaves one within the limit. -/
theorem pivot_covered {t : Tab} {p : Eqn} {q : Nat} (hp : p ∈ t.eqns) (h : Tab.size t ≤ d) (k : (Op.pivot t p q).need ≤ d) :
    (∀ z ∈ (Event.op (.pivot t p q)).numbers, len z ≤ d) ∧ Tab.size (t.pivot p q) ≤ d := by
  have new : Tab.size (t.pivot p q) ≤ d := Nat.le_trans (pivot_size hp) (Nat.max_le.mpr ⟨h, k⟩)
  refine ⟨fun z hz => ?_, new⟩
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · exact longest_le.mp h z hz
    · exact Nat.le_trans (need_fits _ z hz) k
  · exact longest_le.mp new z hz

/-- The table at the end of the first phase, if there is one. -/
def cornerFits (d : Nat) : M57Bits.Run (List Event) (Corner × Nat) → Prop
  | .ok ((.reached t, _), _) | .ok ((.clash t _, _), _) => Tab.size t ≤ d
  | _ => True

def bestFits (d : Nat) : M57Bits.Run (List Event) (Best × Nat) → Prop
  | .ok ((.bounded t _, _), _) | .ok ((.unbounded t, _), _) => Tab.size t ≤ d
  | _ => True

theorem allow_all (o : Op) (s : List Event) :
    (o.need ≤ d ∧ (Meter.all d).allow o s = .ok (.op o :: s)) ∨ (Meter.all d).allow o s = .error (.long o.need, s) := by
  unfold Gauge.allow
  by_cases h : o.need ≤ d
  · exact .inl ⟨h, ite_eq_left h⟩
  · exact .inr (ite_eq_right h)

/-- One step: a halt with the old notes, or the new table within the limit. -/
theorem step_covered {t : Tab} {p : Eqn} {q : Nat} {s : List Event} (hp : p ∈ t.eqns) (h : Tab.size t ≤ d) (hs : Covered d s) :
    (∃ k, (Meter.all d).pivot t p q s = .error (k, s)) ∨
      ∃ s', (Meter.all d).pivot t p q s = .ok (t.pivot p q, s') ∧ Covered d s' ∧ Tab.size (t.pivot p q) ≤ d := by
  unfold Gauge.pivot
  by_cases z : p.entries.getD q 0 = 0
  · rw [ite_eq_left z]; exact .inl ⟨_, rfl⟩
  · rw [ite_eq_right z]
    rcases allow_all (d := d) (.pivot t p q) s with ⟨k, e⟩ | e
    · rw [e]
      have ⟨a, b⟩ := pivot_covered hp h k
      exact .inr ⟨_, rfl, hs.cons a, b⟩
    · rw [e]; exact .inl ⟨_, rfl⟩

theorem settle_covered : ∀ (fuel : Nat) (t : Tab) {s : List Event}, Tab.size t ≤ d → Covered d s →
    Covered d (Run.notes ((Meter.all d).settle fuel t s)) ∧ cornerFits d ((Meter.all d).settle fuel t s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s h hs
    unfold Gauge.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨hs, h⟩
    | some r =>
      dsimp only
      cases t.enters r (· < 0) with
      | none => exact ⟨hs, h⟩
      | some q => exact ⟨hs, trivial⟩
  | succ fuel ih =>
    intro t s h hs
    unfold Gauge.settle
    dsimp only
    generalize e : t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact ⟨hs, h⟩
    | some r =>
      have hr : r ∈ t.eqns := by
        refine foldl_some (P := fun r : Eqn => r ∈ t.eqns) ?_ (b := none) (fun _ h => nomatch h) _ e
        intro b r hr hb a ha
        split at ha
        · exact hb a ha
        · cases b with
          | none => cases ha; exact hr
          | some b =>
            dsimp only at ha
            split at ha
            · cases ha; exact hr
            · exact hb a ha
      dsimp only
      cases t.enters r (· < 0) with
      | none => exact ⟨hs, h⟩
      | some q =>
        dsimp only
        rcases step_covered (q := q) hr h hs with ⟨k, e⟩ | ⟨s', e, hs', h'⟩
        · rw [e]; exact ⟨hs, trivial⟩
        · rw [e]; exact ih _ h' hs'

theorem bound_covered (j : Nat) : ∀ (fuel : Nat) (t : Tab) {s : List Event}, Tab.size t ≤ d → Covered d s →
    Covered d (Run.notes ((Meter.all d).bound j fuel t s)) ∧ bestFits d ((Meter.all d).bound j fuel t s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s h hs
    unfold Gauge.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨hs, h⟩
      | some q =>
        dsimp only
        rcases allow_all (d := d) (.ratio t q) s with ⟨k, e⟩ | e
        · rw [e]
          have hs := hs.cons (ratio_covered h k)
          dsimp only
          generalize t.eqns.foldl _ _ = leaves
          cases leaves with
          | none => exact ⟨hs, h⟩
          | some p => exact ⟨hs, trivial⟩
        · rw [e]; exact ⟨hs, trivial⟩
  | succ fuel ih =>
    intro t s h hs
    unfold Gauge.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact ⟨hs, h⟩
      | some q =>
        dsimp only
        rcases allow_all (d := d) (.ratio t q) s with ⟨k, e⟩ | e
        · rw [e]
          have hs := hs.cons (ratio_covered h k)
          dsimp only
          generalize e : t.eqns.foldl _ _ = leaves
          cases leaves with
          | none => exact ⟨hs, h⟩
          | some p =>
            have hp : p ∈ t.eqns := by
              refine foldl_some (P := fun r : Eqn => r ∈ t.eqns) ?_ (b := none) (fun _ h => nomatch h) _ e
              intro b r hr hb a ha
              split at ha
              · exact hb a ha
              · cases b with
                | none => cases ha; exact hr
                | some b =>
                  dsimp only at ha
                  split at ha
                  · cases ha; exact hr
                  · exact hb a ha
            dsimp only
            rcases step_covered (q := q) hp h hs with ⟨k, e⟩ | ⟨s', e, hs', h'⟩
            · rw [e]; exact ⟨hs, trivial⟩
            · rw [e]; exact ih _ h' hs'
        · rw [e]; exact ⟨hs, trivial⟩

theorem bounds_covered (limit : Nat) : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (st : State) {s : List Event}, Tab.size t ≤ d → Covered d s →
    Covered d (Run.notes ((Meter.all d).bounds n gs limit js fuel t st s)) := by
  intro js
  induction js with
  | nil => intro fuel t st s _ hs; exact hs
  | cons j js ih =>
    intro fuel t st s h hs
    unfold Gauge.bounds
    dsimp only
    have a := bound_covered j fuel t h hs
    generalize (Meter.all d).bound j fuel t s = r at a ⊢
    match r, a with
    | .error _, a => exact a.1
    | .ok ((.spent, _), _), a => exact a.1
    | .ok ((.unbounded t, _), _), a =>
      dsimp only
      cases (t.corner n).bind (tryPoint n gs) with
      | some r => exact a.1
      | none => exact ih _ _ _ a.2 a.1
    | .ok ((.bounded t r, _), _), a =>
      dsimp only
      cases (t.corner n).bind (tryPoint n gs) with
      | some r => exact a.1
      | none => exact ih _ _ _ a.2 a.1

theorem solve_covered (fuel : Nat) (t : Tab) {s : List Event} (hs : Covered d s) :
    Covered d (notes ((Meter.all d).solve fuel t s)) ∧
      ∀ u k s', (Meter.all d).solve fuel t s = .ok ((.reached u, k), s') → Tab.size u ≤ d := by
  unfold Meter.solve
  rcases enter_cases (Meter.all d) t s with ⟨h, e⟩ | ⟨_, e⟩
  · rw [e]
    have a := settle_covered fuel t h (hs.cons (e := .start t) (longest_le.mp h))
    dsimp only
    change Covered d (Run.notes ((Meter.all d).settle fuel t ((Meter.all d).begin t s))) ∧
      cornerFits d ((Meter.all d).settle fuel t ((Meter.all d).begin t s)) at a
    generalize (Meter.all d).settle fuel t ((Meter.all d).begin t s) = r at a ⊢
    match r, a with
    | .error _, a => exact ⟨a.1, fun _ _ _ h => nomatch h⟩
    | .ok ((.reached _, _), _), a => exact ⟨a.1, fun _ _ _ h => by cases h; exact a.2⟩
    | .ok ((.clash .., _), _), a => exact ⟨a.1, fun _ _ _ h => by cases h⟩
    | .ok ((.spent, _), _), a => exact ⟨a.1, fun _ _ _ h => by cases h⟩
  · rw [e]; exact ⟨hs, fun _ _ _ h => nomatch h⟩

theorem rounds_covered (limit : Nat) : ∀ (k fuel : Nat) (st : State) {s : List Event}, Covered d s →
    Covered d (notes ((Meter.all d).rounds n gs limit k fuel st s)) := by
  intro k
  induction k with
  | zero => intro fuel st s hs; exact hs
  | succ k ih =>
    intro fuel st s hs
    unfold Meter.rounds
    dsimp only
    have a := solve_covered fuel (start n st.facts) hs
    generalize (Meter.all d).solve fuel (start n st.facts) s = r at a ⊢
    match r, a with
    | .error _, a => exact a.1
    | .ok ((.spent, _), _), a => exact a.1
    | .ok ((.clash .., _), _), a => exact a.1
    | .ok ((.reached t, fuel), s), a =>
      dsimp only
      cases (t.corner n).bind (tryPoint n gs) with
      | some r => exact a.1
      | none =>
        dsimp only
        have a := bounds_covered (n := n) (gs := gs) limit (List.range n) fuel t st (a.2 _ _ _ rfl) a.1
        change Covered d (Run.notes ((Meter.all d).bounds n gs limit (List.range n) fuel t st s)) at a
        generalize (Meter.all d).bounds n gs limit (List.range n) fuel t st s = r at a ⊢
        match r, a with
        | .error _, a => exact a
        | .ok ((.inl _, _), _), a => exact a
        | .ok ((.inr st', _), _), a =>
          dsimp only
          generalize (cuts st.facts).foldl _ st' = st''
          by_cases c : st''.facts.length = st.facts.length
          · simp only [c, ↓reduceIte]; exact a
          · simp only [c, ↓reduceIte]; exact ih _ _ a

end Covering

/-- **The guarantee for a whole run**, whether it ends in a reply or at the limit: every table that it works with, the starting ones included, and every number
that a pivot or a comparison of ratios makes has at most so many digits. -/
theorem find_covered (digits : Nat) (lim : Limits) (n : Nat) (gs : List Con) : Covered digits (notes (find (Meter.all digits) [] lim n gs)) := by
  unfold find
  have a := rounds_covered (n := n) (gs := gs) (d := digits) lim.facts lim.rounds lim.pivots (initial gs) (s := []) (fun _ h => nomatch h)
  generalize (Meter.all digits).rounds n gs lim.facts lim.rounds lim.pivots _ [] = r at a ⊢
  match r, a with
  | .error _, a => exact a
  | .ok _, a => exact a

/-- **A starting table over the limit is refused**, however little work there is, and nothing is noted. -/
theorem solve_refused {g : Meter σ} {fuel : Nat} {t : Tab} {s : σ} (h : g.digits < Tab.size t) : g.solve fuel t s = .error (.start (Tab.size t), s) := by
  unfold Meter.solve
  rcases enter_cases g t s with ⟨k, _⟩ | ⟨_, e⟩
  · exact absurd k (Nat.not_le.mpr h)
  · rw [e]

/-! ## What is read off a table -/

/-- **The numbers of the corner** are no longer than the table. -/
theorem corner_fits {t : Tab} {n : Nat} {y : List Nat} (h : t.corner n = some y) : ∀ v ∈ y, len v ≤ Tab.size t := by
  intro v hv
  unfold Tab.corner at h
  have ⟨j, _, e⟩ : ∃ j ∈ List.range n, (match t.eqns.find? (·.owner == .unknown j) with
      | some r => if r.const % t.den = 0 then some (r.const / t.den).toNat else none
      | none => some 0) = some v := by
    revert hv
    generalize List.range n = js at h ⊢
    induction js generalizing y with
    | nil => cases h; exact fun hv => nomatch hv
    | cons j js ih =>
      rw [List.mapM_cons] at h
      have ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      have ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      intro hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨j, List.mem_cons_self .., ha⟩
      · have ⟨i, hi, e⟩ := ih hys hv
        exact ⟨i, List.mem_cons_of_mem _ hi, e⟩
  split at e
  · next r hr =>
    split at e
    · cases e
      have : r.const ∈ Tab.all t := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, List.mem_of_find?_eq_some hr, List.mem_cons_self ..⟩)
      refine Nat.le_trans (len_mono ?_) (Nat.le_trans (len_div r.const t.den) (le_longest this))
      omega
    · cases e
  · cases e; exact Nat.zero_le _

/-- **The multipliers of the sum** that an equation stands for are no longer than the table. -/
theorem parts_fits {t : Tab} {r : Eqn} (hr : r ∈ t.eqns) : ∀ p ∈ t.parts r, len p.1 ≤ Tab.size t := fun _ hp =>
  le_longest (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_of_mem _ (List.of_mem_zip (List.mem_filter.mp hp).1).1⟩))

/-! ## What a reply says of the original term -/

/-- The reply, if there is one. -/
def reply? : Run σ (Reply n gs × Work) → Option (Reply n gs)
  | .ok ((r, _), _) => some r
  | .error _ => none

def excludes (r : Run σ (Reply n gs × Work)) : Bool := (reply? r).any Reply.excludes
def solves (r : Run σ (Reply n gs × Work)) : Bool := (reply? r).any Reply.solves

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {lim : Limits} {digits : Nat}

/-- The finder on the guards of a request, for any value. -/
def seek (digits : Nat) (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) : Run Unit (Reply (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 × Work) :=
  find (Meter.plain digits) () lim _ _

/-- The finder on the rows of one requested value. -/
def seekValue (digits : Nat) (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Run Unit (Reply (valueSystem ρ e v).1 (valueSystem ρ e v).2 × Work) :=
  find (Meter.plain digits) () lim _ _

theorem same_flag {f : Reply n gs → Bool} {g : Meter σ} {s : σ} {r : Run σ (Reply n gs × Work)} (hr : r = find g s lim n gs)
    (h : (reply? r).any f = true) : f (M30Bound.find lim n gs).1 = true := by
  match r, h with
  | .ok ((r, w), s'), h => rw [← find_same hr.symm]; exact h

/-- **An exclusion is one of the original term.** A halt is none, since `excludes` is false there. -/
theorem seek_excl (h : excludes (seek digits lim ρ e) = true) : Cleap.Bridge.AbsRules.Excl ρ e := M30Bound.seek_excl (same_flag rfl h)

theorem seekValue_excl (h : excludes (seekValue digits lim ρ e v) = true) (hv : Total v) : ¬ Derives ρ e v := M30Bound.seekValue_excl (same_flag rfl h) hv

/-- A point is a result, in the grammar of step M26. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : solves (seek digits lim ρ e) = true) : ∃ v, Total v ∧ Derives ρ e v :=
  M30Bound.seek_result hg (same_flag rfl h)

end Request

end Cleap.Bridge.M76Loop
