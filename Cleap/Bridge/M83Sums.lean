import Cleap.Bridge.M63Joined
import Cleap.Bridge.M66Find

/-!
# Cleap.Bridge.M83Sums: step M63's search with checks before both kinds of sum (step M83, an experiment)

doc/TASK-LEAN-AFTER-754.md M83; doc/reports/REPORT-M83.md. The search makes sums of rows in two places: in its rounds, for new facts, and at the end, where the
table has a contradiction. Here each sum's numbers are estimated before it is made (step M66), with one limit for the rounds and one for the last sum.

* `Engine`, `Engine.rounds`: one search for both halves of step M63's finder. A contradiction is handed over **before** its sum is made (`Met.clash`).
  `opening_eq`, `rounds_eq`: with the sum made as before, the halves are step M63's.
* `cutBits`, `cut_loads`, `cut_width`: a cut is estimated from its fact alone, and that is safe. It can be one bit longer than the fact.
* `gated`: the check before the sums of the rounds. `gated_follows`: where nothing is refused, nothing changes. `gated_stuck`: step M63's early stop stays right.
* `finish`: the last sum and the replay by the check. `finish_said`: **a replay that is completed agrees with step M63's**. `Halt` keeps the reasons apart.
* `find_same`, `find_work`: where nothing was refused, this is step M63's finder. `final_more`: **a larger limit for the last sum alone loses no answer**.
* `seek_excl`, `seekValue_excl`, `seek_result`: what the answers say of the original term, for all limits.

**Without a limit here**: the numbers in the simplex tables, the common divisor of their multipliers (`lowest`), the points that are tried, the request itself, and
the number of sums that the check makes again. **Nothing here is trusted**, and no rule, table or command reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M83Sums

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Stop Tab start push accept pruned lowest tryPoint)
open Cleap.Bridge.M41Pair (Direction directions objective common)
open Cleap.Bridge.M46Allow (Cut largest)
open Cleap.Bridge.M63Joined (Left walk stuck or_none)
open Cleap.Bridge.M66Width
open Cleap.Bridge.M66Find (needSum need)

/-! ## One search for both halves -/

/-- What a sum is for. -/
inductive Place where
  /-- The upper bound of an unknown. -/
  | bound (unknown : Nat)
  /-- The upper bound of a sum of unknowns. -/
  | sum (dir : Direction)
  /-- A fact divided by this number. -/
  | cut (divisor : Nat)
  /-- The last sum of a derivation. -/
  | final
  /-- A sum of the finished derivation, made again by its check. -/
  | replay
  deriving DecidableEq, Repr

/-- What the rounds need to know of a state. The two halves of step M63's search differ in nothing else (`opening_eq`, `rounds_eq`). -/
structure Engine (σ : Type) where
  lines : σ → List Line
  facts : σ → List (Src × Row)
  add : σ → Place → List (Int × Src) → (Row → Nat) → σ
  dirs : List Direction
  /-- No divisor can change anything from here on. -/
  idle : σ → Bool
  /-- A round brought no new fact: its end and its start. -/
  same : σ → σ → Bool
  /-- Why the search ends after such a round. Nothing is the limit of the archive. -/
  quiet : σ → Option Stop

/-- How the rounds end. A contradiction in the table is handed over as the terms of the last sum, **which isn't made yet**. -/
inductive Met (n : Nat) (gs : List Con) where
  | reply (r : Reply n gs)
  | clash (parts : List (Int × Src))
  | archive

structure End (n : Nat) (gs : List Con) (σ : Type) where
  met : Met n gs
  rounds : Nat
  pivots : Nat
  divisors : Nat
  left : Option Left
  /-- The state when the last round began, and at the end. -/
  enter : σ
  last : σ

def End.map {n : Nat} {gs : List Con} {σ τ : Type} (f : σ → τ) (e : End n gs σ) : End n gs τ :=
  ⟨e.met, e.rounds, e.pivots, e.divisors, e.left, f e.enter, f e.last⟩

namespace Engine

variable {σ : Type} (E : Engine σ) (n : Nat) (gs : List Con)

def cut (st : σ) (c : Cut) : σ := E.add st (.cut c.2) c.1 fun _ => c.2

def bounds : List Nat → Nat → Tab → σ → Option (Reply n gs) × Nat × σ
  | [], fuel, _, st => (none, fuel, st)
  | j :: js, fuel, t, st =>
    let next := fun (t : Tab) (st : σ) (fuel : Nat) => match (t.corner n).bind (tryPoint n gs) with
      | some r => (some r, fuel, st)
      | none => bounds js fuel t st
    match t.bound j fuel with
    | (.spent, fuel) => (some (.stopped .pivots), fuel, st)
    | (.unbounded t, fuel) => next t st fuel
    | (.bounded t r, fuel) => next t (E.add st (.bound j) (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat) fuel

def sums : List Direction → Nat → Tab → σ → Option (Reply n gs) × Nat × σ
  | [], fuel, _, st => (none, fuel, st)
  | dir :: dirs, fuel, t, st =>
    let next := fun (t : Tab) (st : σ) (fuel : Nat) =>
      let t := { t with eqns := t.eqns.filter (·.owner != .unknown n) }
      match (t.corner n).bind (tryPoint n gs) with
      | some r => (some r, fuel, st)
      | none => sums dirs fuel t st
    match ({ t with eqns := t.eqns ++ [objective n t dir] } : Tab).bound n fuel with
    | (.spent, fuel) => (some (.stopped .pivots), fuel, st)
    | (.unbounded t, fuel) => next t st fuel
    | (.bounded t r, fuel) => next t (E.add st (.sum dir) (lowest (t.parts r)) common) fuel

def rounds : (k fuel allow : Nat) → Option Left → σ → End n gs σ
  | 0, fuel, allow, left, st => ⟨.reply (.stopped .rounds), 0, fuel, allow, left, st, st⟩
  | k + 1, fuel, allow, left, st =>
    match (start n (E.facts st)).settle fuel with
    | (.spent, fuel) => ⟨.reply (.stopped .pivots), k + 1, fuel, allow, left, st, st⟩
    | (.clash t r, fuel) => ⟨.clash (lowest ((t.den, r.owner) :: t.parts r)), k + 1, fuel, allow, left, st, st⟩
    | (.reached t, fuel) => match (t.corner n).bind (tryPoint n gs) with
      | some r => ⟨.reply r, k + 1, fuel, allow, left, st, st⟩
      | none => match E.bounds n gs (List.range n) fuel t st with
        | (some r, fuel, st') => ⟨.reply r, k + 1, fuel, allow, left, st, st'⟩
        | (none, fuel, st') => match E.sums n gs E.dirs fuel t st' with
          | (some r, fuel, st') => ⟨.reply r, k + 1, fuel, allow, left, st, st'⟩
          | (none, fuel, st') =>
            let w := walk E.idle E.cut (E.facts st) allow st'
            if E.same w.1 st then ⟨(E.quiet w.1).elim .archive fun s => .reply (.stopped s), k + 1, fuel, w.2.1, left <|> w.2.2, st, w.1⟩
            else rounds k fuel w.2.1 (left <|> w.2.2) w.1

end Engine

/-! ## Two searches that go together -/

/-- `F` is `E` seen through `π`, as long as `ok` holds. What isn't ok stays so. -/
structure Follows {σ τ : Type} (E : Engine σ) (F : Engine τ) (π : σ → τ) (ok : σ → Prop) : Prop where
  add : ∀ a p ps d, ok (E.add a p ps d) → ok a ∧ π (E.add a p ps d) = F.add (π a) p ps d
  facts : ∀ a, E.facts a = F.facts (π a)
  dirs : E.dirs = F.dirs
  idle : ∀ a, E.idle a = F.idle (π a)
  same : ∀ a b, E.same a b = F.same (π a) (π b)
  quiet : ∀ a, E.quiet a = F.quiet (π a)

section Follow

variable {σ τ : Type} {E : Engine σ} {F : Engine τ} {π : σ → τ} {ok : σ → Prop} (H : Follows E F π ok) {n : Nat} {gs : List Con}
include H

theorem bounds_follows : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a : σ), ok (E.bounds n gs js fuel t a).2.2 →
    ok a ∧ F.bounds n gs js fuel t (π a) = ((E.bounds n gs js fuel t a).1, (E.bounds n gs js fuel t a).2.1, π (E.bounds n gs js fuel t a).2.2)
  | [], _, _, _, h => ⟨h, rfl⟩
  | j :: js, fuel, t, a, h => by
    rw [Engine.bounds] at h
    rw [Engine.bounds, Engine.bounds]
    generalize t.bound j fuel = b at h ⊢
    obtain ⟨b, fuel⟩ := b
    cases b with
    | spent => exact ⟨h, rfl⟩
    | unbounded t =>
      dsimp only at h ⊢
      generalize (t.corner n).bind (tryPoint n gs) = p at h ⊢
      cases p with
      | some => exact ⟨h, rfl⟩
      | none => exact bounds_follows js fuel t a h
    | bounded t r =>
      dsimp only at h ⊢
      generalize (t.corner n).bind (tryPoint n gs) = p at h ⊢
      cases p with
      | some =>
        have := H.add _ _ _ _ h
        exact ⟨this.1, by dsimp only; rw [this.2]⟩
      | none =>
        have h1 := bounds_follows js fuel t _ h
        have := H.add _ _ _ _ h1.1
        exact ⟨this.1, by dsimp only; rw [← this.2]; exact h1.2⟩

theorem sums_follows : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (a : σ), ok (E.sums n gs ds fuel t a).2.2 →
    ok a ∧ F.sums n gs ds fuel t (π a) = ((E.sums n gs ds fuel t a).1, (E.sums n gs ds fuel t a).2.1, π (E.sums n gs ds fuel t a).2.2)
  | [], _, _, _, h => ⟨h, rfl⟩
  | dir :: ds, fuel, t, a, h => by
    rw [Engine.sums] at h
    rw [Engine.sums, Engine.sums]
    generalize ({ t with eqns := t.eqns ++ [objective n t dir] } : Tab).bound n fuel = b at h ⊢
    obtain ⟨b, fuel⟩ := b
    cases b with
    | spent => exact ⟨h, rfl⟩
    | unbounded t =>
      dsimp only at h ⊢
      generalize ({ t with eqns := t.eqns.filter (·.owner != .unknown n) } : Tab) = t at h ⊢
      generalize (t.corner n).bind (tryPoint n gs) = p at h ⊢
      cases p with
      | some => exact ⟨h, rfl⟩
      | none => exact sums_follows ds fuel t a h
    | bounded t r =>
      dsimp only at h ⊢
      generalize lowest (t.parts r) = ps at h ⊢
      generalize ({ t with eqns := t.eqns.filter (·.owner != .unknown n) } : Tab) = t at h ⊢
      generalize (t.corner n).bind (tryPoint n gs) = p at h ⊢
      cases p with
      | some =>
        have := H.add _ _ _ _ h
        exact ⟨this.1, by dsimp only; rw [this.2]⟩
      | none =>
        have h1 := sums_follows ds fuel t _ h
        have := H.add _ _ _ _ h1.1
        exact ⟨this.1, by dsimp only; rw [← this.2]; exact h1.2⟩

theorem divisors_follows (s : Src) (r : Row) : ∀ (allow todo d : Nat) (a : σ), ok (M63Joined.divisors E.idle E.cut s r allow todo d a).1 →
    ok a ∧ M63Joined.divisors F.idle F.cut s r allow todo d (π a) =
      (π (M63Joined.divisors E.idle E.cut s r allow todo d a).1, (M63Joined.divisors E.idle E.cut s r allow todo d a).2)
  | _, 0, _, _, h => by unfold M63Joined.divisors at h ⊢; exact ⟨h, rfl⟩
  | 0, _ + 1, _, _, h => ⟨h, by unfold M63Joined.divisors; rw [H.idle]⟩
  | allow + 1, todo + 1, d, a, h => by
    unfold M63Joined.divisors at h ⊢
    rw [← H.idle]
    by_cases hs : E.idle a = true
    · rw [ite_eq_left hs] at h
      rw [ite_eq_left hs, ite_eq_left hs]; exact ⟨h, rfl⟩
    · rw [ite_eq_right hs] at h
      rw [ite_eq_right hs, ite_eq_right hs]
      have h1 := divisors_follows s r allow todo (d + 1) _ h
      have := H.add _ _ _ _ h1.1
      refine ⟨this.1, ?_⟩
      rw [← h1.2]
      exact congrArg _ this.2.symm

theorem walk_follows : ∀ (facts : List (Src × Row)) (allow : Nat) (a : σ), ok (walk E.idle E.cut facts allow a).1 →
    ok a ∧ walk F.idle F.cut facts allow (π a) = (π (walk E.idle E.cut facts allow a).1, (walk E.idle E.cut facts allow a).2)
  | [], _, _, h => ⟨h, rfl⟩
  | (s, r) :: facts, allow, a, h => by
    unfold walk at h ⊢
    have h1 := divisors_follows H s r allow (largest r - 1) 2 a
    generalize M63Joined.divisors E.idle E.cut s r allow (largest r - 1) 2 a = e at h h1 ⊢
    obtain ⟨b, l, m⟩ := e
    cases m with
    | some => have := h1 h; rw [this.2]; exact ⟨this.1, rfl⟩
    | none =>
      have h2 := walk_follows facts l b h
      have := h1 h2.1
      rw [this.2]; exact ⟨this.1, h2.2⟩

theorem rounds_follows : ∀ (k fuel allow : Nat) (left : Option Left) (a : σ), ok (E.rounds n gs k fuel allow left a).last →
    ok a ∧ F.rounds n gs k fuel allow left (π a) = (E.rounds n gs k fuel allow left a).map π
  | 0, _, _, _, _, h => ⟨h, rfl⟩
  | k + 1, fuel, allow, left, a, h => by
    unfold Engine.rounds at h ⊢
    rw [← H.facts, ← H.dirs]
    generalize (start n (E.facts a)).settle fuel = c at h ⊢
    obtain ⟨c, fuel⟩ := c
    cases c with
    | spent => exact ⟨h, rfl⟩
    | clash => exact ⟨h, rfl⟩
    | reached t =>
      dsimp only at h ⊢
      generalize (t.corner n).bind (tryPoint n gs) = p at h ⊢
      cases p with
      | some => exact ⟨h, rfl⟩
      | none =>
        dsimp only at h ⊢
        have hb := bounds_follows H (n := n) (gs := gs) (List.range n) fuel t a
        generalize E.bounds n gs (List.range n) fuel t a = x at h hb ⊢
        obtain ⟨o, f, b⟩ := x
        cases o with
        | some => have := hb h; rw [this.2]; exact ⟨this.1, rfl⟩
        | none =>
          dsimp only at h hb ⊢
          have hs := sums_follows H (n := n) (gs := gs) E.dirs f t b
          generalize E.sums n gs E.dirs f t b = x at h hs ⊢
          obtain ⟨o, f, c⟩ := x
          cases o with
          | some =>
            have h1 := hs h
            have h2 := hb h1.1
            rw [h2.2]; dsimp only; rw [h1.2]; exact ⟨h2.1, rfl⟩
          | none =>
            dsimp only at h hs ⊢
            have hw := walk_follows H (E.facts a) allow c
            generalize walk E.idle E.cut (E.facts a) allow c = w at h hw ⊢
            have ho : ok w.1 := by
              split at h
              · exact h
              · exact (rounds_follows k f _ _ _ h).1
            have h1 := hw ho
            have h2 := hs h1.1
            have h3 := hb h2.1
            refine ⟨h3.1, ?_⟩
            rw [h3.2]; dsimp only
            rw [h2.2]; dsimp only
            rw [h1.2]; dsimp only
            rw [← H.same, ← H.quiet]
            by_cases hn : E.same w.1 a = true
            · rw [ite_eq_left hn, ite_eq_left hn]; rfl
            · rw [ite_eq_right hn] at h
              rw [ite_eq_right hn, ite_eq_right hn]
              exact (rounds_follows k f _ _ _ h).2

end Follow

/-! ## The two halves -/

section Halves

variable (n : Nat) (gs : List Con)

/-- Step M30's facts, with step M63's allowance and early stop. -/
def firstHalf (limit : Nat) (early : M63Joined.Early) : Engine M30Bound.State where
  lines := (·.lines)
  facts := (·.facts)
  add st _ ps d := st.add n gs limit ps d
  dirs := []
  idle := early.test₁ limit
  same a b := a.facts.length = b.facts.length
  quiet st := some (if st.full then .facts else .closed)

/-- Step M51's facts. The facts that a bound names are touched. -/
def secondHalf (lim : M51Retire.Limits) (early : M63Joined.Early) : Engine M51Retire.State where
  lines := (·.lines)
  facts st := st.facts.map M51Retire.Fact.pair
  add st p ps d := match p with
    | .cut _ => st.add lim n gs ps d
    | _ => (st.touch ps).add lim n gs ps d
  dirs := directions {} n
  idle := early.test lim
  same a b := a.added = b.added
  quiet st := if st.spent then none else some (if st.full then .facts else .closed)

variable {n gs}

/-- The last sum as step M63 makes it, without a limit. -/
def shut (lines : List Line) : Met n gs → M51Retire.Found n gs
  | .reply r => .replied r
  | .archive => .archive
  | .clash parts => .replied (match push n gs lines (.sum parts) with
    | some (lines, s, _) => accept n gs (pruned ⟨lines, s⟩)
    | none => .stopped (.refused none))

/-- The common factor of the multipliers doesn't matter for which facts are named. -/
theorem touch_lowest (st : M51Retire.State) (ps : List (Int × Src)) : st.touch (lowest ps) = st.touch ps := by
  have h : ∀ s, (lowest ps).any (·.2 == s) = ps.any (·.2 == s) := by
    intro s
    unfold lowest
    dsimp only
    split
    · rfl
    · rw [List.any_map]; rfl
  unfold M51Retire.State.touch
  simp only [h]

theorem bounds₁_eq {limit : Nat} {early : M63Joined.Early} : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (st : M30Bound.State),
    M30Bound.bounds n gs limit js fuel t st = match (firstHalf n gs limit early).bounds n gs js fuel t st with
      | (some r, fuel, _) => (.inl r, fuel)
      | (none, fuel, st) => (.inr st, fuel)
  | [], _, _, _ => rfl
  | j :: js, fuel, t, st => by
    rw [Engine.bounds, M30Bound.bounds]
    generalize t.bound j fuel = b
    obtain ⟨b, fuel⟩ := b
    cases b with
    | spent => rfl
    | unbounded t | bounded t =>
      dsimp only
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some => rfl
      | none => exact bounds₁_eq js fuel t _

/-- **The first half is step M63's**, up to the last sum. -/
theorem opening_eq {limit : Nat} {early : M63Joined.Early} : ∀ (k fuel allow : Nat) (left : Option Left) (st : M30Bound.State),
    ((firstHalf n gs limit early).rounds n gs k fuel allow left st |> fun d =>
      (shut d.enter.lines d.met, d.rounds, d.pivots, d.divisors, d.left, d.enter)) =
    (M63Joined.opening n gs limit (early.test₁ limit) k fuel allow left st |> fun e =>
      (.replied e.found, e.rounds, e.pivots, e.divisors, e.left, e.last))
  | 0, _, _, _, _ => rfl
  | k + 1, fuel, allow, left, st => by
    dsimp only
    rw [Engine.rounds, M63Joined.opening, M46Allow.before]
    rw [show (firstHalf n gs limit early).facts st = st.facts from rfl]
    generalize (start n st.facts).settle fuel = c
    obtain ⟨c, fuel⟩ := c
    cases c with
    | spent | clash => rfl
    | reached t =>
      dsimp only
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some => rfl
      | none =>
        dsimp only
        rw [bounds₁_eq (early := early)]
        generalize (firstHalf n gs limit early).bounds n gs (List.range n) fuel t st = x
        obtain ⟨o, f, s⟩ := x
        cases o with
        | some => rfl
        | none =>
          dsimp only
          rw [show (firstHalf n gs limit early).dirs = [] from rfl, Engine.sums]
          dsimp only
          rw [show (firstHalf n gs limit early).cut = M46Allow.keep n gs limit from rfl, show (firstHalf n gs limit early).idle = early.test₁ limit from rfl]
          generalize walk (early.test₁ limit) (M46Allow.keep n gs limit) st.facts allow s = w
          by_cases h : w.1.facts.length = st.facts.length
          · rw [ite_eq_left h, ite_eq_left (show (firstHalf n gs limit early).same w.1 st = true from decide_eq_true h)]; rfl
          · rw [ite_eq_right h, ite_eq_right (show ¬ (firstHalf n gs limit early).same w.1 st = true from fun e => h (of_decide_eq_true e))]
            exact opening_eq k f _ _ _

theorem bounds₂_eq {lim : M51Retire.Limits} {early : M63Joined.Early} : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (st : M51Retire.State),
    M51Retire.bounds lim n gs js fuel t st = (secondHalf n gs lim early).bounds n gs js fuel t st
  | [], _, _, _ => rfl
  | j :: js, fuel, t, st => by
    rw [Engine.bounds, M51Retire.bounds]
    generalize t.bound j fuel = b
    obtain ⟨b, fuel⟩ := b
    cases b with
    | spent => rfl
    | unbounded t =>
      dsimp only
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some => rfl
      | none => exact bounds₂_eq js fuel t _
    | bounded t =>
      dsimp only
      rw [← touch_lowest]
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some => rfl
      | none => exact bounds₂_eq js fuel t _

theorem sums₂_eq {lim : M51Retire.Limits} {early : M63Joined.Early} : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (st : M51Retire.State),
    M51Retire.sums lim n gs ds fuel t st = (secondHalf n gs lim early).sums n gs ds fuel t st
  | [], _, _, _ => rfl
  | dir :: ds, fuel, t, st => by
    rw [Engine.sums, M51Retire.sums]
    generalize ({ t with eqns := t.eqns ++ [objective n t dir] } : Tab).bound n fuel = b
    obtain ⟨b, fuel⟩ := b
    cases b with
    | spent => rfl
    | unbounded t =>
      dsimp only
      generalize ({ t with eqns := t.eqns.filter (·.owner != .unknown n) } : Tab) = t
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some => rfl
      | none => exact sums₂_eq ds fuel t _
    | bounded t =>
      dsimp only
      rw [← touch_lowest]
      generalize ({ t with eqns := t.eqns.filter (·.owner != .unknown n) } : Tab) = t
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some => rfl
      | none => exact sums₂_eq ds fuel t _

/-- **The second half is step M63's**, up to the last sum. -/
theorem rounds_eq {lim : M51Retire.Limits} {early : M63Joined.Early} : ∀ (k fuel allow : Nat) (left : Option Left) (st : M51Retire.State),
    ((secondHalf n gs lim early).rounds n gs k fuel allow left st |> fun d => (shut d.enter.lines d.met, d.rounds, d.pivots, d.divisors, d.left, d.last)) =
    (M63Joined.rounds n gs lim (early.test lim) k fuel allow left st |> fun e => (e.found, e.rounds, e.pivots, e.divisors, e.left, e.last))
  | 0, _, _, _, _ => rfl
  | k + 1, fuel, allow, left, st => by
    dsimp only
    rw [Engine.rounds, M63Joined.rounds]
    rw [show (secondHalf n gs lim early).facts st = st.facts.map M51Retire.Fact.pair from rfl]
    generalize (start n (st.facts.map M51Retire.Fact.pair)).settle fuel = c
    obtain ⟨c, fuel⟩ := c
    cases c with
    | spent | clash => rfl
    | reached t =>
      dsimp only
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some => rfl
      | none =>
        dsimp only
        rw [bounds₂_eq (early := early)]
        generalize (secondHalf n gs lim early).bounds n gs (List.range n) fuel t st = x
        obtain ⟨o, f, s⟩ := x
        cases o with
        | some => rfl
        | none =>
          dsimp only
          rw [sums₂_eq (early := early), show (secondHalf n gs lim early).dirs = directions {} n from rfl]
          generalize (secondHalf n gs lim early).sums n gs (directions {} n) f t s = x
          obtain ⟨o, f, s⟩ := x
          cases o with
          | some => rfl
          | none =>
            dsimp only
            rw [show (secondHalf n gs lim early).cut = M63Joined.keep n gs lim from rfl, show (secondHalf n gs lim early).idle = early.test lim from rfl]
            generalize walk (early.test lim) (M63Joined.keep n gs lim) (st.facts.map M51Retire.Fact.pair) allow s = w
            by_cases h : w.1.added = st.added
            · rw [ite_eq_left h, ite_eq_left (show (secondHalf n gs lim early).same w.1 st = true from decide_eq_true h)]
              show (shut _ (Option.elim (if w.1.spent then _ else _) _ _), _) = (M51Retire.quiet n gs w.1, _)
              unfold M51Retire.quiet
              cases w.1.spent <;> rfl
            · rw [ite_eq_right h, ite_eq_right (show ¬ (secondHalf n gs lim early).same w.1 st = true from fun e => h (of_decide_eq_true e))]
              exact rounds_eq k f _ _ _

end Halves

/-! ## How long a cut gets -/

/-- **An estimate for a cut, from its fact alone.** Where a coefficient is negative, the cut makes it longer by up to one bit (`M83Tests.longer`). -/
def cutBits (r : Row) : Nat := max (size (largest r) + 1) (size r.2.natAbs)

/-- The columns behind the entry `i` of a cut: each has at most one product, a negative one, and before `i` there is none. -/
def Tail (L i : Nat) (cs : List Column) : Prop := ∀ j (h : j < cs.length), (cs[j]).pos = {} ∧ (cs[j]).neg.Within L 1 ∧ (j < i → cs[j] = {})

theorem more_zero (c : Column) (m : Int) : c.more m 0 = c := ite_eq_left (.inr rfl)

theorem moreAll_length (m : Int) : ∀ (r : List Int) (cs : List Column), (moreAll m r cs).length = cs.length
  | [], _ | _ :: _, [] => rfl
  | _ :: r, _ :: cs => congrArg (· + 1) (moreAll_length m r cs)

theorem moreAll_zeros (m : Int) : ∀ (k : Nat) (cs : List Column), moreAll m (List.replicate k 0) cs = cs
  | 0, _ | _ + 1, [] => rfl
  | k + 1, c :: cs => by show c.more m 0 :: _ = _; rw [more_zero, moreAll_zeros m k cs]

/-- A multiple of `0 ≤ y` touches one column. -/
theorem moreAll_unit (m l : Int) : ∀ (n i : Nat) (cs : List Column) (j : Nat) (h : j < (moreAll m (AbsCases.unit n i l) cs).length) (h' : j < cs.length),
    j < n → (moreAll m (AbsCases.unit n i l) cs)[j] = if j = i then (cs[j]).more m l else cs[j]
  | 0, _, _, _, _, _, h => nomatch h
  | _ + 1, _, [], _, _, h, _ => nomatch h
  | n + 1, 0, c :: cs, 0, _, _, _ => rfl
  | n + 1, 0, c :: cs, j + 1, _, h, _ => by
    show (moreAll m (List.replicate n 0) cs)[j]'_ = _
    simp only [moreAll_zeros]
    rw [ite_eq_right (Nat.succ_ne_zero j)]; rfl
  | n + 1, i + 1, c :: cs, 0, _, _, _ => by
    rw [ite_eq_right (Nat.succ_ne_zero i).symm]; exact more_zero c m
  | n + 1, i + 1, c :: cs, j + 1, h, h', hn => by
    have := moreAll_unit m l n i cs j (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h') (Nat.lt_of_succ_lt_succ hn)
    refine Eq.trans this ?_
    by_cases e : j = i
    · rw [ite_eq_left e, ite_eq_left (congrArg (· + 1) e)]; rfl
    · rw [ite_eq_right e, ite_eq_right fun h => e (Nat.succ.inj h)]; rfl

theorem prodSize_one (x : Nat) : prodSize 1 x ≤ size x := by
  unfold prodSize
  split
  · exact Nat.zero_le _
  · refine Nat.le_trans (Nat.min_le_left ..) (Nat.le_of_eq ?_)
    show 0 + size x = size x
    exact Nat.zero_add _

theorem prodSize_one' (x : Nat) : prodSize x 1 ≤ size x := by
  unfold prodSize
  split
  · exact Nat.zero_le _
  · exact Nat.le_trans (Nat.min_le_right ..) (Nat.le_of_eq (Nat.add_zero _))

/-- The terms with the remainders, from the entry `i` on. -/
def remainders (d : Nat) (cs : List Int) (i : Nat) : List (Int × Src) :=
  (cs.zipIdx i).filterMap fun (c, j) => if c % (d : Int) = 0 then none else some (c % (d : Int), .unknown j)

theorem remainders_cons (d : Nat) (c : Int) (cs : List Int) (i : Nat) :
    remainders d (c :: cs) i = if c % (d : Int) = 0 then remainders d cs (i + 1) else (c % (d : Int), .unknown i) :: remainders d cs (i + 1) := by
  unfold remainders
  rw [List.zipIdx_cons, List.filterMap_cons]
  dsimp only
  split
  · rename_i h; split at h
    · rename_i h0; rw [ite_eq_left h0]
    · cases h
  · rename_i h; split at h
    · cases h
    · rename_i h0; cases h; rw [ite_eq_right h0]

theorem tail_loads {n d L : Nat} {look : Src → Except Why Row} (hl : ∀ j, look (.unknown j) = if j < n then .ok (AbsCases.unit n j (-1), 0) else .error (.noUnknown j))
    (hd : 0 < d) (hL : d ≤ 2 ^ L) : ∀ (cs : List Int) (i : Nat), i + cs.length ≤ n →
    ∃ l, loads n look (remainders d cs i) = .ok l ∧ l.coefficients.length = n ∧ l.constant = {} ∧ Tail L i l.coefficients
  | [], i, _ => by
    refine ⟨_, rfl, List.length_replicate, rfl, fun j h => ?_⟩
    have : (List.replicate n ({} : Column))[j] = {} := List.getElem_replicate h
    dsimp only
    rw [this]
    exact ⟨rfl, ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ => rfl⟩
  | c :: cs, i, hi => by
    have hi' : i + 1 + cs.length ≤ n := Nat.le_trans (Nat.le_of_eq (by rw [List.length_cons]; omega)) hi
    obtain ⟨l, h1, h2, h3, h4⟩ := tail_loads hl hd hL cs (i + 1) hi'
    rw [remainders_cons]
    by_cases h0 : c % (d : Int) = 0
    · rw [ite_eq_left h0]
      exact ⟨l, h1, h2, h3, fun j h => ⟨(h4 j h).1, (h4 j h).2.1, fun hj => (h4 j h).2.2 (Nat.lt_succ_of_lt hj)⟩⟩
    · rw [ite_eq_right h0]
      have hp : 0 ≤ c % (d : Int) := Int.emod_nonneg _ (by omega)
      have hlt : c % (d : Int) < d := Int.emod_lt_of_pos _ (by omega)
      have hin : i < n := by omega
      rw [loads, ite_eq_right (Int.not_lt.mpr hp), hl, ite_eq_left hin, h1]
      refine ⟨_, rfl, (moreAll_length ..).trans h2, ?_, fun j h => ?_⟩
      · show l.constant.more _ 0 = _; rw [more_zero, h3]
      · dsimp only at h ⊢
        have hj : j < l.coefficients.length := (moreAll_length ..) ▸ h
        rw [moreAll_unit _ _ _ _ _ _ h hj (h2 ▸ hj)]
        by_cases e : j = i
        · subst e
          rw [ite_eq_left rfl, (h4 j hj).2.2 (Nat.lt_succ_self _)]
          have hc : Column.more {} (c % (d : Int)) (-1) = ⟨{}, Load.more {} (prodSize (c % (d : Int)).natAbs 1)⟩ := by
            unfold Column.more
            rw [ite_eq_right fun h => h.elim h0 nofun]
            dsimp only
            rw [ite_eq_right fun h => absurd (cast h hp : (0 : Int) ≤ -1) (by decide)]
            rfl
          rw [hc]
          refine ⟨rfl, ⟨Nat.max_le.mpr ⟨Nat.zero_le _, Nat.le_trans (prodSize_one' _) (size_le.mpr ?_)⟩, Nat.le_refl 1⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
          omega
        · rw [ite_eq_right e]
          exact ⟨(h4 j hj).1, (h4 j hj).2.1, fun h => (h4 j hj).2.2 (Nat.lt_succ_of_lt h)⟩

theorem foldl_max : ∀ (cs : List Int) (a : Nat), a ≤ cs.foldl (fun m c => max m c.natAbs) a ∧ ∀ c ∈ cs, c.natAbs ≤ cs.foldl (fun m c => max m c.natAbs) a
  | [], _ => ⟨Nat.le_refl _, nofun⟩
  | c :: cs, a => by
    have h := foldl_max cs (max a c.natAbs)
    refine ⟨Nat.le_trans (Nat.le_max_left ..) h.1, fun x hx => ?_⟩
    cases hx with
    | head => exact Nat.le_trans (Nat.le_max_right ..) h.1
    | tail _ hx => exact h.2 x hx

theorem le_largest {r : Row} {c : Int} (h : c ∈ r.1) : c.natAbs ≤ largest r := (foldl_max r.1 0).2 c h

/-- The fact itself goes on top: at most two products in a column. -/
theorem head_bits {L : Nat} : ∀ (r : List Int) (cs : List Column), (∀ c ∈ r, size c.natAbs ≤ L) → (∀ j (h : j < cs.length), (cs[j]).pos = {} ∧ (cs[j]).neg.Within L 1) →
    widest (moreAll 1 r cs) ≤ L + 1
  | _, [], _, _ => by cases ‹List Int› <;> exact Nat.zero_le _
  | [], c :: cs, hr, h => by
    have h0 := h 0 (Nat.zero_lt_succ _)
    have ih := head_bits [] cs nofun fun j hj => h (j + 1) (Nat.succ_lt_succ hj)
    refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨?_, ?_⟩, ih⟩
    · rw [show c.pos = {} from h0.1]; exact Nat.zero_le _
    · exact Nat.le_trans (Load.Within.bits h0.2) (Nat.le_succ L)
  | x :: r, c :: cs, hr, h => by
    have h0 : c.pos = {} ∧ c.neg.Within L 1 := h 0 (Nat.zero_lt_succ _)
    have ih := head_bits r cs (fun c hc => hr c (.tail _ hc)) fun j hj => h (j + 1) (Nat.succ_lt_succ hj)
    refine Nat.max_le.mpr ⟨?_, ih⟩
    have hx : prodSize (1 : Int).natAbs x.natAbs ≤ L := Nat.le_trans (prodSize_one _) (hr x (.head _))
    have two : exponent 2 = 1 := rfl
    have hn := Load.Within.bits h0.2
    have he : exponent 1 = 0 := rfl
    unfold Column.more
    split
    · refine Nat.max_le.mpr ⟨?_, by omega⟩
      rw [h0.1]; exact Nat.zero_le _
    · dsimp only
      split
      · refine Nat.max_le.mpr ⟨?_, by show c.neg.bits ≤ _; omega⟩
        rw [h0.1]
        have := Load.Within.bits (l := Load.more {} (prodSize (1 : Int).natAbs x.natAbs)) (w := L) (k := 1) ⟨Nat.max_le.mpr ⟨Nat.zero_le _, hx⟩, Nat.le_refl _⟩
        dsimp only; omega
      · refine Nat.max_le.mpr ⟨?_, ?_⟩
        · dsimp only; rw [h0.1]; exact Nat.zero_le _
        · have := Load.Within.bits (l := c.neg.more (prodSize (1 : Int).natAbs x.natAbs)) (w := L) (k := 2) ⟨Nat.max_le.mpr ⟨h0.2.1, hx⟩, Nat.succ_le_succ h0.2.2⟩
          dsimp only; omega

/-- **The shortcut for cuts is never below step M66's estimate**, so that estimate needs no making: where the fact is short enough, each number on the way to
the cut is. The divisor is one that the finder tries. -/
theorem cut_loads {gs : List Con} {n d : Nat} {lines : List Line} {before : Nat} {s : Src} {r : Row} (hr : M23Round.find n gs lines before s = .ok r) (hn : r.1.length = n)
    (hd : 0 < d) (hL : d ≤ largest r) : ∃ l, loads n (M23Round.find n gs lines before) (M46Allow.cut s r d).1 = .ok l ∧ l.bits ≤ cutBits r := by
  obtain ⟨l, h1, h2, h3, h4⟩ := tail_loads (n := n) (d := d) (L := size (largest r)) (look := M23Round.find n gs lines before) (fun _ => rfl) hd
    (Nat.le_of_lt (Nat.lt_of_le_of_lt hL (lt_size _))) r.1 0 (by omega)
  have e : (M46Allow.cut s r d).1 = (1, s) :: remainders d r.1 0 := rfl
  rw [e, loads, ite_eq_right (by decide), hr, h1]
  refine ⟨_, rfl, Nat.max_le.mpr ⟨?_, ?_⟩⟩
  · exact Nat.le_trans (head_bits r.1 l.coefficients (fun c hc => size_mono (le_largest hc)) fun j h => ⟨(h4 j h).1, (h4 j h).2.1⟩) (Nat.le_max_left ..)
  · refine Nat.le_trans ?_ (Nat.le_max_right ..)
    dsimp only
    rw [h3]
    have hx := prodSize_one r.2.natAbs
    have h := Load.Within.bits (l := Load.more {} (prodSize (1 : Int).natAbs r.2.natAbs)) (w := size r.2.natAbs) (k := 1) ⟨Nat.max_le.mpr ⟨Nat.zero_le _, hx⟩, Nat.le_refl _⟩
    unfold Column.more
    split
    · exact Nat.zero_le _
    · dsimp only
      split
      · exact Nat.max_le.mpr ⟨h, Nat.zero_le _⟩
      · exact Nat.max_le.mpr ⟨Nat.zero_le _, h⟩

/-- **No number on the way to a cut is longer than the shortcut says**: no product, no running sum, and not the cut. -/
theorem cut_width {gs : List Con} {n d : Nat} {lines : List Line} {before : Nat} {s : Src} {r : Row} (hr : M23Round.find n gs lines before s = .ok r) (hn : r.1.length = n)
    (hd : 0 < d) (hL : d ≤ largest r) : ∀ x ∈ formed n (M23Round.find n gs lines before) (M46Allow.cut s r d).1, size x.natAbs ≤ cutBits r := by
  obtain ⟨l, h1, h2⟩ := cut_loads (gs := gs) hr hn hd hL
  exact fun x hx => Nat.le_trans (formed_size h1 x hx) h2

/-! ## A limit for the sums of the rounds -/

variable {n : Nat} {gs : List Con}

/-- The estimate for one sum: from the fact alone for a cut, and step M66's otherwise. It is 0 where step M23 gives no row, or where no sum is made. -/
def estimate (n : Nat) (gs : List Con) (lines : List Line) (p : Place) (parts : List (Int × Src)) : Nat := match p, parts with
  | .cut _, (_, s) :: _ => match M23Round.find n gs lines lines.length s with
    | .ok r => cutBits r
    | .error _ => 0
  | _, parts => need n gs lines parts

/-- A sum that wasn't made, with its estimate. -/
structure Wide where
  place : Place
  bits : Nat
  deriving DecidableEq, Repr

structure Held (σ : Type) where
  st : σ
  /-- The first sum that wasn't made. -/
  wide : Option Wide := none
  /-- How many weren't made. -/
  refused : Nat := 0

/-- **The preflight check.** A sum whose estimate passes the limit isn't made, and the search goes on without its fact. Without a limit nothing is estimated. -/
def gated {σ : Type} (E : Engine σ) (n : Nat) (gs : List Con) (limit : Option Nat) : Engine (Held σ) where
  lines h := E.lines h.st
  facts h := E.facts h.st
  add h p ps d := match limit with
    | none => { h with st := E.add h.st p ps d }
    | some limit =>
      let w := estimate n gs (E.lines h.st) p ps
      if w ≤ limit then { h with st := E.add h.st p ps d } else { h with wide := h.wide <|> some ⟨p, w⟩, refused := h.refused + 1 }
  dirs := E.dirs
  idle h := E.idle h.st
  same a b := E.same a.st b.st
  quiet h := E.quiet h.st

/-- **Where nothing was refused, the check changes nothing.** -/
theorem gated_follows {σ : Type} (E : Engine σ) (limit : Option Nat) : Follows (gated E n gs limit) E Held.st fun h => h.wide = none where
  add a p ps d h := by
    unfold gated at h ⊢
    dsimp only at h ⊢
    cases limit with
    | none => exact ⟨h, rfl⟩
    | some limit =>
      dsimp only at h ⊢
      split at h
      · rename_i hw; rw [ite_eq_left hw]; exact ⟨h, rfl⟩
      · exact nomatch (or_none h).2
  facts _ := rfl
  dirs := rfl
  idle _ := rfl
  same _ _ := rfl
  quiet _ := rfl

/-- **Step M63's early stop is still right with the check**: where the search is stuck, a cut changes no line and no fact, made or not. -/
theorem gated_stuck {lim : M51Retire.Limits} {early : M63Joined.Early} {limit : Option Nat} {h : Held M51Retire.State} (hs : stuck lim h.st = true)
    (ps : List (Int × Src)) {d : Nat} (hd : 2 ≤ d) :
    M63Joined.bare ((gated (secondHalf n gs lim early) n gs limit).add h (.cut d) ps fun _ => d).st = M63Joined.bare h.st := by
  have e : M63Joined.bare (h.st.add lim n gs ps fun _ => d) = M63Joined.bare h.st := M63Joined.stuck_add hs ps hd
  unfold gated
  dsimp only
  cases limit with
  | none => exact e
  | some limit =>
    dsimp only
    split
    · exact e
    · rfl

/-! ## The last sum, and its check -/

/-- **Why there is no answer after a refusal.** The four are apart: the search's own reasons, the last sum, and a sum that the check would make again. -/
inductive Halt where
  | stop (why : Stop)
  | archive
  /-- The table had a contradiction, and its last sum wasn't made. -/
  | final (bits : Nat)
  /-- The derivation was complete, and its check met a sum over its limit. -/
  | replay (bits : Nat)
  deriving DecidableEq, Repr

inductive Closed (n : Nat) (gs : List Con) where
  | said (f : M51Retire.Found n gs)
  | wide (why : Halt)

/-- The check makes sums of the rounds and the last one again, so it has the larger limit. -/
def both : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b)
  | _, _ => none

/-- Step M30's `accept`, with step M66's check. -/
def acceptWithin (n : Nat) (gs : List Con) (limit : Nat) (D : Derivation) : Closed n gs := match h : checkWithin limit n gs D with
  | .made none => .said (.replied (.excluded D (checkWithin_made h).symm))
  | .made (some why) => .said (.replied (.stopped (.refused (some why))))
  | .wide b => .wide (.replay b)

/-- The replay with its limit, or without one. -/
def replay (n : Nat) (gs : List Con) (limit : Option Nat) (D : Derivation) : Closed n gs := match limit with
  | none => .said (.replied (accept n gs D))
  | some limit => acceptWithin n gs limit D

/-- The end of a half. `bits` was the limit of its rounds, `final` is the one for the last sum. -/
def finish (bits final : Option Nat) (lines : List Line) : Met n gs → Closed n gs
  | .reply r => .said (.replied r)
  | .archive => .said .archive
  | .clash parts =>
    let make := fun (_ : Unit) => match push n gs lines (.sum parts) with
      | some (lines, s, _) => replay n gs (both bits final) (pruned ⟨lines, s⟩)
      | none => .said (.replied (.stopped (.refused none)))
    match final with
    | none => make ()
    | some limit =>
      let w := needSum n gs lines parts
      if w ≤ limit then make () else .wide (.final w)

theorem acceptWithin_said {limit : Nat} {D : Derivation} {f : M51Retire.Found n gs} (h : acceptWithin n gs limit D = .said f) : f = .replied (accept n gs D) := by
  unfold acceptWithin at h
  split at h
  · rename_i e
    cases h
    have e := checkWithin_made e
    unfold accept
    split
    · rfl
    · rename_i h; rw [← e] at h; cases h
  · rename_i e
    cases h
    have e := checkWithin_made e
    unfold accept
    split
    · rename_i h; rw [← e] at h; cases h
    · rename_i h; rw [← e] at h; cases h; rfl
  · cases h

theorem replay_said {limit : Option Nat} {D : Derivation} {f : M51Retire.Found n gs} (h : replay n gs limit D = .said f) : f = .replied (accept n gs D) := by
  cases limit with
  | none => cases h; rfl
  | some => exact acceptWithin_said h

/-- **A completed replay agrees with step M63's**: the same reply, with the same derivation. -/
theorem finish_said {bits final : Option Nat} {lines : List Line} {m : Met n gs} {f : M51Retire.Found n gs} (h : finish bits final lines m = .said f) :
    f = shut lines m := by
  have key : ∀ parts, (match push n gs lines (.sum parts) with
      | some (lines, s, _) => replay n gs (both bits final) (pruned ⟨lines, s⟩)
      | none => .said (.replied (.stopped (.refused none)))) = .said f → f = shut lines (.clash parts) := by
    intro parts h
    unfold shut
    dsimp only
    split at h
    · exact replay_said h
    · cases h; rfl
  cases m with
  | reply | archive => cases h; rfl
  | clash parts =>
    unfold finish at h
    cases final with
    | none => exact key parts h
    | some limit =>
      dsimp only at h
      split at h
      · exact key parts h
      · cases h

/-- Without a limit for the last sum there is no refusal at the end. -/
theorem finish_none {bits : Option Nat} {lines : List Line} (m : Met n gs) : finish bits none lines m = .said (shut lines m) := by
  cases m with
  | reply | archive => rfl
  | clash parts =>
    unfold finish shut
    cases bits <;> dsimp only [both] <;> cases push n gs lines (.sum parts) <;> rfl

/-! ## The finder -/

structure Limits extends joined : M63Joined.Limits where
  /-- For the numbers of each sum of the rounds. Nothing is no limit. -/
  bits : Option Nat := some 64
  /-- For the last sum of a derivation. The same number is a common limit. -/
  final : Option Nat := some 64

structure Part (n : Nat) (gs : List Con) (σ : Type) where
  told : Closed n gs
  ending : End n gs (Held σ)

variable (n gs) in
/-- The first half's rounds. **The limit of the last sum isn't among what they are given.** -/
def firstRounds (lim : M63Joined.Limits) (bits : Option Nat) : End n gs (Held M30Bound.State) :=
  (gated (firstHalf n gs lim.facts lim.early) n gs bits).rounds n gs lim.rounds lim.pivots lim.divisors none { st := M46Allow.initial gs }

variable (n gs) in
/-- The second half's, after so many simplex steps and with so many divisors. -/
def laterRounds (lim : M63Joined.Limits) (bits : Option Nat) (pivots divisors : Nat) : End n gs (Held M51Retire.State) :=
  (gated (secondHalf n gs lim.toLimits lim.early) n gs bits).rounds n gs lim.rounds pivots divisors none { st := M51Retire.initial gs }

/-- **What comes back**: step M63's answer or stop, or a stop after a refusal, with the first refused sum of each half. -/
inductive Found (n : Nat) (gs : List Con) where
  | told (f : M63Joined.Found n gs)
  | wide (first second : Option Wide) (left : Option Left) (why : Halt)

def Closed.answers : Closed n gs → Bool
  | .said (.replied (.stopped _)) | .said .archive | .wide _ => false
  | .said (.replied _) => true

/-- A stop is step M63's if nothing was refused. An answer needs no such condition. -/
def conclude (first second : Option Wide) (left : Option Left) : Closed n gs → Found n gs
  | .wide why => .wide first second left why
  | .said (.replied (.stopped why)) => match first, second with
    | none, none => .told (match left with | some l => .short l (some why) | none => .whole (.replied (.stopped why)))
    | _, _ => .wide first second left (.stop why)
  | .said .archive => match first, second with
    | none, none => .told (match left with | some l => .short l none | none => .whole .archive)
    | _, _ => .wide first second left .archive
  | .said f => .told (.whole f)

structure Result (n : Nat) (gs : List Con) where
  found : Found n gs
  first : Part n gs M30Bound.State
  second : Option (Part n gs M51Retire.State)

variable (n gs) in
/-- The first half with its end. -/
def firstPart (lim : Limits) : Part n gs M30Bound.State :=
  let e := firstRounds n gs lim.joined lim.bits
  ⟨finish lim.bits lim.final e.enter.st.lines e.met, e⟩

variable (n gs) in
/-- The second half after this first one, which is handed over as a value. -/
def laterPart (lim : Limits) (a : Part n gs M30Bound.State) : Part n gs M51Retire.State :=
  let used := lim.pivots - a.ending.pivots
  let e := laterRounds n gs lim.joined lim.bits (lim.pivots - used) (lim.second.getD a.ending.divisors)
  ⟨finish lim.bits lim.final e.enter.st.lines e.met, e⟩

variable (n gs) in
/-- **The finder.** The second half runs where the first one has no answer. -/
def find (lim : Limits) : Result n gs :=
  let a := firstPart n gs lim
  if a.told.answers then ⟨conclude a.ending.last.wide none a.ending.left a.told, a, none⟩
  else
    let b := laterPart n gs lim a
    ⟨conclude a.ending.last.wide b.ending.last.wide b.ending.left b.told, a, some b⟩

/-- No sum was refused in a half: not in its rounds, not at the end, not by the check. -/
def Part.whole {σ : Type} (p : Part n gs σ) : Bool := p.ending.last.wide.isNone && match p.told with | .said _ => true | .wide _ => false

def Result.whole (r : Result n gs) : Bool := r.first.whole && match r.second with | some b => b.whole | none => true

/-! ## Where nothing was refused -/

theorem Part.whole_iff {σ : Type} {p : Part n gs σ} (h : p.whole = true) : p.ending.last.wide = none ∧ ∃ f, p.told = .said f := by
  unfold Part.whole at h
  have h := Bool.and_eq_true_iff.mp h
  refine ⟨Option.isNone_iff_eq_none.mp h.1, ?_⟩
  have := h.2
  split at this
  · rename_i f e; exact ⟨f, e⟩
  · cases this

variable {lim : Limits}

theorem first_same (h : (firstPart n gs lim).whole = true) :
    (firstPart n gs lim).told = .said (.replied (M63Joined.first n gs lim.joined).found) ∧
    (firstPart n gs lim).ending.rounds = (M63Joined.first n gs lim.joined).rounds ∧
    (firstPart n gs lim).ending.pivots = (M63Joined.first n gs lim.joined).pivots ∧
    (firstPart n gs lim).ending.divisors = (M63Joined.first n gs lim.joined).divisors := by
  obtain ⟨h1, f, h2⟩ := Part.whole_iff h
  have e := (rounds_follows (gated_follows (n := n) (gs := gs) (firstHalf n gs lim.facts lim.early) lim.bits) (n := n) (gs := gs) lim.rounds lim.pivots
    lim.divisors none { st := M46Allow.initial gs } h1).2
  have g := opening_eq (n := n) (gs := gs) (limit := lim.facts) (early := lim.early) lim.rounds lim.pivots lim.divisors none (M46Allow.initial gs)
  rw [e] at g
  dsimp only [End.map] at g
  have h3 := finish_said h2
  refine ⟨?_, congrArg (·.2.1) g, congrArg (·.2.2.1) g, congrArg (·.2.2.2.1) g⟩
  rw [h2, h3]
  exact congrArg Closed.said (congrArg (·.1) g)

theorem later_same (h : (firstPart n gs lim).whole = true) (h' : (laterPart n gs lim (firstPart n gs lim)).whole = true) :
    (laterPart n gs lim (firstPart n gs lim)).told = .said (M63Joined.after n gs lim.joined).found ∧
    (laterPart n gs lim (firstPart n gs lim)).ending.rounds = (M63Joined.after n gs lim.joined).rounds ∧
    (laterPart n gs lim (firstPart n gs lim)).ending.pivots = (M63Joined.after n gs lim.joined).pivots ∧
    (laterPart n gs lim (firstPart n gs lim)).ending.divisors = (M63Joined.after n gs lim.joined).divisors ∧
    (laterPart n gs lim (firstPart n gs lim)).ending.left = (M63Joined.after n gs lim.joined).left ∧
    (laterPart n gs lim (firstPart n gs lim)).ending.last.st = (M63Joined.after n gs lim.joined).last := by
  obtain ⟨-, -, a1, a2⟩ := first_same h
  obtain ⟨h1, f, h2⟩ := Part.whole_iff h'
  have h3 := finish_said h2
  have e := (rounds_follows (gated_follows (n := n) (gs := gs) (secondHalf n gs lim.joined.toLimits lim.early) lim.bits) (n := n) (gs := gs) lim.rounds
    _ _ none { st := M51Retire.initial gs } h1).2
  have g := rounds_eq (n := n) (gs := gs) (lim := lim.joined.toLimits) (early := lim.early) lim.rounds (lim.pivots - (lim.pivots - (firstPart n gs lim).ending.pivots))
    (lim.second.getD (firstPart n gs lim).ending.divisors) none (M51Retire.initial gs)
  rw [e] at g
  dsimp only [End.map] at g
  have w : M63Joined.after n gs lim.joined = M63Joined.rounds n gs lim.joined.toLimits (lim.early.test lim.joined.toLimits) lim.rounds
      (lim.pivots - (lim.pivots - (firstPart n gs lim).ending.pivots)) (lim.second.getD (firstPart n gs lim).ending.divisors) none (M51Retire.initial gs) := by
    rw [a1, a2]; rfl
  rw [w]
  refine ⟨?_, congrArg (·.2.1) g, congrArg (·.2.2.1) g, congrArg (·.2.2.2.1) g, congrArg (·.2.2.2.2.1) g, congrArg (·.2.2.2.2.2) g⟩
  rw [h2, h3]
  exact congrArg Closed.said (congrArg (·.1) g)

theorem conclude_same (d : M63Joined.Done (M51Retire.Found n gs) M51Retire.State) : conclude none none d.left (.said d.found) = .told (M63Joined.conclude d) := by
  obtain ⟨f, _, _, _, l, _⟩ := d
  cases f with
  | archive => cases l <;> rfl
  | replied r => cases r <;> cases l <;> rfl

/-- **Where no sum was refused, this is step M63's finder**: the same answer with the same evidence, or the same stop. -/
theorem find_same (h : (find n gs lim).whole = true) : (find n gs lim).found = .told (M63Joined.find n gs lim.joined).1 := by
  unfold find at h ⊢
  dsimp only at h ⊢
  unfold M63Joined.find
  dsimp only
  have he : M63Joined.later n gs lim.joined (M63Joined.first n gs lim.joined) = M63Joined.after n gs lim.joined := rfl
  by_cases ha : (firstPart n gs lim).told.answers = true
  · rw [ite_eq_left ha] at h ⊢
    have h := (Bool.and_eq_true_iff.mp h).1
    have h1 := (first_same h).1
    rw [h1] at ha ⊢
    generalize (M63Joined.first n gs lim.joined).found = r at ha ⊢
    cases r with
    | stopped => cases ha
    | excluded | point => rfl
  · rw [ite_eq_right ha] at h ⊢
    have h' := Bool.and_eq_true_iff.mp h
    have h1 := (first_same h'.1).1
    have w1 := (Part.whole_iff h'.1).1
    have w2 := (Part.whole_iff h'.2).1
    obtain ⟨g1, -, -, -, g2, -⟩ := later_same h'.1 h'.2
    dsimp only
    rw [w1, w2, g1, g2, conclude_same, he]
    rw [h1] at ha
    generalize (M63Joined.first n gs lim.joined).found = r at ha ⊢
    cases r with
    | stopped => rfl
    | excluded | point => exact absurd rfl ha

/-- The work is the same as well. -/
theorem find_work (h : (find n gs lim).whole = true) :
    (find n gs lim).first.ending.rounds = (M63Joined.first n gs lim.joined).rounds ∧
    (find n gs lim).first.ending.pivots = (M63Joined.first n gs lim.joined).pivots ∧
    ∀ b, (find n gs lim).second = some b → b.ending.rounds = (M63Joined.after n gs lim.joined).rounds ∧
      b.ending.pivots = (M63Joined.after n gs lim.joined).pivots ∧ b.ending.divisors = (M63Joined.after n gs lim.joined).divisors := by
  unfold find at h ⊢
  dsimp only at h ⊢
  by_cases ha : (firstPart n gs lim).told.answers = true
  · rw [ite_eq_left ha] at h ⊢
    obtain ⟨-, h1, h2, -⟩ := first_same (Bool.and_eq_true_iff.mp h).1
    refine ⟨h1, h2, fun b hb => ?_⟩
    dsimp only at hb
    cases hb
  · rw [ite_eq_right ha] at h ⊢
    have h := Bool.and_eq_true_iff.mp h
    obtain ⟨-, h1, h2, -⟩ := first_same h.1
    refine ⟨h1, h2, fun b hb => ?_⟩
    dsimp only at hb
    cases hb
    obtain ⟨-, g1, g2, g3, -, -⟩ := later_same h.1 h.2
    exact ⟨g1, g2, g3⟩

/-! ## One more limit for the last sum -/

/-- `a` lets no more through than `b`. -/
def Fewer : Option Nat → Option Nat → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

theorem firstWrongWithin_more {k k' : Nat} (hk : k ≤ k') {all : List Line} : ∀ {ls : List Line} {i : Nat} {a : Option Refused},
    firstWrongWithin k n gs all i ls = .made a → firstWrongWithin k' n gs all i ls = .made a
  | [], _, _, h => h
  | l :: ls, i, a, h => by
    have one : ∀ {x}, deriveWithin k n (M23Round.find n gs all i) l.how = .made x → deriveWithin k' n (M23Round.find n gs all i) l.how = .made x := by
      intro x hx
      cases hR : l.how with
      | div d s => rw [hR] at hx; exact hx
      | sum ps =>
        rw [hR] at hx
        unfold deriveWithin sumWithin at hx ⊢
        dsimp only at hx ⊢
        split at hx
        · exact hx
        · split at hx
          · rename_i hb; rw [← hx]; exact ite_eq_left (Nat.le_trans hb hk)
          · cases hx
    unfold firstWrongWithin at h ⊢
    split at h
    · cases h
    · rename_i e; rw [one e]; exact h
    · rename_i e; rw [one e]
      dsimp only
      split at h
      · rename_i hr; rw [ite_eq_left hr]; exact firstWrongWithin_more hk h
      · rename_i hr; rw [ite_eq_right hr]; exact h

theorem checkWithin_more {k k' : Nat} (hk : k ≤ k') {D : Derivation} {a : Option Refused} (h : checkWithin k n gs D = .made a) : checkWithin k' n gs D = .made a := by
  unfold checkWithin at h ⊢
  split at h
  · cases h
  · rename_i e; rw [firstWrongWithin_more hk e]; exact h
  · rename_i e; rw [firstWrongWithin_more hk e]; exact h

theorem acceptWithin_made {k : Nat} {D : Derivation} {a : Option Refused} (h : checkWithin k n gs D = .made a) : acceptWithin n gs k D = .said (.replied (accept n gs D)) := by
  cases e : acceptWithin n gs k D with
  | said f => rw [acceptWithin_said e]
  | wide =>
    unfold acceptWithin at e
    split at e
    · cases e
    · cases e
    · rename_i g; rw [h] at g; cases g

theorem replay_more {a b : Option Nat} (hab : Fewer a b) {D : Derivation} {f : M51Retire.Found n gs} (h : replay n gs a D = .said f) : replay n gs b D = .said f := by
  have hf := replay_said h
  cases b with
  | none => rw [hf]; rfl
  | some b =>
    cases a with
    | none => exact hab.elim
    | some a =>
      have : ∃ x, checkWithin a n gs D = .made x := by
        cases e : checkWithin a n gs D with
        | made x => exact ⟨x, rfl⟩
        | wide w =>
          exfalso
          replace h : acceptWithin n gs a D = .said f := h
          unfold acceptWithin at h
          split at h
          · rename_i g; rw [e] at g; cases g
          · rename_i g; rw [e] at g; cases g
          · cases h
      obtain ⟨x, hx⟩ := this
      rw [hf]; exact acceptWithin_made (checkWithin_more hab hx)

theorem finish_more {bits a b : Option Nat} (hab : Fewer a b) {lines : List Line} {m : Met n gs} {f : M51Retire.Found n gs}
    (h : finish bits a lines m = .said f) : finish bits b lines m = .said f := by
  cases m with
  | reply | archive => exact h
  | clash parts =>
    cases b with
    | none => rw [finish_none, finish_said h]
    | some b =>
      cases a with
      | none => exact hab.elim
      | some a =>
        unfold finish at h ⊢
        dsimp only at h ⊢
        split at h
        · rename_i hw
          rw [ite_eq_left (Nat.le_trans hw hab)]
          split at h
          · refine replay_more ?_ h
            cases bits with
            | none => trivial
            | some k =>
              show max k a ≤ max k b
              have : a ≤ b := hab
              omega
          · exact h
        · cases h

def Found.answers : Found n gs → Bool
  | .told (.whole f) => (Closed.said f).answers
  | _ => false

theorem conclude_answers {first second : Option Wide} {left : Option Left} (c : Closed n gs) : (conclude first second left c).answers = c.answers := by
  cases c with
  | wide => rfl
  | said f => cases f with
    | archive => cases first <;> cases second <;> cases left <;> rfl
    | replied r => cases r <;> cases first <;> cases second <;> cases left <;> rfl

/-- **A larger limit for the last sum alone loses no answer**, whatever the limit of the rounds is. The rounds don't depend on it. So a separate limit that is
at least the common one is never worse. -/
theorem final_more {final : Option Nat} (hf : Fewer lim.final final) (h : (find n gs lim).found.answers = true) :
    (find n gs { lim with final }).found.answers = true := by
  have answered : ∀ {c d : Closed n gs}, (∀ f, c = .said f → d = .said f) → c.answers = true → d.answers = true := by
    intro c d hc h
    cases c with
    | wide => cases h
    | said f => rw [hc f rfl]; exact h
  have h1 : ∀ f, (firstPart n gs lim).told = .said f → (firstPart n gs { lim with final }).told = .said f := fun f h => finish_more hf h
  have h2 : ∀ f, (laterPart n gs lim (firstPart n gs lim)).told = .said f →
      (laterPart n gs { lim with final } (firstPart n gs { lim with final })).told = .said f := fun f h => finish_more hf h
  unfold find at h ⊢
  dsimp only at h ⊢
  by_cases hb : (firstPart n gs { lim with final }).told.answers = true
  · rw [ite_eq_left hb]; exact (conclude_answers _).trans hb
  · have ha : ¬ (firstPart n gs lim).told.answers = true := fun ha => hb (answered h1 ha)
    rw [ite_eq_right ha] at h
    rw [ite_eq_right hb]
    exact (conclude_answers _).trans (answered h2 ((conclude_answers _).symm.trans h))

/-! ## What a reply says -/

section Request

def Found.excludes : Found n gs → Bool
  | .told f => f.excludes
  | .wide .. => false

def Found.solves : Found n gs → Bool
  | .told f => f.solves
  | .wide .. => false

theorem Found.unsolvable {f : Found n gs} (h : f.excludes = true) (y : List Nat) : ¬ Sol gs y := match f, h with
  | .told _, h => M63Joined.Found.unsolvable h y

theorem Found.solvable {f : Found n gs} (h : f.solves = true) : ∃ y : List Nat, y.length = n ∧ Sol gs y := match f, h with
  | .told _, h => M63Joined.Found.solvable h

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}

/-- The finder on the guards of a request, for any value. -/
def seek (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) := find (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 lim

/-- The finder on the rows of one requested value. -/
def seekValue (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) := find (valueSystem ρ e v).1 (valueSystem ρ e v).2 lim

/-- **An exclusion is one of the original term**, whatever was refused on the way. -/
theorem seek_excl (h : (seek lim ρ e).found.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e := fun _ hv hd =>
  let ⟨y, _, hy⟩ := system_sol (Under.zero ρ) hv hd
  Found.unsolvable h y hy

theorem seekValue_excl (h : (seekValue lim ρ e v).found.excludes = true) (hv : Total v) : ¬ Derives ρ e v := fun hd =>
  let ⟨y, _, hy⟩ := valueSystem_sol hv hd
  Found.unsolvable h y hy

/-- **A point is a result**, in the grammar of step M26. -/
theorem seek_result (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek lim ρ e).found.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  (Cleap.Bridge.M26Answer.result_iff_rows hg).mpr (Found.solvable h)

end Request

end Cleap.Bridge.M83Sums
