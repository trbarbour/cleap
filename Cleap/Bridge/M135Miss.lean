import Cleap.Bridge.M92Joint

/-!
# Cleap.Bridge.M135Miss: why the bounded finder has no answer, and what a miss can cost (step M135, an experiment)

doc/TASK-LEAN-AFTER-1033.md M135; doc/reports/REPORT-M135.md. This is the part about the finder alone: step M92's, which step M113 runs with fewer checks and step LU2 tried in a
command. A command that asks it first has to know two things of a miss.

* **Why?** `Barrier`: one constructor for each limit. `Result.barriers`: every limit that was in the way, in both halves. A reply keeps only some of them. `unnamed_closed`: **a miss without
  a barrier is "nothing new follows"**, so no other cause is silent.
* **How much work at most?** `spent_steps`, `spent_divisors`, `spent_rounds`: bounds for every request and all limits, whether there is an answer or not. The steps are counted where they
  are made (`steps`), because the finder's own report leaves some out after a refused table (step M104). **So the bound is twice the limit then**, and the limit itself if the first half
  refused no table (`spent_whole`).

Nothing here says anything about time, or about reading the request and checking the evidence.
-/

namespace Cleap.Bridge.M135Miss

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Stop Tab start)
open Cleap.Bridge.M41Pair (Direction objective common)
open Cleap.Bridge.M63Joined (Left walk)
open Cleap.Bridge.M83Sums (Engine Closed Wide)
open Cleap.Bridge.M92Joint

/-! ## Why there is no answer -/

/-- **What was in the way.** -/
inductive Barrier where
  /-- The first divisor that wasn't tried. -/
  | divisor (left : Left)
  | rounds
  | steps
  /-- A fact was left out, because there were as many as the limit allows. -/
  | facts
  /-- The archive of the second half was full. -/
  | archive
  /-- A table was too long, and where. -/
  | table (why : Halt)
  /-- The first sum of the rounds that was too long. -/
  | sum (what : Wide)
  /-- The contradiction was there, and its last sum was too long. -/
  | final (bits : Nat)
  /-- The derivation was complete, and its check met a sum that was too long. -/
  | replay (bits : Nat)
  /-- The derivation was refused: an error of the finder. -/
  | error (why : Option Refused)
  deriving DecidableEq

variable {n : Nat} {gs : List Con}

def ofStop : Stop → List Barrier
  | .closed => []
  | .rounds => [.rounds]
  | .pivots => [.steps]
  | .facts => [.facts]
  | .refused why => [.error why]

/-- What the end of a half says. An answer has no barrier. -/
def ofTold : Told n gs → List Barrier
  | .table why => [.table why]
  | .closed (.wide (.stop why)) => ofStop why
  | .closed (.wide .archive) => [.archive]
  | .closed (.wide (.final b)) => [.final b]
  | .closed (.wide (.replay b)) => [.replay b]
  | .closed (.said .archive) => [.archive]
  | .closed (.said (.replied (.stopped why))) => ofStop why
  | .closed (.said (.replied _)) => []

def barriers {σ ν μ : Type} (p : Part n gs σ ν μ) : List Barrier :=
  (p.ending.left.map .divisor).toList ++ (p.ending.last.held.wide.map .sum).toList ++ ofTold p.told

/-- **Why there is no answer**: the first half's barriers, and then the second one's. An answer has none, whatever was left out on the way. -/
def _root_.Cleap.Bridge.M92Joint.Result.barriers {ν μ : Type} (r : Result n gs ν μ) : List Barrier :=
  if r.found.answers then [] else M135Miss.barriers r.first ++ (r.second.map M135Miss.barriers).getD []

section Named

variable {ν μ : Type} {lim : Limits} {w : Notes ν μ} {s : ν} {e : μ}

/-- A half without an answer and without a barrier. The stop is step M30's `closed`. -/
theorem half_closed {σ : Type} {p : Part n gs σ ν μ} (ha : p.told.answers = false) (h : barriers p = []) :
    p.ending.left = none ∧ p.ending.last.held.wide = none ∧ (p.told = .closed (.said (.replied (.stopped .closed))) ∨ p.told = .closed (.wide (.stop .closed))) := by
  unfold barriers at h
  rw [List.append_eq_nil_iff, List.append_eq_nil_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have none_of : ∀ {α : Type} {f : α → Barrier} {o : Option α}, (o.map f).toList = [] → o = none := by
    intro α f o h
    cases o with
    | none => rfl
    | some => cases h
  refine ⟨none_of h1, none_of h2, ?_⟩
  generalize p.told = t at ha h3
  have stop : ∀ {y : Stop}, ofStop y = [] → y = .closed := by intro y h; cases y <;> first | rfl | cases h
  cases t with
  | table => cases h3
  | closed c =>
    cases c with
    | wide y =>
      cases y with
      | stop y => exact .inr (by rw [stop h3])
      | archive | final | replay => cases h3
    | said f =>
      cases f with
      | archive => cases h3
      | replied r =>
        cases r with
        | stopped y => exact .inl (by rw [stop h3])
        | excluded | point => cases ha

end Named

/-! ## The work -/

/-- It counts the steps of the simplex method, each before it is made. -/
def steps : Notes Nat Unit where
  start _ a := a
  op o a := match o with
    | .pivot .. => a + 1
    | .ratio .. => a
  event _ e := e

/-- The gauge that counts. -/
abbrev meter (c : Inner) : M76Loop.Meter Nat := steps.meter c

/-- After a run that began with `s₀` steps made and `fuel₀` allowed: every step that was made is paid from the fuel. At a halt the fuel isn't reported, so only the sum is bounded. -/
def Paid {α : Type} (s₀ fuel₀ : Nat) : M57Bits.Run Nat (α × Nat) → Prop
  | .ok ((_, fuel), s) => s + fuel = s₀ + fuel₀ ∧ fuel ≤ fuel₀
  | .error (_, s) => s ≤ s₀ + fuel₀

theorem Paid.same {α : Type} {x : α} {s fuel : Nat} : Paid s fuel (.ok ((x, fuel), s)) := ⟨rfl, Nat.le_refl _⟩

/-- One more step was made before. -/
theorem Paid.step {α : Type} {s fuel : Nat} {x : M57Bits.Run Nat (α × Nat)} (h : Paid (s + 1) fuel x) : Paid s (fuel + 1) x := by
  match x, h with
  | .ok ((_, _), _), ⟨h1, h2⟩ => exact ⟨h1.trans (Nat.succ_add_eq_add_succ ..), Nat.le_succ_of_le h2⟩
  | .error (_, _), h => exact Nat.le_trans h (Nat.le_of_eq (Nat.succ_add_eq_add_succ ..))

theorem pivot_paid (c : Inner) (t : Tab) (p : M30Bound.Eqn) (q s : Nat) :
    (∃ e, (meter c).pivot t p q s = .error (e, s)) ∨ (meter c).pivot t p q s = .ok (t.pivot p q, s + 1) := by
  unfold M57Bits.Gauge.pivot M57Bits.Gauge.allow
  split
  · exact .inl ⟨_, rfl⟩
  · by_cases h : (M57Bits.Op.pivot t p q).need ≤ (meter c).digits
    · rw [ite_eq_left h]; exact .inr rfl
    · rw [ite_eq_right h]; exact .inl ⟨_, rfl⟩

theorem ratio_paid (c : Inner) (t : Tab) (q s : Nat) : (∃ e, (meter c).allow (.ratio t q) s = .error (e, s)) ∨ (meter c).allow (.ratio t q) s = .ok s := by
  unfold M57Bits.Gauge.allow
  split
  · exact .inr rfl
  · exact .inl ⟨_, rfl⟩

theorem settle_paid (c : Inner) : ∀ (fuel : Nat) (t : Tab) (s : Nat), Paid s fuel ((meter c).settle fuel t s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s
    unfold M57Bits.Gauge.settle
    dsimp only
    split
    · exact .same
    · split <;> exact .same
  | succ fuel ih =>
    intro t s
    unfold M57Bits.Gauge.settle
    dsimp only
    split
    · exact .same
    · rename_i r _
      split
      · exact .same
      · rename_i q _
        rcases pivot_paid c t r q s with ⟨e, h⟩ | h
        · rw [h]; exact Nat.le_add_right ..
        · rw [h]; exact .step (ih _ _)

theorem bound_paid (c : Inner) (j : Nat) : ∀ (fuel : Nat) (t : Tab) (s : Nat), Paid s fuel ((meter c).bound j fuel t s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t s
    unfold M57Bits.Gauge.bound
    dsimp only
    split
    · exact .same
    · exact .same
    · rename_i q _
      rcases ratio_paid c t q s with ⟨e, h⟩ | h
      · rw [h]; exact Nat.le_add_right ..
      · rw [h]
        dsimp only
        split
        · exact .same
        · exact .same
        · rename_i h; cases h
  | succ fuel ih =>
    intro t s
    unfold M57Bits.Gauge.bound
    dsimp only
    split
    · exact .same
    · exact .same
    · rename_i q _
      rcases ratio_paid c t q s with ⟨e, h⟩ | h
      · rw [h]; exact Nat.le_add_right ..
      · rw [h]
        dsimp only
        split
        · exact .same
        · rename_i h; cases h
        · rename_i p f _ hf
          cases hf
          rcases pivot_paid c t p q s with ⟨e, h⟩ | h
          · rw [h]; exact Nat.le_add_right ..
          · rw [h]; exact .step (ih _ _)

theorem solve_paid (c : Inner) (fuel : Nat) (t : Tab) (s : Nat) : match (meter c).solve fuel t s with
    | .ok ((_, fuel'), s') => s' + fuel' = s + fuel ∧ fuel' ≤ fuel
    | .error (_, s') => s' ≤ s + fuel := by
  unfold M76Loop.Meter.solve M76Loop.Meter.enter
  by_cases h : M57Bits.Tab.size t ≤ (meter c).digits
  · rw [ite_eq_left h]
    dsimp only
    rw [show (meter c).begin t s = s from rfl]
    have := settle_paid c fuel t s
    generalize (meter c).settle fuel t s = x at this ⊢
    match x, this with
    | .ok ((_, _), _), h => exact h
    | .error (_, _), h => exact h
  · rw [ite_eq_right h]; exact Nat.le_add_right ..

section Rounds

variable {σ : Type} {E : Engine σ} {c : Inner}

/-- After a stage of a round: as `Paid`, for its three kinds of ends. -/
structure Stage (s₀ fuel₀ : Nat) (x : Option (Out n gs) × Nat × Kept σ Nat Unit) : Prop where
  steps : x.2.2.tables ≤ s₀ + fuel₀
  whole : (∀ h, x.1 ≠ some (.halt h)) → x.2.2.tables + x.2.1 = s₀ + fuel₀
  left : x.2.1 ≤ fuel₀

/-- The steps that are left, with those that were made. -/
abbrev Even (s₀ fuel₀ fuel : Nat) (a : Kept σ Nat Unit) : Prop := a.tables + fuel = s₀ + fuel₀ ∧ fuel ≤ fuel₀

theorem Stage.even {s₀ fuel₀ fuel : Nat} {o : Option (Out n gs)} {a : Kept σ Nat Unit} (h : Even s₀ fuel₀ fuel a) : Stage s₀ fuel₀ (o, fuel, a) :=
  ⟨Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq h.1), fun _ => h.1, h.2⟩

theorem Stage.halted {s₀ fuel₀ : Nat} {h : Halt} {a : Kept σ Nat Unit} (k : a.tables ≤ s₀ + fuel₀) : Stage (n := n) (gs := gs) s₀ fuel₀ (some (.halt h), fuel₀, a) :=
  ⟨k, fun j => absurd rfl (j h), Nat.le_refl _⟩

/-- What is known from later on, known from before. -/
theorem Stage.from {s₀ fuel₀ fuel : Nat} {a : Kept σ Nat Unit} {x : Option (Out n gs) × Nat × Kept σ Nat Unit} (h : Stage a.tables fuel x) (k : Even s₀ fuel₀ fuel a) : Stage s₀ fuel₀ x :=
  ⟨by rw [← k.1]; exact h.steps, fun j => (h.whole j).trans k.1, Nat.le_trans h.left k.2⟩

theorem visit_tables (t : Tab) (a : Kept σ Nat Unit) : (visit n gs steps t a).2.tables = a.tables := by unfold visit; split <;> rfl

theorem add_tables (a : Kept σ Nat Unit) (p : M83Sums.Place) (ps : List (Int × Src)) (d : Row → Nat) : (a.add E n gs c steps p ps d).tables = a.tables := by
  unfold Kept.add; dsimp only; split <;> rfl

/-- After the corner was tried: the stage is over, or it goes on with the same steps. -/
theorem visit_even {s₀ fuel₀ fuel : Nat} {t : Tab} {a b : Kept σ Nat Unit} {o : Option (Reply n gs)} (e : visit n gs steps t a = (o, b)) (h : Even s₀ fuel₀ fuel a) :
    Even s₀ fuel₀ fuel b := by
  have := visit_tables (n := n) (gs := gs) t a
  rw [e] at this
  exact ⟨by rw [show b.tables = a.tables from this]; exact h.1, h.2⟩

theorem bounds_stage : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a : Kept σ Nat Unit), Stage a.tables fuel (bounds E n gs c steps js fuel t a)
  | [], _, _, _ => .even ⟨rfl, Nat.le_refl _⟩
  | j :: js, fuel, t, a => by
    unfold bounds
    dsimp only
    have h := bound_paid c j fuel t a.tables
    generalize (meter c).bound j fuel t a.tables = x at h ⊢
    match x, h with
    | .error (_, _), h => exact .halted h
    | .ok ((.spent, _), _), h => exact .even h
    | .ok ((.unbounded t, f), s), h => 
      dsimp only
      split
      · rename_i e; exact .even (visit_even (a := { a with tables := s }) e h)
      · rename_i e; exact (bounds_stage js f t _).from (visit_even (a := { a with tables := s }) e h)
    | .ok ((.bounded t r, f), s), h => 
      dsimp only
      split
      · rename_i e; exact .even (visit_even e ⟨by rw [add_tables]; exact h.1, h.2⟩)
      · rename_i e; exact (bounds_stage js f t _).from (visit_even e ⟨by rw [add_tables]; exact h.1, h.2⟩)

theorem sums_stage : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (a : Kept σ Nat Unit), Stage a.tables fuel (sums E n gs c steps ds fuel t a)
  | [], _, _, _ => .even ⟨rfl, Nat.le_refl _⟩
  | dir :: ds, fuel, t, a => by
    unfold sums
    dsimp only
    split
    · have h := bound_paid c n fuel { t with eqns := t.eqns ++ [objective n t dir] } (note steps (.objective t dir) a).tables
      generalize (meter c).bound n fuel { t with eqns := t.eqns ++ [objective n t dir] } (note steps (.objective t dir) a).tables = x at h ⊢
      have h : Paid a.tables fuel x := h
      match x, h with
      | .error (_, _), h => exact .halted h
      | .ok ((.spent, _), _), h => exact .even h
      | .ok ((.unbounded t', f), s), h => 
      dsimp only
      split
      · rename_i e; exact .even (visit_even (a := { note steps (.objective t dir) a with tables := s }) e h)
      · rename_i e; exact (sums_stage ds f _ _).from (visit_even (a := { note steps (.objective t dir) a with tables := s }) e h)
      | .ok ((.bounded t' r, f), s), h => 
      dsimp only
      split
      · rename_i e; exact .even (visit_even e ⟨by rw [add_tables]; exact h.1, h.2⟩)
      · rename_i e; exact (sums_stage ds f _ _).from (visit_even e ⟨by rw [add_tables]; exact h.1, h.2⟩)
    · exact .halted (Nat.le_add_right ..)

theorem walk_tables (facts : List (Src × Row)) (allow : Nat) (a : Kept σ Nat Unit) :
    (walk (fun a : Kept σ Nat Unit => E.idle a.held.st) (Kept.cut E n gs c steps) facts allow a).1.tables = a.tables :=
  M63Joined.walk_keeps (P := fun b => b.tables = a.tables) (fun st _ h => (add_tables (E := E) (n := n) (gs := gs) (c := c) st ..).trans h) facts allow a rfl

/-- **What is known of the end of the rounds**, from the steps made before and the three allowances. -/
structure Ended (s₀ k fuel allow : Nat) (x : End n gs σ Nat Unit) : Prop where
  steps : x.last.tables ≤ s₀ + fuel
  whole : (∀ h, x.way ≠ .table h) → x.last.tables + x.pivots = s₀ + fuel
  left : x.pivots ≤ fuel
  divisors : x.divisors ≤ allow
  rounds : x.rounds ≤ k

theorem Stage.ended {s₀ fuel fuel' k allow : Nat} {o : Out n gs} {b a : Kept σ Nat Unit} {left : Option Left} (h : Stage s₀ fuel (some o, fuel', b)) :
    Ended s₀ (k + 1) fuel allow ⟨o.way, k + 1, fuel', allow, left, a, b⟩ :=
  ⟨h.steps, fun j => h.whole fun x e => by cases e; exact j x rfl, h.left, Nat.le_refl _, Nat.le_refl _⟩

theorem met_ended {s₀ fuel fuel' k allow d : Nat} {m : M83Sums.Met n gs} {a b : Kept σ Nat Unit} {left : Option Left} (h : Even s₀ fuel fuel' b) (hd : d ≤ allow) :
    Ended s₀ (k + 1) fuel allow ⟨.met m, k + 1, fuel', d, left, a, b⟩ :=
  ⟨Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq h.1), fun _ => h.1, h.2, hd, Nat.le_refl _⟩

theorem rounds_ended : ∀ (k fuel allow : Nat) (left : Option Left) (a : Kept σ Nat Unit), Ended a.tables k fuel allow (rounds E n gs c steps k fuel allow left a)
  | 0, _, _, _, _ => ⟨Nat.le_add_right .., fun _ => rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | k' + 1, fuel, allow, left, a => by
    unfold rounds
    have h := solve_paid c fuel (start n (E.facts a.held.st)) a.tables
    generalize (meter c).solve fuel (start n (E.facts a.held.st)) a.tables = x at h ⊢
    match x, h with
    | .error (_, _), h => exact ⟨h, fun j => absurd rfl (j _), Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    | .ok ((.spent, _), _), h => exact met_ended h (Nat.le_refl _)
    | .ok ((.clash _ _, _), _), h => exact met_ended h (Nat.le_refl _)
    | .ok ((.reached t, f), s), h =>
      dsimp only
      have hv := visit_tables (n := n) (gs := gs) t { a with tables := s }
      generalize visit n gs steps t { a with tables := s } = v at hv ⊢
      obtain ⟨o, b⟩ := v
      have hb : Even a.tables fuel f b := ⟨by rw [show b.tables = s from hv]; exact h.1, h.2⟩
      cases o with
      | some r => exact met_ended hb (Nat.le_refl _)
      | none =>
        dsimp only
        have hs := (bounds_stage (E := E) (n := n) (gs := gs) (c := c) (List.range n) f t b).from hb
        generalize bounds E n gs c steps (List.range n) f t b = x at hs ⊢
        obtain ⟨o, f, b⟩ := x
        cases o with
        | some o => exact hs.ended
        | none =>
          dsimp only
          have hb : Even a.tables fuel f b := ⟨hs.whole nofun, hs.left⟩
          have hs := (sums_stage (E := E) (n := n) (gs := gs) (c := c) E.dirs f t b).from hb
          generalize sums E n gs c steps E.dirs f t b = x at hs ⊢
          obtain ⟨o, f, b⟩ := x
          cases o with
          | some o => exact hs.ended
          | none =>
            dsimp only
            have hb : Even a.tables fuel f b := ⟨hs.whole nofun, hs.left⟩
            have h1 := walk_tables (E := E) (n := n) (gs := gs) (c := c) (E.facts a.held.st) allow b
            have h2 := M63Joined.walk_left (stop := fun a : Kept σ Nat Unit => E.idle a.held.st) (f := Kept.cut E n gs c steps) (E.facts a.held.st) allow b
            generalize walk (fun a : Kept σ Nat Unit => E.idle a.held.st) (Kept.cut E n gs c steps) (E.facts a.held.st) allow b = x at h1 h2 ⊢
            obtain ⟨b', d, l⟩ := x
            have hb : Even a.tables fuel f b' := ⟨by rw [show b'.tables = b.tables from h1]; exact hb.1, hb.2⟩
            split
            · exact met_ended hb h2
            · have r := rounds_ended k' f d (left <|> l) b'
              exact ⟨by rw [← hb.1]; exact r.steps, fun j => (r.whole j).trans hb.1, Nat.le_trans r.left hb.2, Nat.le_trans r.divisors h2, Nat.le_succ_of_le r.rounds⟩

end Rounds

/-! ## The whole search -/

/-- What a search did: the steps where they were made, and what it paid of the divisors and the rounds. -/
structure Spent where
  steps : Nat
  divisors : Nat
  rounds : Nat
  deriving DecidableEq, Repr

/-- The finder, which also counts its steps. -/
def counted (n : Nat) (gs : List Con) (lim : Limits) : Result n gs Nat Unit := find n gs lim steps 0 ()

/-- The rounds that a half began, from those it had left. The finder hands back `0` when the rounds ran out, and otherwise still counts the round in which it ended. -/
def begun (allowed left : Nat) : Nat := allowed - (left - 1)

/-- `k + 1` of `d + k + 1` rounds left: `d` rounds went by, and one more was begun. -/
theorem begun_during (d k : Nat) : begun (d + k + 1) (k + 1) = d + 1 := by unfold begun; omega

theorem begun_all (allowed : Nat) : begun allowed 0 = allowed := by unfold begun; omega

theorem begun_le (allowed left : Nat) : begun allowed left ≤ allowed := Nat.sub_le ..

def spent (lim : Limits) (r : Result n gs Nat Unit) : Spent := match r.second with
  | none => ⟨r.first.ending.last.tables, lim.divisors - r.first.ending.divisors, begun lim.rounds r.first.ending.rounds⟩
  | some b => ⟨b.ending.last.tables, (lim.divisors - r.first.ending.divisors) + (lim.second.getD r.first.ending.divisors - b.ending.divisors),
      begun lim.rounds r.first.ending.rounds + begun lim.rounds b.ending.rounds⟩

section Bounds

variable {lim : Limits}

theorem first_ended : Ended 0 lim.rounds lim.pivots lim.divisors (firstPart n gs lim steps 0 ()).ending :=
  rounds_ended lim.rounds lim.pivots lim.divisors none ⟨{ st := M46Allow.initial gs }, 0, ()⟩

theorem later_ended (a : Part n gs M30Bound.State Nat Unit) :
    Ended a.ending.last.tables lim.rounds (lim.pivots - (lim.pivots - a.ending.pivots)) (lim.second.getD a.ending.divisors) (laterPart n gs lim steps a).ending :=
  rounds_ended lim.rounds _ _ none ⟨{ st := M51Retire.initial gs }, a.ending.last.tables, a.ending.last.events⟩

theorem halt_way {σ : Type} {E : Engine σ} {c : Caps} {x : End n gs σ Nat Unit} (h : (x.told E c).halt = none) : ∀ h, x.way ≠ .table h := by
  intro y e
  unfold End.told at h
  rw [e] at h
  cases h

/-- **At most twice the allowed steps**, for every request and all limits. The factor is needed only after a refused table in the first half. -/
theorem spent_steps : (spent lim (counted n gs lim)).steps ≤ 2 * lim.pivots := by
  have h1 := first_ended (n := n) (gs := gs) (lim := lim)
  have h2 := later_ended (lim := lim) (firstPart n gs lim steps 0 ())
  unfold counted M92Joint.find
  dsimp only
  split
  · have := h1.steps
    show (firstPart n gs lim steps 0 ()).ending.last.tables ≤ _
    omega
  · have a := h1.steps
    have b := h2.steps
    show (laterPart n gs lim steps (firstPart n gs lim steps 0 ())).ending.last.tables ≤ _
    omega

/-- **The allowed steps are enough for both halves** if the first one refused no table. -/
theorem spent_whole (h : (counted n gs lim).first.told.halt = none) : (spent lim (counted n gs lim)).steps ≤ lim.pivots := by
  have h1 := first_ended (n := n) (gs := gs) (lim := lim)
  have h2 := later_ended (lim := lim) (firstPart n gs lim steps 0 ())
  unfold counted M92Joint.find at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i k
    rw [ite_eq_left k]
    have := h1.steps
    show (firstPart n gs lim steps 0 ()).ending.last.tables ≤ _
    omega
  · rename_i k
    rw [ite_eq_right k]
    have a := h1.whole (halt_way h)
    have b := h2.steps
    have c := h1.left
    show (laterPart n gs lim steps (firstPart n gs lim steps 0 ())).ending.last.tables ≤ _
    omega

/-- **The divisors are one allowance for both halves**, and a second one if the limits give it. -/
theorem spent_divisors : (spent lim (counted n gs lim)).divisors ≤ lim.divisors + lim.second.getD 0 := by
  have h1 := (first_ended (n := n) (gs := gs) (lim := lim)).divisors
  unfold counted M92Joint.find
  dsimp only
  split
  · exact Nat.le_trans (Nat.sub_le ..) (Nat.le_add_right ..)
  · show (lim.divisors - (firstPart n gs lim steps 0 ()).ending.divisors) + (lim.second.getD (firstPart n gs lim steps 0 ()).ending.divisors - _) ≤ _
    cases lim.second with
    | none => dsimp only [Option.getD]; omega
    | some d => dsimp only [Option.getD]; omega

theorem spent_rounds : (spent lim (counted n gs lim)).rounds ≤ 2 * lim.rounds := by
  unfold counted M92Joint.find
  dsimp only
  split
  · exact Nat.le_trans (begun_le ..) (by omega)
  · exact Nat.le_trans (Nat.add_le_add (begun_le ..) (begun_le ..)) (by omega)

end Bounds

/-- The type has a place for a plain stop among the sums that were too long. The finder doesn't use it. -/
theorem told_stop {σ ν μ : Type} {E : Engine σ} {c : Caps} {x : End n gs σ ν μ} (y : Stop) : x.told E c ≠ .closed (.wide (.stop y)) := by
  have accepted : ∀ (limit : Nat) (D : Derivation), M83Sums.acceptWithin n gs limit D ≠ .wide (.stop y) := by
    intro limit D h
    unfold M83Sums.acceptWithin at h
    split at h <;> cases h
  intro h
  unfold End.told at h
  split at h
  · injection h with h
    unfold M83Sums.finish at h
    split at h
    · cases h
    · cases h
    · dsimp only at h
      split at h
      · split at h
        · exact accepted _ _ h
        · cases h
      · cases h
  · cases h

/-- **A miss that names no barrier is the stop "nothing new follows"**: no other cause is silent. -/
theorem unnamed_closed {ν μ : Type} {lim : Limits} {w : Notes ν μ} {s : ν} {e : μ} (ha : (M92Joint.find n gs lim w s e).found.answers = false)
    (h : (M92Joint.find n gs lim w s e).barriers = []) : (M92Joint.find n gs lim w s e).found = .sums (.told (.whole (.replied (.stopped .closed)))) := by
  unfold M92Joint.Result.barriers at h
  rw [ha, ite_eq_right Bool.false_ne_true] at h
  unfold M92Joint.find at ha h ⊢
  dsimp only at ha h ⊢
  by_cases k : (firstPart n gs lim w s e).told.answers = true
  · rw [ite_eq_left k] at ha
    exact absurd k (by rw [← one_answers, ha]; exact Bool.false_ne_true)
  · rw [ite_eq_right k] at ha h ⊢
    dsimp only at ha ⊢
    rw [two_answers] at ha
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
    obtain ⟨-, a1, a2⟩ := half_closed (Bool.eq_false_iff.mpr k) h1
    obtain ⟨b1, b2, b3⟩ := half_closed ha h2
    unfold two
    rw [show (firstPart n gs lim w s e).told.halt = none by rcases a2 with a | a <;> rw [a] <;> rfl, a1, b1, b2]
    rcases b3 with b | b
    · rw [b]; rfl
    · exact absurd b (told_stop _)

end Cleap.Bridge.M135Miss
