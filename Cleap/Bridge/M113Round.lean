import Cleap.Bridge.M113Guard

/-!
# Cleap.Bridge.M113Round: a finder whose rounds choose their guard (step M113, an experiment)

doc/TASK-LEAN-AFTER-928.md M113; doc/reports/REPORT-M113.md. The finder of step M92, but each round first looks at its facts and then picks a guard of `M113Guard`.

* `rounds`, `find`: the finder, for any `Pick`. `always_rounds`, `always_find`: with step M92's checks in every round it is step M92's finder.
* `rounds_below`: if in each round one guard is another one, or stops where `e` holds, then so do the rounds. `find_congr`: two picks that never differ give the same finder.
* `find_below`: a run of one pick that no table stopped is the other's.
* `rounds_notes`: what all guards keep of the notes, the finder keeps.

**Nothing here is trusted**, and no rule, table or command reads this module.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M113Round

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Stop Tab Eqn Corner Best start lowest tryPoint)
open Cleap.Bridge.M41Pair (Direction directions objective common)
open Cleap.Bridge.M57Bits (Op longest numbers len longest_le le_longest len_le)
open Cleap.Bridge.M63Joined (Left walk)
open Cleap.Bridge.M83Sums (Engine firstHalf secondHalf)
open Cleap.Bridge.M92Joint (Inner Caps Notes Kept Halt Way Out End note visit Limits Part Found Result one two)
open Cleap.Bridge.M95Reach (Reach Honest total weight start_bits)
open Cleap.Bridge.M113Guard

/-- **A round's guard, from the round's facts.** -/
abbrev Pick (ν : Type) := List (Src × Row) → Guard ν

/-! ## The rounds -/

section Rounds

variable {σ ν μ : Type} (E : Engine σ) (n : Nat) (gs : List Con) (c : Inner) (w : Notes ν μ)

/-- Step M92's, with a guard. -/
def bounds (g : Guard ν) : List Nat → Nat → Tab → Kept σ ν μ → Option (Out n gs) × Nat × Kept σ ν μ
  | [], fuel, _, a => (none, fuel, a)
  | j :: js, fuel, t, a =>
    let next := fun (t : Tab) (a : Kept σ ν μ) (fuel : Nat) => match visit n gs w t a with
      | (some r, a) => (some (.reply r), fuel, a)
      | (none, a) => bounds g js fuel t a
    match g.bound j fuel t a.tables with
    | .error (h, s) => (some (.halt (.step h)), fuel, { a with tables := s })
    | .ok ((.spent, fuel), s) => (some (.reply (.stopped .pivots)), fuel, { a with tables := s })
    | .ok ((.unbounded t, fuel), s) => next t { a with tables := s } fuel
    | .ok ((.bounded t r, fuel), s) =>
      let a := note w (.terms (t.parts r)) { a with tables := s }
      next t (a.add E n gs c w (.bound j) (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat) fuel

def sums (g : Guard ν) : List Direction → Nat → Tab → Kept σ ν μ → Option (Out n gs) × Nat × Kept σ ν μ
  | [], fuel, _, a => (none, fuel, a)
  | dir :: dirs, fuel, t, a =>
    let next := fun (t : Tab) (a : Kept σ ν μ) (fuel : Nat) =>
      let t := { t with eqns := t.eqns.filter (·.owner != .unknown n) }
      match visit n gs w t a with
      | (some r, a) => (some (.reply r), fuel, a)
      | (none, a) => sums g dirs fuel t a
    let a := note w (.objective t dir) a
    let z := objective n t dir
    match g.row z with
    | none =>
      match g.bound n fuel { t with eqns := t.eqns ++ [z] } a.tables with
      | .error (h, s) => (some (.halt (.step h)), fuel, { a with tables := s })
      | .ok ((.spent, fuel), s) => (some (.reply (.stopped .pivots)), fuel, { a with tables := s })
      | .ok ((.unbounded t, fuel), s) => next t { a with tables := s } fuel
      | .ok ((.bounded t r, fuel), s) =>
        let a := note w (.terms (t.parts r)) { a with tables := s }
        next t (a.add E n gs c w (.sum dir) (lowest (t.parts r)) common) fuel
    | some bits => (some (.halt (.objective bits)), fuel, a)

/-- **Each round picks its guard once**, before its first table is made. -/
def rounds (pick : Pick ν) : (k fuel allow : Nat) → Option Left → Kept σ ν μ → End n gs σ ν μ
  | 0, fuel, allow, left, a => ⟨.met (.reply (.stopped .rounds)), 0, fuel, allow, left, a, a⟩
  | k + 1, fuel, allow, left, a =>
    let facts := E.facts a.held.st
    let g := pick facts
    match g.solve fuel (start n facts) a.tables with
    | .error (h, s) => ⟨.table (.of h), k + 1, fuel, allow, left, a, { a with tables := s }⟩
    | .ok ((.spent, fuel), s) => ⟨.met (.reply (.stopped .pivots)), k + 1, fuel, allow, left, a, { a with tables := s }⟩
    | .ok ((.clash t r, fuel), s) =>
      let parts := (t.den, r.owner) :: t.parts r
      ⟨.met (.clash (lowest parts)), k + 1, fuel, allow, left, a, note w (.terms parts) { a with tables := s }⟩
    | .ok ((.reached t, fuel), s) => match visit n gs w t { a with tables := s } with
      | (some r, b) => ⟨.met (.reply r), k + 1, fuel, allow, left, a, b⟩
      | (none, b) => match bounds E n gs c w g (List.range n) fuel t b with
        | (some o, fuel, b) => ⟨o.way, k + 1, fuel, allow, left, a, b⟩
        | (none, fuel, b) => match sums E n gs c w g E.dirs fuel t b with
          | (some o, fuel, b) => ⟨o.way, k + 1, fuel, allow, left, a, b⟩
          | (none, fuel, b) =>
            let x := walk (fun a => E.idle a.held.st) (Kept.cut E n gs c w) facts allow b
            if E.same x.1.held.st a.held.st then
              ⟨.met ((E.quiet x.1.held.st).elim .archive fun s => .reply (.stopped s)), k + 1, fuel, x.2.1, left <|> x.2.2, a, x.1⟩
            else rounds pick k fuel x.2.1 (left <|> x.2.2) x.1

end Rounds

/-! ## Step M92's rounds -/

section Always

variable {σ ν μ : Type} (E : Engine σ) (n : Nat) (gs : List Con) (c : Inner) (w : Notes ν μ)

theorem always_bounds : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a : Kept σ ν μ),
    bounds E n gs c w (metered (w.meter c)) js fuel t a = M92Joint.bounds E n gs c w js fuel t a
  | [], _, _, _ => rfl
  | j :: js, fuel, t, a => by
    unfold bounds M92Joint.bounds
    rw [metered_bound, show bounds E n gs c w (metered (w.meter c)) js = M92Joint.bounds E n gs c w js from funext fun f => funext fun t => funext (always_bounds js f t)]
    generalize (w.meter c).bound j fuel t a.tables = x
    rcases x with ⟨_, _⟩ | ⟨⟨_ | _ | _, _⟩, _⟩ <;> rfl

theorem always_sums : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (a : Kept σ ν μ),
    sums E n gs c w (metered (w.meter c)) ds fuel t a = M92Joint.sums E n gs c w ds fuel t a
  | [], _, _, _ => rfl
  | d :: ds, fuel, t, a => by
    unfold sums M92Joint.sums
    dsimp only
    rw [metered_bound, show sums E n gs c w (metered (w.meter c)) ds = M92Joint.sums E n gs c w ds from funext fun f => funext fun t => funext (always_sums ds f t)]
    by_cases h : longest (numbers (objective n t d)) ≤ c.table
    · rw [ite_eq_left h, show (metered (w.meter c)).row (objective n t d) = none from ite_eq_left h]
      dsimp only
      generalize (w.meter c).bound n fuel _ _ = x
      rcases x with ⟨_, _⟩ | ⟨⟨_ | _ | _, _⟩, _⟩ <;> rfl
    · rw [ite_eq_right h, show (metered (w.meter c)).row (objective n t d) = some _ from ite_eq_right h]

/-- **With step M92's checks in every round these are its rounds**, notes included. -/
theorem always_rounds : ∀ (k fuel allow : Nat) (left : Option Left) (a : Kept σ ν μ),
    rounds E n gs c w (fun _ => metered (w.meter c)) k fuel allow left a = M92Joint.rounds E n gs c w k fuel allow left a
  | 0, _, _, _, _ => rfl
  | k + 1, fuel, allow, left, a => by
    unfold rounds M92Joint.rounds
    dsimp only
    rw [metered_solve, show bounds E n gs c w (metered (w.meter c)) = M92Joint.bounds E n gs c w from funext fun js => funext fun f => funext fun t => funext (always_bounds E n gs c w js f t),
      show sums E n gs c w (metered (w.meter c)) = M92Joint.sums E n gs c w from funext fun js => funext fun f => funext fun t => funext (always_sums E n gs c w js f t),
      show rounds E n gs c w (fun _ => metered (w.meter c)) k = M92Joint.rounds E n gs c w k from
        funext fun f => funext fun al => funext fun l => funext (always_rounds k f al l)]
    generalize (w.meter c).solve fuel _ _ = x
    rcases x with ⟨_, _⟩ | ⟨⟨_ | t | _, f⟩, s⟩
    · rfl
    · rfl
    · dsimp only
      generalize visit n gs w _ _ = x
      obtain ⟨_ | _, b⟩ := x
      · dsimp only
        generalize M92Joint.bounds E n gs c w _ _ _ _ = x
        obtain ⟨_ | _, f, b⟩ := x
        · dsimp only
          generalize M92Joint.sums E n gs c w _ _ _ _ = x
          obtain ⟨_ | _, f, b⟩ := x <;> rfl
        · rfl
      · rfl
    · rfl

end Always

/-! ## Two picks -/

section Below

variable {σ ν μ : Type} {E : Engine σ} {n : Nat} {gs : List Con} {c : Inner} {w : Notes ν μ} {e : Prop} {P : Tab → Prop} {g g' : Guard ν}
  {dirs : List Direction}

/-- What a round needs of its two guards, beside `Below`. -/
structure Fits (e : Prop) (n : Nat) (dirs : List Direction) (P : Tab → Prop) (g g' : Guard ν) : Prop extends Below e P g g' where
  sub : ∀ {t : Tab}, P t → P { t with eqns := t.eqns.filter (·.owner != .unknown n) }
  row : ∀ {t : Tab}, P t → ∀ dir ∈ dirs, (e ∧ g.row (objective n t dir) ≠ none) ∨
    (g.row (objective n t dir) = g'.row (objective n t dir) ∧ (g.row (objective n t dir) = none → P { t with eqns := t.eqns ++ [objective n t dir] }))

/-- A halt at a table. -/
def Halts : Option (Out n gs) → Prop
  | some (.halt _) => True
  | _ => False

theorem visit_eq (t : Tab) (a : Kept σ ν μ) : ∃ o b, visit n gs w t a = (o, b) := ⟨_, _, rfl⟩

theorem bounds_below (b : Below e P g g') : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a : Kept σ ν μ), P t →
    (e ∧ Halts (bounds E n gs c w g js fuel t a).1) ∨ bounds E n gs c w g js fuel t a = bounds E n gs c w g' js fuel t a
  | [], _, _, _, _ => .inr rfl
  | j :: js, fuel, t, a, h => by
    have next : ∀ (t : Tab) (a : Kept σ ν μ) (fuel : Nat), P t →
        let f : Guard ν → Option (Out n gs) × Nat × Kept σ ν μ := fun g => (match visit n gs w t a with
          | (some r, a) => (some (.reply r), fuel, a)
          | (none, a) => bounds E n gs c w g js fuel t a)
        (e ∧ Halts (f g).1) ∨ f g = f g' := by
      intro t a fuel h
      obtain ⟨o, d, k⟩ := visit_eq (n := n) (gs := gs) (w := w) t a
      dsimp only
      rw [k]
      cases o with
      | some => exact .inr rfl
      | none => exact bounds_below b js fuel t d h
    unfold bounds
    dsimp only
    rcases b.bound j fuel t a.tables h with ⟨he, k, hk⟩ | ⟨hk, hP⟩
    · rw [hk]; exact .inl ⟨he, trivial⟩
    · rw [← hk]
      cases hx : g.bound j fuel t a.tables with
      | error => exact .inr rfl
      | ok x =>
        have hP := hP x hx
        obtain ⟨⟨x, f⟩, s⟩ := x
        cases x with
        | spent => exact .inr rfl
        | unbounded t => exact next t _ f hP
        | bounded t r => exact next t _ f hP

theorem sums_below (b : Fits e n dirs P g g') : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (a : Kept σ ν μ), (∀ d ∈ ds, d ∈ dirs) → P t →
    (e ∧ Halts (sums E n gs c w g ds fuel t a).1) ∨ sums E n gs c w g ds fuel t a = sums E n gs c w g' ds fuel t a
  | [], _, _, _, _, _ => .inr rfl
  | d :: ds, fuel, t, a, hd, h => by
    have next : ∀ (t : Tab) (a : Kept σ ν μ) (fuel : Nat), P t →
        let f : Guard ν → Option (Out n gs) × Nat × Kept σ ν μ := fun g => (match visit n gs w { t with eqns := t.eqns.filter (·.owner != .unknown n) } a with
          | (some r, a) => (some (.reply r), fuel, a)
          | (none, a) => sums E n gs c w g ds fuel { t with eqns := t.eqns.filter (·.owner != .unknown n) } a)
        (e ∧ Halts (f g).1) ∨ f g = f g' := by
      intro t a fuel h
      have h := b.sub h
      dsimp only
      generalize ({ t with eqns := t.eqns.filter (·.owner != .unknown n) } : Tab) = t at h ⊢
      obtain ⟨o, d, k⟩ := visit_eq (n := n) (gs := gs) (w := w) t a
      rw [k]
      cases o with
      | some => exact .inr rfl
      | none => exact sums_below b ds fuel t d (fun x hx => hd x (.tail _ hx)) h
    unfold sums
    dsimp only
    rcases b.row h d (hd d (.head _)) with ⟨he, hr⟩ | ⟨hr, hz⟩
    · cases hx : g.row (objective n t d) with
      | none => exact absurd hx hr
      | some => exact .inl ⟨he, trivial⟩
    · rw [← hr]
      cases hx : g.row (objective n t d) with
      | some => exact .inr rfl
      | none =>
        dsimp only
        rcases b.bound n fuel _ (note w (.objective t d) a).tables (hz hx) with ⟨he, k, hk⟩ | ⟨hk, hP⟩
        · rw [hk]; exact .inl ⟨he, trivial⟩
        · rw [← hk]
          cases hx : g.bound n fuel { t with eqns := t.eqns ++ [objective n t d] } (note w (.objective t d) a).tables with
          | error => exact .inr rfl
          | ok x =>
            have hP := hP x hx
            obtain ⟨⟨x, f⟩, s⟩ := x
            cases x with
            | spent => exact .inr rfl
            | unbounded t => exact next t _ f hP
            | bounded t r => exact next t _ f hP

/-- What a round needs of its two guards: `P` holds of its first table, if `g` lets it through. -/
structure Suits (e : Prop) (n : Nat) (dirs : List Direction) (first : Tab) (g g' : Guard ν) : Prop where
  fits : ∃ P : Tab → Prop, Fits e n dirs P g g' ∧ ∀ s, Rel e (fun _ => P first) (g.enter first s) (g'.enter first s)

def Tabled (x : End n gs σ ν μ) : Prop := match x.way with
  | .table _ => True
  | .met _ => False

/-- **The rounds of one pick are those of the other**, or they stop at a table where `e` allows it. -/
theorem rounds_below {pick pick' : Pick ν} (h : ∀ facts, Suits e n E.dirs (start n facts) (pick facts) (pick' facts)) : ∀ (k fuel allow : Nat) (left : Option Left) (a : Kept σ ν μ),
    (e ∧ Tabled (rounds E n gs c w pick k fuel allow left a)) ∨ rounds E n gs c w pick k fuel allow left a = rounds E n gs c w pick' k fuel allow left a
  | 0, _, _, _, _ => .inr rfl
  | k + 1, fuel, allow, left, a => by
    obtain ⟨P, b, h0⟩ := (h (E.facts a.held.st)).fits
    unfold rounds
    dsimp only
    generalize pick (E.facts a.held.st) = g at b h0 ⊢
    generalize pick' (E.facts a.held.st) = g' at b h0 ⊢
    generalize start n (E.facts a.held.st) = t at h0 ⊢
    have hs : Rel e (fun x => OnCorner P x.1.1) (g.solve fuel t a.tables) (g'.solve fuel t a.tables) := by
      unfold Guard.solve
      rcases h0 a.tables with ⟨he, x, hx⟩ | ⟨hx, hP⟩
      · rw [hx]; exact .inl ⟨he, x, rfl⟩
      · rw [← hx]
        cases hy : g.enter t a.tables with
        | error => exact .error
        | ok y =>
          dsimp only
          rcases b.toBelow.settle fuel t y.2 (hP y hy) with ⟨he, x, hx⟩ | ⟨hx, hQ⟩
          · rw [hx]; exact .inl ⟨he, _, rfl⟩
          · rw [← hx]
            cases hz : g.settle fuel t y.2 with
            | error => exact .error
            | ok z => exact .ok (hQ z hz)
    rcases hs with ⟨he, x, hx⟩ | ⟨hx, hP⟩
    · rw [hx]; exact .inl ⟨he, trivial⟩
    · rw [← hx]
      cases hy : g.solve fuel t a.tables with
      | error => exact .inr rfl
      | ok y =>
        have hP := hP y hy
        obtain ⟨⟨y, f⟩, s⟩ := y
        cases y with
        | spent => exact .inr rfl
        | clash => exact .inr rfl
        | reached t =>
          dsimp only
          obtain ⟨o, d, k1⟩ := visit_eq (n := n) (gs := gs) (w := w) t { a with tables := s }
          rw [k1]
          cases o with
          | some => exact .inr rfl
          | none =>
            dsimp only
            rcases bounds_below (E := E) (n := n) (gs := gs) (c := c) (w := w) b.toBelow (List.range n) f t d hP with ⟨he, hh⟩ | hh
            · generalize bounds E n gs c w g (List.range n) f t d = x at hh ⊢
              obtain ⟨o, _, _⟩ := x
              match o, hh with
              | some (.halt _), _ => exact .inl ⟨he, trivial⟩
            · rw [← hh]
              generalize bounds E n gs c w g (List.range n) f t d = x
              obtain ⟨o, f, d⟩ := x
              cases o with
              | some => exact .inr rfl
              | none =>
                dsimp only
                rcases sums_below (E := E) (n := n) (gs := gs) (c := c) (w := w) b E.dirs f t d (fun _ h => h) hP with ⟨he, hh⟩ | hh
                · generalize sums E n gs c w g E.dirs f t d = x at hh ⊢
                  obtain ⟨o, _, _⟩ := x
                  match o, hh with
                  | some (.halt _), _ => exact .inl ⟨he, trivial⟩
                · rw [← hh]
                  generalize sums E n gs c w g E.dirs f t d = x
                  obtain ⟨o, f, d⟩ := x
                  cases o with
                  | some => exact .inr rfl
                  | none =>
                    dsimp only
                    split
                    · exact .inr rfl
                    · exact rounds_below h k ..

end Below

/-! ## The finder -/

section Finder

variable {ν μ : Type} (n : Nat) (gs : List Con) (lim : Limits) (w : Notes ν μ) (pick : Pick ν) (s : ν) (e : μ)

def firstPart : Part n gs M30Bound.State ν μ :=
  let E := firstHalf n gs lim.facts lim.early
  let x := rounds E n gs lim.caps.inner w pick lim.rounds lim.pivots lim.divisors none ⟨{ st := M46Allow.initial gs }, s, e⟩
  ⟨x.told E lim.caps, x⟩

def laterPart (a : Part n gs M30Bound.State ν μ) : Part n gs M51Retire.State ν μ :=
  let E := secondHalf n gs lim.toLimits lim.early
  let used := lim.pivots - a.ending.pivots
  let x := rounds E n gs lim.caps.inner w pick lim.rounds (lim.pivots - used) (lim.second.getD a.ending.divisors) none
    ⟨{ st := M51Retire.initial gs }, a.ending.last.tables, a.ending.last.events⟩
  ⟨x.told E lim.caps, x⟩

/-- **Step M92's finder, with a pick.** -/
def find : Result n gs ν μ :=
  let a := firstPart n gs lim w pick s e
  if a.told.answers then ⟨one a, a, none⟩
  else
    let b := laterPart n gs lim w pick a
    ⟨two a b, a, some b⟩

theorem always_find : find n gs lim w (fun _ => metered (w.meter lim.caps.inner)) s e = M92Joint.find n gs lim w s e := by
  unfold find M92Joint.find firstPart M92Joint.firstPart laterPart M92Joint.laterPart
  dsimp only
  simp only [always_rounds]

variable {n gs lim w pick s e}

/-- **Two picks that never differ give the same finder.** -/
theorem find_congr {pick' : Pick ν} (h : ∀ dirs, (dirs = [] ∨ dirs = directions {} n) → ∀ facts, Suits False n dirs (start n facts) (pick facts) (pick' facts)) :
    find n gs lim w pick s e = find n gs lim w pick' s e := by
  have eq {σ : Type} (E : Engine σ) (hE : E.dirs = [] ∨ E.dirs = directions {} n) (k f al : Nat) (l : Option Left) (a : Kept σ ν μ) :
      rounds E n gs lim.caps.inner w pick k f al l a = rounds E n gs lim.caps.inner w pick' k f al l a :=
    (rounds_below (h E.dirs hE) k f al l a).elim (fun h => h.1.elim) id
  unfold find firstPart laterPart
  dsimp only
  simp only [eq _ (.inl rfl : (firstHalf n gs lim.facts lim.early).dirs = [] ∨ _), eq _ (.inr rfl : (secondHalf n gs lim.toLimits lim.early).dirs = [] ∨ _)]

theorem told_halt {σ : Type} {E : Engine σ} {c : Caps} {x : End n gs σ ν μ} (h : (x.told E c).halt = none) : ¬ Tabled x := by
  unfold End.told at h
  unfold Tabled
  generalize x.way = o at h ⊢
  cases o with
  | met => exact id
  | table => cases h

/-- **A run that no table stopped is also the other pick's.** -/
theorem find_below {pick' : Pick ν} (h : ∀ dirs, (dirs = [] ∨ dirs = directions {} n) → ∀ facts, Suits True n dirs (start n facts) (pick facts) (pick' facts))
    (u : (find n gs lim w pick s e).untabled = true) : find n gs lim w pick s e = find n gs lim w pick' s e := by
  have eq {σ : Type} (E : Engine σ) (hE : E.dirs = [] ∨ E.dirs = directions {} n) (k f al : Nat) (l : Option Left) (a : Kept σ ν μ)
      (h1 : ¬ Tabled (rounds E n gs lim.caps.inner w pick k f al l a)) :
      rounds E n gs lim.caps.inner w pick k f al l a = rounds E n gs lim.caps.inner w pick' k f al l a :=
    (rounds_below (h E.dirs hE) k f al l a).elim (fun h => absurd h.2 h1) id
  have h1 : (firstPart n gs lim w pick s e).told.halt = none → firstPart n gs lim w pick s e = firstPart n gs lim w pick' s e := fun h => by
    unfold firstPart at h ⊢
    dsimp only at h ⊢
    rw [← eq _ (.inl rfl) _ _ _ _ _ (told_halt h)]
  have h2 : ∀ a, (laterPart n gs lim w pick a).told.halt = none → laterPart n gs lim w pick a = laterPart n gs lim w pick' a := fun a h => by
    unfold laterPart at h ⊢
    dsimp only at h ⊢
    rw [← eq _ (.inr rfl) _ _ _ _ _ (told_halt h)]
  unfold find at u ⊢
  dsimp only at u ⊢
  by_cases ha : (firstPart n gs lim w pick s e).told.answers = true
  · rw [ite_eq_left ha] at u ⊢
    have h3 := h1 (Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp u).1)
    rw [← h3, ite_eq_left ha]
  · rw [ite_eq_right ha] at u ⊢
    have u := Bool.and_eq_true_iff.mp u
    have h3 := h1 (Option.isNone_iff_eq_none.mp u.1)
    rw [← h3, ite_eq_right ha, ← h2 _ (Option.isNone_iff_eq_none.mp u.2)]

end Finder

/-! ## What is noted -/

section Noted

variable {σ ν μ : Type} {E : Engine σ} {n : Nat} {gs : List Con} {c : Inner} {w : Notes ν μ} {I : ν → Prop} {P : Tab → Prop} {g : Guard ν}

/-- What a guard of a round keeps, with the finder's own changes of the table. -/
structure Keeps (n : Nat) (I : ν → Prop) (P : Tab → Prop) (g : Guard ν) : Prop extends M113Guard.Notes I P g where
  sub : ∀ {t : Tab}, P t → P { t with eqns := t.eqns.filter (·.owner != .unknown n) }
  row : ∀ {t : Tab}, P t → ∀ dir, g.row (objective n t dir) = none → P { t with eqns := t.eqns ++ [objective n t dir] }

theorem visit_tables (t : Tab) (a : Kept σ ν μ) : (visit n gs w t a).2.tables = a.tables := by
  unfold visit; cases t.corner n <;> rfl

theorem add_tables (a : Kept σ ν μ) (p : M83Sums.Place) (ps : List (Int × Src)) (d : Row → Nat) : (a.add E n gs c w p ps d).tables = a.tables := by
  unfold Kept.add; dsimp only; split <;> rfl

theorem bounds_notes (b : Keeps n I P g) : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a : Kept σ ν μ), P t → I a.tables →
    let x := bounds E n gs c w g js fuel t a
    I x.2.2.tables
  | [], _, _, _, _, h => h
  | j :: js, fuel, t, a, h, hs => by
    have next (t : Tab) (a : Kept σ ν μ) (fuel : Nat) (h : P t) (hs : I a.tables) : I (match visit n gs w t a with
        | (some r, a) => ((some (.reply r), fuel, a) : Option (Out n gs) × Nat × Kept σ ν μ)
        | (none, a) => bounds E n gs c w g js fuel t a).2.2.tables := by
      have k := visit_tables (n := n) (gs := gs) (w := w) t a
      generalize visit n gs w t a = v at k ⊢
      obtain ⟨o, d⟩ := v
      cases o with
      | some => exact (show d.tables = a.tables from k) ▸ hs
      | none => exact bounds_notes b js fuel t d h ((show d.tables = a.tables from k) ▸ hs)
    unfold bounds
    dsimp only
    have k := b.toNotes.bound j fuel t h hs
    cases hx : g.bound j fuel t a.tables with
    | error x => rw [hx] at k; exact k
    | ok x =>
      rw [hx] at k
      obtain ⟨⟨x, f⟩, s⟩ := x
      cases x with
      | spent => exact k.1
      | unbounded t => exact next t _ f k.2 k.1
      | bounded t r => exact next t _ f k.2 (by rw [add_tables]; exact k.1)

theorem sums_notes (b : Keeps n I P g) : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (a : Kept σ ν μ), P t → I a.tables →
    let x := sums E n gs c w g ds fuel t a
    I x.2.2.tables
  | [], _, _, _, _, h => h
  | d :: ds, fuel, t, a, h, hs => by
    have next (t : Tab) (a : Kept σ ν μ) (fuel : Nat) (h : P t) (hs : I a.tables) : I (match visit n gs w { t with eqns := t.eqns.filter (·.owner != Src.unknown n) } a with
        | (some r, a) => ((some (.reply r), fuel, a) : Option (Out n gs) × Nat × Kept σ ν μ)
        | (none, a) => sums E n gs c w g ds fuel { t with eqns := t.eqns.filter (·.owner != Src.unknown n) } a).2.2.tables := by
      have h := b.sub h
      generalize ({ t with eqns := t.eqns.filter (·.owner != .unknown n) } : Tab) = t at h ⊢
      have k := visit_tables (n := n) (gs := gs) (w := w) t a
      generalize visit n gs w t a = v at k ⊢
      obtain ⟨o, d⟩ := v
      cases o with
      | some => exact (show d.tables = a.tables from k) ▸ hs
      | none => exact sums_notes b ds fuel t d h ((show d.tables = a.tables from k) ▸ hs)
    unfold sums
    dsimp only
    cases hr : g.row (objective n t d) with
    | some => exact hs
    | none =>
      dsimp only
      have k := b.toNotes.bound n fuel _ (b.row h d hr) hs
      have ha : (note w (.objective t d) a).tables = a.tables := rfl
      rw [ha]
      cases hx : g.bound n fuel { t with eqns := t.eqns ++ [objective n t d] } a.tables with
      | error x => rw [hx] at k; exact k
      | ok x =>
        rw [hx] at k
        obtain ⟨⟨x, f⟩, s⟩ := x
        cases x with
        | spent => exact k.1
        | unbounded t => exact next t _ f k.2 k.1
        | bounded t r => exact next t _ f k.2 (by rw [add_tables]; exact k.1)

theorem walk_tables (idle : Kept σ ν μ → Bool) (facts : List (Src × Row)) (allow : Nat) (a : Kept σ ν μ) :
    (walk idle (Kept.cut E n gs c w) facts allow a).1.tables = a.tables := by
  have divs : ∀ (s : Src) (r : Row) (todo allow d : Nat) (a : Kept σ ν μ),
      (M63Joined.divisors idle (Kept.cut E n gs c w) s r allow todo d a).1.tables = a.tables := by
    intro s r todo
    induction todo with
    | zero => intro allow d a; unfold M63Joined.divisors; rfl
    | succ todo ih =>
      intro allow d a
      cases allow with
      | zero => unfold M63Joined.divisors; rfl
      | succ allow =>
        unfold M63Joined.divisors
        split
        · rfl
        · exact (ih _ _ _).trans (add_tables ..)
  induction facts generalizing allow a with
  | nil => rfl
  | cons f facts ih =>
    obtain ⟨s, r⟩ := f
    unfold walk
    have k := divs s r (M46Allow.largest r - 1) allow 2 a
    generalize M63Joined.divisors idle (Kept.cut E n gs c w) s r allow _ 2 a = x at k ⊢
    obtain ⟨b, l, m⟩ := x
    cases m with
    | some => exact k
    | none => exact (ih l b).trans k

/-- **What every round's guard keeps of the notes, the rounds keep**, however they end. -/
theorem rounds_notes {pick : Pick ν} (h : ∀ facts, ∃ P, Keeps n I P (pick facts)) : ∀ (k fuel allow : Nat) (left : Option Left) (a : Kept σ ν μ), I a.tables →
    I (rounds E n gs c w pick k fuel allow left a).last.tables
  | 0, _, _, _, _, hs => hs
  | k + 1, fuel, allow, left, a, hs => by
    obtain ⟨P, b⟩ := h (E.facts a.held.st)
    unfold rounds
    dsimp only
    generalize pick (E.facts a.held.st) = g at b ⊢
    have ks : match g.solve fuel (start n (E.facts a.held.st)) a.tables with | .ok (x, s) => I s ∧ OnCorner P x.1 | .error (_, s) => I s := by
      unfold Guard.solve
      have k := b.enter (start n (E.facts a.held.st)) hs
      cases hx : g.enter (start n (E.facts a.held.st)) a.tables with
      | error => rw [hx] at k; exact k
      | ok x =>
        rw [hx] at k
        have k := b.toNotes.settle fuel _ k.2 k.1
        dsimp only
        cases hy : g.settle fuel (start n (E.facts a.held.st)) x.2 with
        | error => rw [hy] at k; exact k
        | ok => rw [hy] at k; exact k
    cases hx : g.solve fuel (start n (E.facts a.held.st)) a.tables with
    | error => rw [hx] at ks; exact ks
    | ok x =>
      rw [hx] at ks
      obtain ⟨⟨x, f⟩, s⟩ := x
      cases x with
      | spent => exact ks.1
      | clash => exact ks.1
      | reached t =>
        dsimp only
        have k1 := visit_tables (n := n) (gs := gs) (w := w) t { a with tables := s }
        generalize visit n gs w t { a with tables := s } = v at k1 ⊢
        obtain ⟨o, d⟩ := v
        have k5 : I d.tables := (show d.tables = s from k1) ▸ ks.1
        cases o with
        | some => exact k5
        | none =>
          dsimp only
          have k2 := bounds_notes (E := E) (gs := gs) (c := c) (w := w) b (List.range n) f t d ks.2 k5
          generalize bounds E n gs c w g (List.range n) f t d = x at k2 ⊢
          obtain ⟨o, f, d⟩ := x
          cases o with
          | some => exact k2
          | none =>
            dsimp only
            have k3 := sums_notes (E := E) (gs := gs) (c := c) (w := w) b E.dirs f t d ks.2 k2
            generalize sums E n gs c w g E.dirs f t d = x at k3 ⊢
            obtain ⟨o, f, d⟩ := x
            cases o with
            | some => exact k3
            | none =>
              dsimp only
              have k4 := walk_tables (E := E) (n := n) (gs := gs) (c := c) (w := w) (fun a => E.idle a.held.st) (E.facts a.held.st) allow d
              split
              · exact k4 ▸ k3
              · exact rounds_notes h k _ _ _ _ (k4 ▸ k3)

end Noted

end Cleap.Bridge.M113Round
