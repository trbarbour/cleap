import Cleap.Bridge.M46Allow
import Cleap.Bridge.M66Width

/-!
# Cleap.Bridge.M66Find: step M46's finder with a limit on the numbers of each sum (step M66, an experiment)

doc/TASK-LEAN-AFTER-726.md M66; doc/reports/REPORT-M66.md. Each fact of step M30's finder is a sum of rows, often divided afterwards. Here the length of the sum's
numbers is estimated first (`M66Width`), and a sum that may pass the limit isn't made. The finder goes on without that fact, and a stop then names the first one that
it did without. **The steps of the simplex method and the divisors have their own limits, as before. The numbers in the simplex tables have none here.**

* `find`, `seek`, `seekValue`: the finder. Its answers have step M30's type `Reply`, with the same evidence.
* `find_same`: where no sum was refused, reply and work are those of step M46's finder. `find_more`: a larger limit then changes nothing.
  `find_wide`: otherwise a stop names the first refused sum.
* `add_width`: what is made under the limit has no longer number.
* `seek_excl`, `seekValue_excl`, `seek_result`: what the answers say of the original term, for each limit.
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M66Find

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (State Tab Reply Stop start tryPoint lowest push accept pruned)
open Cleap.Bridge.M46Allow (Missed Cut walk)
open Cleap.Bridge.M66Width

/-! ## One fact -/

/-- What a sum was meant for. -/
inductive Place where
  /-- The upper bound of an unknown. -/
  | bound (unknown : Nat)
  /-- A fact divided by this number. -/
  | cut (divisor : Nat)
  /-- The sum that can't hold, and would end the search. -/
  | clash
  deriving DecidableEq, Repr

/-- A sum that wasn't made, with its estimate. -/
structure Wide where
  place : Place
  bits : Nat
  deriving DecidableEq, Repr

/-- The estimate for the sum that `push` makes. Where step M23 gives no row nothing is estimated. -/
def needSum (n : Nat) (gs : List Con) (lines : List Line) (parts : List (Int × Src)) : Nat :=
  match loads n (M23Round.find n gs lines lines.length) parts with
  | .ok l => l.bits
  | .error _ => 0

/-- The estimate for what `State.add` makes. It takes one fact that is taken once as it is, without a sum. -/
def need (n : Nat) (gs : List Con) (lines : List Line) : List (Int × Src) → Nat
  | [(1, _)] => 0
  | parts => needSum n gs lines parts

/-- Step M30's facts, and the first sum that was refused. -/
structure Kept where
  st : State
  wide : Option Wide

/-- As `State.add`, if the gate lets the estimate through. -/
def Kept.add (gate : Nat → Bool) (n : Nat) (gs : List Con) (limit : Nat) (k : Kept) (place : Place) (parts : List (Int × Src)) (divisor : Row → Nat) : Kept :=
  let w := need n gs k.st.lines parts
  if gate w then { k with st := k.st.add n gs limit parts divisor } else { k with wide := k.wide <|> some ⟨place, w⟩ }

def Kept.cut (gate : Nat → Bool) (n : Nat) (gs : List Con) (limit : Nat) (k : Kept) (c : Cut) : Kept := k.add gate n gs limit (.cut c.2) c.1 fun _ => c.2

/-! ## The finder -/

/-- As in step M30: the bounds of the unknowns, or a reply on the way. -/
def bounds (gate : Nat → Bool) (n : Nat) (gs : List Con) (limit : Nat) : List Nat → Nat → Tab → Kept → Option (Reply n gs) × Kept × Nat
  | [], fuel, _, k => (none, k, fuel)
  | j :: js, fuel, t, k =>
    let next := fun (t : Tab) (k : Kept) (fuel : Nat) => match (t.corner n).bind (tryPoint n gs) with
      | some r => (some r, k, fuel)
      | none => bounds gate n gs limit js fuel t k
    match t.bound j fuel with
    | (.spent, fuel) => (some (.stopped .pivots), k, fuel)
    | (.unbounded t, fuel) => next t k fuel
    | (.bounded t r, fuel) => next t (k.add gate n gs limit (.bound j) (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat) fuel

/-- A round up to its cuts. It ends with a reply, or without one if the last sum was refused. -/
inductive Before (n : Nat) (gs : List Con) where
  | done (r : Option (Reply n gs)) (k : Kept) (fuel : Nat)
  | go (k : Kept) (fuel : Nat)

def before (gate : Nat → Bool) (n : Nat) (gs : List Con) (limit fuel : Nat) (k : Kept) : Before n gs :=
  match (start n k.st.facts).settle fuel with
  | (.spent, fuel) => .done (some (.stopped .pivots)) k fuel
  | (.clash t r, fuel) =>
    let parts := lowest ((t.den, r.owner) :: t.parts r)
    let w := needSum n gs k.st.lines parts
    if gate w then .done (some (match push n gs k.st.lines (.sum parts) with
      | some (lines, s, _) => accept n gs (pruned ⟨lines, s⟩)
      | none => .stopped (.refused none))) k fuel
    else .done none { k with wide := k.wide <|> some ⟨.clash, w⟩ } fuel
  | (.reached t, fuel) => match (t.corner n).bind (tryPoint n gs) with
    | some r => .done (some r) k fuel
    | none => match bounds gate n gs limit (List.range n) fuel t k with
      | (some r, k, fuel) => .done (some r) k fuel
      | (none, k, fuel) => .go k fuel

/-- What the rounds leave. -/
structure Rest (n : Nat) (gs : List Con) where
  /-- Nothing if the table had a contradiction whose sum was refused. -/
  reply : Option (Reply n gs)
  rounds : Nat
  fuel : Nat
  allow : Nat
  facts : Nat
  missed : Option Missed
  wide : Option Wide

def rounds (gate : Nat → Bool) (n : Nat) (gs : List Con) (limit : Nat) : (left fuel allow : Nat) → Option Missed → Kept → Rest n gs
  | 0, fuel, allow, missed, k => ⟨some (.stopped .rounds), 0, fuel, allow, k.st.facts.length, missed, k.wide⟩
  | left + 1, fuel, allow, missed, k => match before gate n gs limit fuel k with
    | .done r k' fuel => ⟨r, left + 1, fuel, allow, k.st.facts.length, missed, k'.wide⟩
    | .go k' fuel =>
      let (k', allow, m) := walk (Kept.cut gate n gs limit) k.st.facts allow k'
      let missed := missed <|> m
      if k'.st.facts.length = k.st.facts.length then
        ⟨some (.stopped (if k'.st.full then .facts else .closed)), left + 1, fuel, allow, k.st.facts.length, missed, k'.wide⟩
      else rounds gate n gs limit left fuel allow missed k'

/-- **What comes back**: an answer, a stop of step M46's kind, or a stop after a sum was refused. None of the stops says anything about the rows. -/
inductive Found (n : Nat) (gs : List Con) where
  | replied (r : Reply n gs)
  | short (first : Missed) (why : Stop)
  /-- A sum was refused, and perhaps a divisor was missed as well. Without an outer reason, the refused sum was the last one of a derivation. -/
  | wide (first : Wide) (missed : Option Missed) (why : Option Stop)

variable {n : Nat} {gs : List Con}

def conclude : Option (Reply n gs) → Option Missed → Option Wide → Found n gs
  | some (.stopped why), m, some w => .wide w m (some why)
  | some (.stopped why), some m, none => .short m why
  | some r, _, _ => .replied r
  | none, m, some w => .wide w m none
  | none, _, none => .replied (.stopped (.refused none))

structure Limits extends M46Allow.Limits where
  /-- For the numbers of each sum, its products and running sums included. -/
  bits : Nat := 64

/-- **The finder**, for `n` unknowns and the rows `gs`. -/
def find (lim : Limits) (n : Nat) (gs : List Con) : Found n gs × M46Allow.Work :=
  let e := rounds (· ≤ lim.bits) n gs lim.facts lim.rounds lim.pivots lim.divisors none ⟨M46Allow.initial gs, none⟩
  (conclude e.reply e.missed e.wide, ⟨⟨lim.rounds - e.rounds, lim.pivots - e.fuel, e.facts⟩, lim.divisors - e.allow⟩)

/-- Whether a sum was refused somewhere. An answer can still have been found. -/
def refused (lim : Limits) (n : Nat) (gs : List Con) : Option Wide :=
  (rounds (· ≤ lim.bits) n gs lim.facts lim.rounds lim.pivots lim.divisors none ⟨M46Allow.initial gs, none⟩).wide

/-! ## What the limit keeps out -/

/-- **A sum under the limit has no longer number on its way.** This is about each sum that `push` makes, also about one of a single fact. -/
theorem sum_width {bits : Nat} {lines : List Line} {parts : List (Int × Src)} (h : needSum n gs lines parts ≤ bits)
    {r : Row} (hr : total n (M23Round.find n gs lines lines.length) parts = .ok r) :
    ∀ x ∈ formed n (M23Round.find n gs lines lines.length) parts, size x.natAbs ≤ bits := by
  unfold needSum at h
  split at h
  · rename_i l hl; exact fun x hx => Nat.le_trans (formed_size hl x hx) h
  · rename_i w hl; rw [loads_error.mp hl] at hr; cases hr

/-- The same for `State.add`, which makes no sum of one fact that is taken once. -/
theorem add_width {bits : Nat} {lines : List Line} {parts : List (Int × Src)} (h : need n gs lines parts ≤ bits) (hp : ∀ s, parts ≠ [(1, s)])
    {r : Row} (hr : total n (M23Round.find n gs lines lines.length) parts = .ok r) :
    ∀ x ∈ formed n (M23Round.find n gs lines lines.length) parts, size x.natAbs ≤ bits := by
  unfold need at h
  split at h
  · rename_i s; exact absurd rfl (hp s)
  · exact sum_width h hr

/-! ## Two gates -/

/-- **A gate that lets more through changes nothing where the first one refused nothing.** This is the statement for one step after another. -/
def Same (k k' : Kept) : Prop := k.wide = none → k' = k

theorem or_none {α : Type} {a b : Option α} (h : (a <|> b) = none) : a = none ∧ b = none := by
  cases a with
  | none => exact ⟨rfl, h⟩
  | some _ => cases h

section Gates

variable {g g' : Nat → Bool} (hg : ∀ w, g w = true → g' w = true)
include hg

theorem add_same {limit : Nat} {k k' : Kept} (h : Same k k') (place : Place) (parts : List (Int × Src)) (divisor : Row → Nat) :
    Same (k.add g n gs limit place parts divisor) (k'.add g' n gs limit place parts divisor) := by
  intro hw
  unfold Kept.add at hw ⊢
  dsimp only at hw ⊢
  split at hw
  · rename_i hk
    have := h hw
    subst this
    rw [ite_eq_left hk, ite_eq_left (hg _ hk)]
  · exact nomatch (or_none hw).2

theorem bounds_same (limit : Nat) : ∀ (js : List Nat) (fuel : Nat) (t : Tab) {k k' : Kept}, Same k k' →
    (bounds g n gs limit js fuel t k).2.1.wide = none → k.wide = none ∧ bounds g' n gs limit js fuel t k' = bounds g n gs limit js fuel t k
  | [], _, _, k, k', h, hw => ⟨hw, by rw [h hw]; rfl⟩
  | j :: js, fuel, t, k, k', h, hw => by
    have next : ∀ (t : Tab) (fuel : Nat) {q q' : Kept}, Same q q' → (match (t.corner n).bind (tryPoint n gs) with
          | some r => (some r, q, fuel)
          | none => bounds g n gs limit js fuel t q).2.1.wide = none →
        q.wide = none ∧ (match (t.corner n).bind (tryPoint n gs) with
          | some r => (some r, q', fuel)
          | none => bounds g' n gs limit js fuel t q') = (match (t.corner n).bind (tryPoint n gs) with
          | some r => (some r, q, fuel)
          | none => bounds g n gs limit js fuel t q) := by
      intro t fuel q q' hq hw
      generalize (t.corner n).bind (tryPoint n gs) = p at hw ⊢
      cases p with
      | some r => exact ⟨hw, by rw [hq hw]⟩
      | none => exact bounds_same limit js fuel t hq hw
    rw [bounds] at hw
    rw [bounds, bounds]
    generalize t.bound j fuel = b at hw ⊢
    obtain ⟨b, fuel⟩ := b
    cases b with
    | spent => exact ⟨hw, by rw [h hw]⟩
    | unbounded t => exact next t fuel h hw
    | bounded t r =>
      obtain ⟨h1, h2⟩ := next t fuel (add_same hg h (.bound j) _ _) hw
      refine ⟨?_, h2⟩
      unfold Kept.add at h1
      dsimp only at h1
      split at h1
      · exact h1
      · exact (or_none h1).1

theorem walk_same {limit : Nat} : ∀ (facts : List (Src × Row)) (allow : Nat) {k k' : Kept}, Same k k' →
    (walk (Kept.cut g n gs limit) facts allow k).1.wide = none →
    k.wide = none ∧ walk (Kept.cut g' n gs limit) facts allow k' = walk (Kept.cut g n gs limit) facts allow k := by
  have one : ∀ (s : Src) (r : Row) (allow todo d : Nat) {k k' : Kept}, Same k k' → (M46Allow.divisors (Kept.cut g n gs limit) s r allow todo d k).1.wide = none →
      k.wide = none ∧ M46Allow.divisors (Kept.cut g' n gs limit) s r allow todo d k' = M46Allow.divisors (Kept.cut g n gs limit) s r allow todo d k := by
    intro s r allow
    induction allow with
    | zero => intro todo d k k' h hw; cases todo <;> exact ⟨hw, by rw [h hw]; rfl⟩
    | succ allow ih =>
      intro todo d k k' h hw
      cases todo with
      | zero => exact ⟨hw, by rw [h hw]; rfl⟩
      | succ todo =>
        obtain ⟨h1, h2⟩ := ih todo (d + 1) (add_same hg h (.cut d) _ _) hw
        refine ⟨?_, h2⟩
        unfold Kept.add at h1
        dsimp only at h1
        split at h1
        · exact h1
        · exact (or_none h1).1
  intro facts
  induction facts with
  | nil => intro _ _ _ h hw; exact ⟨hw, by rw [h hw]; rfl⟩
  | cons x facts ih =>
    obtain ⟨s, r⟩ := x
    intro allow k k' h hw
    rw [walk] at hw
    rw [walk, walk]
    have h1 := one s r allow (M46Allow.largest r - 1) 2 h
    generalize M46Allow.divisors (Kept.cut g n gs limit) s r allow (M46Allow.largest r - 1) 2 k = e at h1 hw ⊢
    obtain ⟨q, left, m⟩ := e
    cases m with
    | some m =>
      obtain ⟨h2, h3⟩ := h1 hw
      rw [h3]; exact ⟨h2, rfl⟩
    | none =>
      obtain ⟨h4, h5⟩ := ih left (k := q) (k' := q) (fun _ => rfl) hw
      obtain ⟨h2, h3⟩ := h1 h4
      rw [h3]; exact ⟨h2, h5⟩

theorem rounds_same (limit : Nat) : ∀ (left fuel allow : Nat) (missed : Option Missed) {k k' : Kept}, Same k k' →
    (rounds g n gs limit left fuel allow missed k).wide = none →
    k.wide = none ∧ rounds g' n gs limit left fuel allow missed k' = rounds g n gs limit left fuel allow missed k := by
  have round : ∀ (fuel : Nat) {k k' : Kept}, Same k k' → (match before g n gs limit fuel k with | .done _ q _ => q.wide | .go q _ => q.wide) = none →
      k.wide = none ∧ before g' n gs limit fuel k' = before g n gs limit fuel k := by
    intro fuel k k' h hw
    have hk : k.wide = none → before g' n gs limit fuel k' = before g' n gs limit fuel k := fun hk => by rw [h hk]
    suffices k.wide = none ∧ before g' n gs limit fuel k = before g n gs limit fuel k from ⟨this.1, (hk this.1).trans this.2⟩
    unfold before at hw ⊢
    generalize (start n k.st.facts).settle fuel = c at hw ⊢
    obtain ⟨c, fuel⟩ := c
    cases c with
    | spent => exact ⟨hw, rfl⟩
    | clash t r =>
      dsimp only at hw ⊢
      by_cases hc : g (needSum n gs k.st.lines (lowest ((t.den, r.owner) :: t.parts r))) = true
      · rw [ite_eq_left hc] at hw ⊢
        rw [ite_eq_left (hg _ hc)]
        exact ⟨hw, rfl⟩
      · rw [ite_eq_right hc] at hw
        exact nomatch (or_none hw).2
    | reached t =>
      dsimp only at hw ⊢
      generalize (t.corner n).bind (tryPoint n gs) = p at hw ⊢
      cases p with
      | some r => exact ⟨hw, rfl⟩
      | none =>
        dsimp only at hw ⊢
        have hb := bounds_same hg (n := n) (gs := gs) limit (List.range n) fuel t (k := k) (k' := k) fun _ => rfl
        generalize bounds g n gs limit (List.range n) fuel t k = b at hw hb ⊢
        obtain ⟨r, q, fuel⟩ := b
        have hq : q.wide = none := by cases r <;> exact hw
        obtain ⟨h1, h2⟩ := hb hq
        rw [h2]; exact ⟨h1, rfl⟩
  intro left
  induction left with
  | zero => intro _ _ _ _ _ h hw; exact ⟨hw, by rw [h hw]; rfl⟩
  | succ left ih =>
    intro fuel allow missed k k' h hw
    rw [rounds] at hw
    have hr := round fuel h
    have goal : k.wide = none ∧ before g' n gs limit fuel k' = before g n gs limit fuel k ∧
        ∀ q fuel', before g n gs limit fuel k = .go q fuel' →
          rounds g' n gs limit (left + 1) fuel allow missed k = rounds g n gs limit (left + 1) fuel allow missed k := by
      generalize hb : before g n gs limit fuel k = b at hw hr
      cases b with
      | done r q fuel' =>
        obtain ⟨h1, h2⟩ := hr hw
        exact ⟨h1, h2, nofun⟩
      | go q fuel' =>
        dsimp only at hw
        have hs := walk_same hg (n := n) (gs := gs) (limit := limit) k.st.facts allow (k := q) (k' := q) fun _ => rfl
        generalize he : walk (Kept.cut g n gs limit) k.st.facts allow q = e at hw hs
        obtain ⟨q', allow', m⟩ := e
        dsimp only at hw hs
        have hq' : q'.wide = none := by
          split at hw
          · exact hw
          · exact (ih _ _ _ (k := q') (k' := q') (fun _ => rfl) hw).1
        obtain ⟨h3, h4⟩ := hs hq'
        obtain ⟨h1, h2⟩ := hr h3
        refine ⟨h1, h2, fun q₁ f₁ hq => ?_⟩
        cases hq
        have h2' : before g' n gs limit fuel k = .go q fuel' := by rw [← h2, h h1]
        rw [rounds, rounds, h2', hb]
        dsimp only
        rw [h4, he]
        dsimp only
        split
        · rfl
        · rename_i hl
          rw [ite_eq_right hl] at hw
          exact (ih _ _ _ (k := q') (k' := q') (fun _ => rfl) hw).2
    obtain ⟨h1, h2, h3⟩ := goal
    refine ⟨h1, ?_⟩
    have hk := h h1
    subst hk
    cases hb : before g n gs limit fuel k' with
    | done r q f => rw [rounds, rounds, h2, hb]
    | go q f => exact h3 q f hb

end Gates

/-! ## Without a limit it is step M46's finder -/

/-- The gate that is always open. -/
abbrev all : Nat → Bool := fun _ => true

theorem add_all (limit : Nat) (st : State) (place : Place) (parts : List (Int × Src)) (divisor : Row → Nat) :
    Kept.add all n gs limit ⟨st, none⟩ place parts divisor = ⟨st.add n gs limit parts divisor, none⟩ := rfl

theorem bounds_all (limit : Nat) : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (st : State),
    (∃ r st' f, bounds all n gs limit js fuel t ⟨st, none⟩ = (some r, ⟨st', none⟩, f) ∧ M30Bound.bounds n gs limit js fuel t st = (.inl r, f)) ∨
    (∃ st' f, bounds all n gs limit js fuel t ⟨st, none⟩ = (none, ⟨st', none⟩, f) ∧ M30Bound.bounds n gs limit js fuel t st = (.inr st', f))
  | [], fuel, _, st => .inr ⟨st, fuel, rfl, rfl⟩
  | j :: js, fuel, t, st => by
    rw [bounds, M30Bound.bounds]
    generalize t.bound j fuel = b
    obtain ⟨b, fuel⟩ := b
    cases b with
    | spent => exact .inl ⟨_, st, fuel, rfl, rfl⟩
    | unbounded t =>
      dsimp only
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some r => exact .inl ⟨r, st, fuel, rfl, rfl⟩
      | none => exact bounds_all limit js fuel t st
    | bounded t r =>
      dsimp only
      rw [add_all]
      generalize (t.corner n).bind (tryPoint n gs) = p
      cases p with
      | some r => exact .inl ⟨r, _, fuel, rfl, rfl⟩
      | none => exact bounds_all limit js fuel t _

theorem before_all (limit fuel : Nat) (st : State) :
    (∃ r st' f, before all n gs limit fuel ⟨st, none⟩ = .done (some r) ⟨st', none⟩ f ∧ M46Allow.before n gs limit fuel st = .done r f) ∨
    (∃ st' f, before all n gs limit fuel ⟨st, none⟩ = .go ⟨st', none⟩ f ∧ M46Allow.before n gs limit fuel st = .go st' f) := by
  unfold before M46Allow.before
  generalize (start n st.facts).settle fuel = c
  obtain ⟨c, fuel⟩ := c
  cases c with
  | spent | clash => exact .inl ⟨_, st, fuel, rfl, rfl⟩
  | reached t =>
    dsimp only
    generalize (t.corner n).bind (tryPoint n gs) = p
    cases p with
    | some r => exact .inl ⟨r, st, fuel, rfl, rfl⟩
    | none =>
      dsimp only
      rcases bounds_all (n := n) (gs := gs) limit (List.range n) fuel t st with ⟨r, st', f, h1, h2⟩ | ⟨st', f, h1, h2⟩ <;> rw [h1, h2]
      · exact .inl ⟨r, st', f, rfl, rfl⟩
      · exact .inr ⟨st', f, rfl, rfl⟩

theorem walk_all (limit : Nat) : ∀ (facts : List (Src × Row)) (allow : Nat) (st : State),
    walk (Kept.cut all n gs limit) facts allow ⟨st, none⟩ =
      (⟨(walk (M46Allow.keep n gs limit) facts allow st).1, none⟩, (walk (M46Allow.keep n gs limit) facts allow st).2) := by
  have one : ∀ (s : Src) (r : Row) (allow todo d : Nat) (st : State), M46Allow.divisors (Kept.cut all n gs limit) s r allow todo d ⟨st, none⟩ =
      (⟨(M46Allow.divisors (M46Allow.keep n gs limit) s r allow todo d st).1, none⟩, (M46Allow.divisors (M46Allow.keep n gs limit) s r allow todo d st).2) := by
    intro s r allow
    induction allow with
    | zero => intro todo d st; cases todo <;> rfl
    | succ allow ih => intro todo d st; cases todo with
      | zero => rfl
      | succ todo => exact ih todo (d + 1) _
  intro facts
  induction facts with
  | nil => intro _ _; rfl
  | cons x facts ih =>
    obtain ⟨s, r⟩ := x
    intro allow st
    rw [walk, walk, one]
    generalize M46Allow.divisors (M46Allow.keep n gs limit) s r allow (M46Allow.largest r - 1) 2 st = e
    obtain ⟨q, left, m⟩ := e
    cases m with
    | some m => rfl
    | none => exact ih left q

theorem rounds_all (limit : Nat) : ∀ (left fuel allow : Nat) (missed : Option Missed) (st : State),
    rounds all n gs limit left fuel allow missed ⟨st, none⟩ =
      (let e := M46Allow.rounds n gs limit left fuel allow missed st; ⟨some e.reply, e.rounds, e.fuel, e.allow, e.facts, e.missed, none⟩)
  | 0, _, _, _, _ => rfl
  | left + 1, fuel, allow, missed, st => by
    rw [rounds, M46Allow.rounds]
    rcases before_all (n := n) (gs := gs) limit fuel st with ⟨r, st', f, h1, h2⟩ | ⟨st', f, h1, h2⟩ <;> rw [h1, h2]
    dsimp only
    rw [walk_all]
    dsimp only
    split
    · rfl
    · exact rounds_all limit left f _ _ _

/-- **Where no sum was refused, the finder is step M46's**: the same reply with the same evidence, after the same work. -/
theorem find_same {lim : Limits} (h : refused lim n gs = none) : find lim n gs = (match M46Allow.find lim.toLimits n gs with
    | (.replied r, w) => (.replied r, w)
    | (.short m why, w) => (.short m why, w)) := by
  have h1 := (rounds_same (g := (· ≤ lim.bits)) (g' := all) (fun _ _ => rfl) lim.facts lim.rounds lim.pivots lim.divisors none (fun _ => rfl) h).2
  rw [rounds_all] at h1
  rw [find, ← h1, M46Allow.find]
  dsimp only
  generalize M46Allow.rounds n gs lim.facts lim.rounds lim.pivots lim.divisors none (M46Allow.initial gs) = e
  obtain ⟨r, _, _, _, _, m⟩ := e
  cases r <;> cases m <;> rfl

/-- **A larger limit then changes nothing**, so there is a least one that suffices. -/
theorem find_more {lim : Limits} {bits : Nat} (hb : lim.bits ≤ bits) (h : refused lim n gs = none) :
    find { lim with bits } n gs = find lim n gs ∧ refused { lim with bits } n gs = none := by
  have h1 := (rounds_same (g := (· ≤ lim.bits)) (g' := (· ≤ bits)) (fun _ h => decide_eq_true (Nat.le_trans (of_decide_eq_true h) hb))
    lim.facts lim.rounds lim.pivots lim.divisors none (fun _ => rfl) h).2
  refine ⟨?_, (congrArg Rest.wide h1).trans h⟩
  rw [find, find]
  dsimp only
  rw [h1]

/-- **After a refused sum no stop claims to be complete**: it is `wide`, with the first sum that was refused. -/
theorem find_wide {lim : Limits} {w : Wide} (h : refused lim n gs = some w) :
    (∃ m why, (find lim n gs).1 = .wide w m why) ∨ (∃ r, (find lim n gs).1 = .replied r ∧ ∀ why, r ≠ .stopped why) := by
  unfold refused at h
  rw [find]
  dsimp only
  generalize rounds _ n gs lim.facts lim.rounds lim.pivots lim.divisors none _ = e at h ⊢
  obtain ⟨r, _, _, _, _, m, _⟩ := e
  cases h
  cases r with
  | none => exact .inl ⟨m, none, rfl⟩
  | some r => cases r with
    | stopped why => exact .inl ⟨m, some why, by cases m <;> rfl⟩
    | excluded D ok => exact .inr ⟨.excluded D ok, by cases m <;> rfl, nofun⟩
    | point y hl hy => exact .inr ⟨.point y hl hy, by cases m <;> rfl, nofun⟩

/-! ## What an answer says -/

def Found.excludes : Found n gs → Bool
  | .replied r => r.excludes
  | _ => false

def Found.solves : Found n gs → Bool
  | .replied r => r.solves
  | _ => false

theorem Found.unsolvable {r : Found n gs} (h : r.excludes = true) (y : List Nat) : ¬ Sol gs y := by
  cases r with
  | replied r => exact Reply.unsolvable h y
  | short | wide => cases h

theorem Found.solvable {r : Found n gs} (h : r.solves = true) : ∃ y : List Nat, y.length = n ∧ Sol gs y := by
  cases r with
  | replied r => exact Reply.solvable h
  | short | wide => cases h

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {lim : Limits}

/-- The finder on the guards of a request, for any value. -/
def seek (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) : Found (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 × M46Allow.Work := find lim _ _

/-- The finder on the rows of one requested value. -/
def seekValue (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) : Found (valueSystem ρ e v).1 (valueSystem ρ e v).2 × M46Allow.Work := find lim _ _

/-- **An exclusion is one of the original term**, whatever the limit was. -/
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

end Cleap.Bridge.M66Find
