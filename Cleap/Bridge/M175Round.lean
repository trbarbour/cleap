import Cleap.Bridge.M175Place

/-!
# Cleap.Bridge.M175Round: a contradiction by divisions that both budgets reach is found (step M175)

doc/TASK-LEAN-AFTER-1314.md M175; doc/reports/REPORT-M175.md. `Cleap/Bridge/M175Place.lean` says when a division is there at the end of a round. Here is what the search gains by it.

* `arrive`: a round up to its divisions. `rounds_arrive`: the rounds of the search are this, then the divisions, then the next round.
* `arrive_after`: it forgets no fact, and takes one place at most for each unknown and each sum that is bounded.
* `reserved`: the test of step M175's condition for the division of one fact, given by its position. It computes.
* `roundsBy`: the rounds with another order of the divisions. The two theorems below hold for each order.
* `next_ends`: **if a round's facts and its reserved divisions contradict one another, the next round doesn't reach a corner.** It ends the half with a contradiction, or a limit for the
  steps or for the numbers of a table stops it. It can't end because the facts are full, or for want of divisions or rounds.
* `first_ends`: the same from the guards alone, before anything has run. Then a place is kept for each bound that could come.

**Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M175Round

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (implied start tryPoint Tab lowest)
open Cleap.Bridge.M41Pair (Direction directions common objective)
open Cleap.Bridge.M57Bits (longest numbers)
open Cleap.Bridge.M63Joined (walk Left)
open Cleap.Bridge.M46Allow (largest)
open Cleap.Bridge.M97Facts (say)
open Cleap.Bridge.M80Search (Over implied_self)
open Cleap.Bridge.M83Sums (Engine)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M162Corner (Against no_corner)
open Cleap.Bridge.M175Cut
open Cleap.Bridge.M175Place

/-! ## A round up to its divisions -/

section Arrive

variable {σ ν μ : Type} (E : Engine σ) (n : Nat) (gs : List Con) (c : Inner) (w : Notes ν μ)

/-- **A round up to its divisions**: its end, or the steps that are left and the state in which the divisions begin. -/
def arrive (k fuel allow : Nat) (left : Option Left) (a : Kept σ ν μ) : Except (End n gs σ ν μ) (Nat × Kept σ ν μ) :=
  match (w.meter c).solve fuel (start n (E.facts a.held.st)) a.tables with
  | .error (h, s) => .error ⟨.table (.of h), k + 1, fuel, allow, left, a, { a with tables := s }⟩
  | .ok ((.spent, fuel), s) => .error ⟨.met (.reply (.stopped .pivots)), k + 1, fuel, allow, left, a, { a with tables := s }⟩
  | .ok ((.clash t r, fuel), s) =>
    let parts := (t.den, r.owner) :: t.parts r
    .error ⟨.met (.clash (lowest parts)), k + 1, fuel, allow, left, a, note w (.terms parts) { a with tables := s }⟩
  | .ok ((.reached t, fuel), s) => match visit n gs w t { a with tables := s } with
    | (some r, b) => .error ⟨.met (.reply r), k + 1, fuel, allow, left, a, b⟩
    | (none, b) => match bounds E n gs c w (List.range n) fuel t b with
      | (some o, fuel, b) => .error ⟨o.way, k + 1, fuel, allow, left, a, b⟩
      | (none, fuel, b) => match sums E n gs c w E.dirs fuel t b with
        | (some o, fuel, b) => .error ⟨o.way, k + 1, fuel, allow, left, a, b⟩
        | (none, fuel, b) => .ok (fuel, b)

/-- **The search's round is this one, then the divisions of the facts it began with.** -/
theorem rounds_arrive (k fuel allow : Nat) (left : Option Left) (a : Kept σ ν μ) :
    rounds E n gs c w (k + 1) fuel allow left a = match arrive E n gs c w k fuel allow left a with
      | .error e => e
      | .ok (fuel, b) =>
        let x := walk (fun a => E.idle a.held.st) (Kept.cut E n gs c w) (E.facts a.held.st) allow b
        if E.same x.1.held.st a.held.st then
          ⟨.met ((E.quiet x.1.held.st).elim .archive fun s => .reply (.stopped s)), k + 1, fuel, x.2.1, left <|> x.2.2, a, x.1⟩
        else rounds E n gs c w k fuel x.2.1 (left <|> x.2.2) x.1 := by
  conv => lhs; unfold rounds
  unfold arrive
  cases (w.meter c).solve fuel (start n (E.facts a.held.st)) a.tables with
  | error => rfl
  | ok x =>
    obtain ⟨⟨o, fuel⟩, s⟩ := x
    cases o with
    | spent => rfl
    | clash => rfl
    | reached t =>
      dsimp only
      generalize visit n gs w t { a with tables := s } = v
      obtain ⟨o, b⟩ := v
      cases o with
      | some => rfl
      | none =>
        dsimp only
        generalize bounds E n gs c w (List.range n) fuel t b = v
        obtain ⟨o, fuel, b⟩ := v
        cases o with
        | some => rfl
        | none =>
          dsimp only
          generalize sums E n gs c w E.dirs fuel t b = v
          obtain ⟨o, fuel, b⟩ := v
          cases o <;> rfl

/-- **The rounds with another order of the divisions**: in each round the facts that `ord` gives are divided, in that order. The rest is the same. -/
def roundsBy (ord : List (Src × Row) → List (Src × Row)) : (k fuel allow : Nat) → Option Left → Kept σ ν μ → End n gs σ ν μ
  | 0, fuel, allow, left, a => ⟨.met (.reply (.stopped .rounds)), 0, fuel, allow, left, a, a⟩
  | k + 1, fuel, allow, left, a => match arrive E n gs c w k fuel allow left a with
    | .error e => e
    | .ok (fuel, b) =>
      let x := walk (fun a => E.idle a.held.st) (Kept.cut E n gs c w) (ord (E.facts a.held.st)) allow b
      if E.same x.1.held.st a.held.st then
        ⟨.met ((E.quiet x.1.held.st).elim .archive fun s => .reply (.stopped s)), k + 1, fuel, x.2.1, left <|> x.2.2, a, x.1⟩
      else roundsBy ord k fuel x.2.1 (left <|> x.2.2) x.1

/-- In the order of the facts these are the search's rounds. -/
theorem roundsBy_id : ∀ (k fuel allow : Nat) (left : Option Left) (a : Kept σ ν μ), roundsBy E n gs c w id k fuel allow left a = rounds E n gs c w k fuel allow left a
  | 0, _, _, _, _ => rfl
  | k + 1, fuel, allow, left, a => by
    rw [rounds_arrive]
    unfold roundsBy
    cases arrive E n gs c w k fuel allow left a with
    | error => rfl
    | ok x => dsimp only; rw [roundsBy_id k]; rfl

end Arrive

section After

variable {σ ν μ : Type} {n : Nat} {gs : List Con} {E : Engine σ} {I : σ → Prop} {free tick : σ → Nat} (S : Shelf n gs E I free tick) {c : Inner} {w : Notes ν μ}

/-- `After`, with `m` places taken at most. -/
def Spent (E : Engine σ) (I : σ → Prop) (free tick : σ → Nat) (m : Nat) (a b : Kept σ ν μ) : Prop := After E I tick a b ∧ free a.held.st ≤ free b.held.st + m

theorem visit_held {t : Tab} {a b : Kept σ ν μ} {o : Option (M30Bound.Reply n gs)} (e : visit n gs w t a = (o, b)) : b.held = a.held := by
  have := (visit_plain (n := n) (gs := gs) (w := w) t a).2
  rw [e] at this; exact this

/-- Only what a state holds matters to `Spent`. -/
theorem Spent.of {m : Nat} {a a' b b' : Kept σ ν μ} (h : Spent E I free tick m a b) (ha : a'.held = a.held) (hb : b'.held = b.held) : Spent E I free tick m a' b' := by
  obtain ⟨a, _, _⟩ := a; obtain ⟨a', _, _⟩ := a'; obtain ⟨b, _, _⟩ := b; obtain ⟨b', _, _⟩ := b'
  cases (ha : a' = a); cases (hb : b' = b)
  exact ⟨⟨h.1.holds, h.1.over, h.1.longer, h.1.count⟩, h.2⟩

theorem spent_refl {m : Nat} {a : Kept σ ν μ} (h : I a.held.st) : Spent E I free tick m a a := ⟨refl h, Nat.le_add_right ..⟩

include S

theorem Spent.then {m k : Nat} {a b b' : Kept σ ν μ} (ha : I a.held.st) (h1 : Spent E I free tick m a b) (h2 : Spent E I free tick k b b') : Spent E I free tick (m + k) a b' :=
  ⟨trans S ha h1.1 h2.1, by have := h1.2; have := h2.2; omega⟩

theorem bounds_after : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a : Kept σ ν μ), I a.held.st → Spent E I free tick js.length a (bounds E n gs c w js fuel t a).2.2
  | [], _, _, _, h => by unfold bounds; exact spent_refl h
  | j :: js, fuel, t, a, h => by
    have next : ∀ (t : Tab) (b : Kept σ ν μ) (fuel : Nat), Spent E I free tick 1 a b →
        Spent E I free tick (js.length + 1) a (match visit n gs w t b with | (some r, a) => (some (Out.reply r), fuel, a) | (none, a) => bounds E n gs c w js fuel t a).2.2 := by
      intro t b fuel h1
      cases e : visit n gs w t b with
      | mk o b' =>
        have h1 : Spent E I free tick 1 a b' := h1.of rfl (visit_held e)
        cases o with
        | some => exact ⟨h1.1, by have := h1.2; show _ ≤ free b'.held.st + _; omega⟩
        | none => rw [Nat.add_comm]; exact Spent.then S h h1 (bounds_after js fuel t b' h1.1.holds)
    unfold bounds
    dsimp only
    split
    · exact (spent_refl h).of rfl rfl
    · exact (spent_refl h).of rfl rfl
    · exact next _ _ _ ((spent_refl h).of rfl rfl)
    · next s _ => exact next _ _ _ (Spent.of (a := note w _ { a with tables := s }) (add_after S _ _ _ _ h) rfl rfl)

theorem sums_after : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (a : Kept σ ν μ), I a.held.st → Spent E I free tick ds.length a (sums E n gs c w ds fuel t a).2.2
  | [], _, _, _, h => by unfold sums; exact spent_refl h
  | dir :: ds, fuel, t, a, h => by
    have next : ∀ (t : Tab) (b : Kept σ ν μ) (fuel : Nat), Spent E I free tick 1 a b →
        Spent E I free tick (ds.length + 1) a (match visit n gs w t b with | (some r, a) => (some (Out.reply r), fuel, a) | (none, a) => sums E n gs c w ds fuel t a).2.2 := by
      intro t b fuel h1
      cases e : visit n gs w t b with
      | mk o b' =>
        have h1 : Spent E I free tick 1 a b' := h1.of rfl (visit_held e)
        cases o with
        | some => exact ⟨h1.1, by have := h1.2; show _ ≤ free b'.held.st + _; omega⟩
        | none => rw [Nat.add_comm]; exact Spent.then S h h1 (sums_after ds fuel t b' h1.1.holds)
    unfold sums
    dsimp only
    split
    · split
      · exact (spent_refl h).of rfl rfl
      · exact (spent_refl h).of rfl rfl
      · exact next _ _ _ ((spent_refl h).of rfl rfl)
      · next s _ => exact next _ _ _ (Spent.of (a := note w _ { note w _ a with tables := s }) (add_after S _ _ _ _ h) rfl rfl)
    · exact (spent_refl h).of rfl rfl

/-- **Before its divisions a round takes one place at most for each unknown and for each sum.** It gets there only from a corner. -/
theorem arrive_after {k fuel allow f : Nat} {left : Option Left} {a b : Kept σ ν μ} (h : I a.held.st) (e : arrive E n gs c w k fuel allow left a = .ok (f, b)) :
    Spent E I free tick (n + E.dirs.length) a b ∧ ∃ u k, (start n (E.facts a.held.st)).settle fuel = (.reached u, k) := by
  unfold arrive at e
  cases es : (w.meter c).solve fuel (start n (E.facts a.held.st)) a.tables with
  | error => rw [es] at e; cases e
  | ok x =>
    obtain ⟨⟨o, fuel'⟩, s⟩ := x
    rw [es] at e
    cases o with
    | spent => cases e
    | clash => cases e
    | reached t =>
      refine ⟨?_, t, fuel', solve_ok es⟩
      dsimp only at e
      cases ev : visit n gs w t { a with tables := s } with
      | mk o b1 =>
        rw [ev] at e
        have hb : b1.held = a.held := visit_held (a := { a with tables := s }) ev
        cases o with
        | some => cases e
        | none =>
          dsimp only at e
          have h1 := bounds_after (c := c) (w := w) S (List.range n) fuel' t b1 (by rw [hb]; exact h)
          generalize bounds E n gs c w (List.range n) fuel' t b1 = x at e h1
          obtain ⟨o, f2, b2⟩ := x
          cases o with
          | some => cases e
          | none =>
            dsimp only at e h1
            have h2 := sums_after (c := c) (w := w) S E.dirs f2 t b2 h1.1.holds
            generalize sums E n gs c w E.dirs f2 t b2 = x at e h2
            obtain ⟨o, f3, b3⟩ := x
            cases o with
            | some => cases e
            | none =>
              cases e
              rw [List.length_range] at h1
              exact Spent.then S h (h1.of hb.symm rfl) h2

end After

/-! ## The condition as a test -/

/-- The division of fact `i` by `d`. -/
def divided (facts : List (Src × Row)) (p : Nat × Nat) : Row := match facts[p.1]? with
  | some x => divide p.2 x.2
  | none => ([], 0)

/-- **Both budgets reach the division of fact `i` by `d`.** `facts` are those that the round began with, and `now` those when its divisions begin. -/
def reserved (bits allow free : Nat) (now facts : List (Src × Row)) (p : Nat × Nat) : Bool := match facts[p.1]? with
  | some x => fits bits allow free now (facts.take p.1) x.2 p.2
  | none => false

/-- What there is too little of, if it isn't reserved. -/
inductive Lack where
  /-- There is no such fact, or it is never divided by that number. -/
  | nothing
  /-- The numbers are too long for a sum of the rounds. -/
  | bits
  /-- Earlier divisions use up the trials. -/
  | trials
  /-- Earlier divisions could take all places. -/
  | places
  deriving DecidableEq, Repr

/-- **The first budget that isn't enough**, the trials before the places. -/
def lack (bits allow free : Nat) (now facts : List (Src × Row)) (p : Nat × Nat) : Option Lack := match facts[p.1]? with
  | some x => if ¬ (2 ≤ p.2 ∧ p.2 ≤ largest x.2) then some .nothing else if bits < M83Sums.cutBits x.2 then some .bits
    else if allow ≤ tries (facts.take p.1) + (p.2 - 2) then some .trials else if free ≤ takes bits now (facts.take p.1) + takesFrom bits now x.2 (p.2 - 2) 2 then some .places else none
  | none => some .nothing

theorem lack_none {bits allow free : Nat} {now facts : List (Src × Row)} {p : Nat × Nat} : lack bits allow free now facts p = none ↔ reserved bits allow free now facts p = true := by
  unfold lack reserved
  cases facts[p.1]? with
  | none => exact ⟨nofun, nofun⟩
  | some x =>
    dsimp only
    rw [fits_iff]
    constructor
    · intro h
      split at h; · cases h
      next h1 =>
      split at h; · cases h
      next h2 =>
      split at h; · cases h
      next h3 =>
      split at h; · cases h
      next h4 =>
      have h1 := Decidable.not_not.mp h1
      exact ⟨h1.1, h1.2, Nat.not_lt.mp h2, Nat.not_le.mp h3, Nat.not_le.mp h4⟩
    · intro h
      rw [ite_eq_right (not_not_intro ⟨h.least, h.most⟩), ite_eq_right (Nat.not_lt.mpr h.short), ite_eq_right (Nat.not_le.mpr h.tried), ite_eq_right (Nat.not_le.mpr h.placed)]

/-! ## What the search gains -/

/-- The rounds that get as far as their divisions: for each the divisions that are allowed still, the state that it began with, and the one in which its divisions begin. -/
def course {σ ν μ : Type} (E : Engine σ) (n : Nat) (gs : List Con) (c : Inner) (w : Notes ν μ) : (k fuel allow : Nat) → Kept σ ν μ → List (Nat × Kept σ ν μ × Kept σ ν μ)
  | 0, _, _, _ => []
  | k + 1, fuel, allow, a => match arrive E n gs c w k fuel allow none a with
    | .error _ => []
    | .ok (fuel, b) =>
      let x := walk (fun a => E.idle a.held.st) (Kept.cut E n gs c w) (E.facts a.held.st) allow b
      (allow, a, b) :: if E.same x.1.held.st a.held.st then [] else course E n gs c w k fuel x.2.1 x.1

/-- The end of a half with a contradiction, or at one of the two limits of the simplex method: its steps, or the numbers of its table. -/
def Way.shown {n : Nat} {gs : List Con} : Way n gs → Prop
  | .met (.clash _) => True
  | .met (.reply (.stopped .pivots)) => True
  | .table _ => True
  | _ => False

section Ends

variable {σ ν μ : Type} {n : Nat} {gs : List Con} {E : Engine σ} {I : σ → Prop} {free tick : σ → Nat} (S : Shelf n gs E I free tick) {c : Inner} {w : Notes ν μ}

include S

/-- A round whose facts contradict one another ends there. -/
theorem against_ends {k fuel allow : Nat} {left : Option Left} {a : Kept σ ν μ} (h : I a.held.st) (ag : Against ((E.facts a.held.st).map (·.2))) :
    ∃ e, arrive E n gs c w k fuel allow left a = .error e ∧ Way.shown e.way := by
  unfold arrive
  cases es : (w.meter c).solve fuel (start n (E.facts a.held.st)) a.tables with
  | error => exact ⟨_, rfl, trivial⟩
  | ok x =>
    obtain ⟨⟨o, fuel'⟩, s⟩ := x
    cases o with
    | spent => exact ⟨_, rfl, trivial⟩
    | clash => exact ⟨_, rfl, trivial⟩
    | reached t => exact absurd (solve_ok es) (no_corner (S.safe.told _ h) ag)

/-- **The divisions that both budgets reach are there when the round ends**, or facts that imply them, and so are the facts from before. `fs` are the facts that are divided, in any order. -/
theorem walk_reserved {allow : Nat} {a b : Kept σ ν μ} (h : I a.held.st) (hb : After E I tick a b) {now fs : List (Src × Row)} {m : Nat} (hf : ∀ x ∈ fs, x ∈ E.facts a.held.st)
    (hn : ∀ x ∈ now, x.2.1.length = n) (ho : Over now (E.facts b.held.st)) (hm : m ≤ free b.held.st) {ds : List (Nat × Nat)} (hr : ∀ p ∈ ds, reserved c.rounds allow m now fs p = true) :
    Over (E.facts a.held.st ++ ds.map fun p => (.row 0, divided fs p)) (E.facts (walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) fs allow b).1.held.st) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact (trans S h hb (walk_after (c := c) (w := w) S _ allow b hb.holds)).over x hx
  · obtain ⟨⟨i, d⟩, hp, rfl⟩ := List.mem_map.mp hx
    have hr := hr _ hp
    obtain ⟨ys, hy⟩ := hb.longer
    have said : ∀ x ∈ fs, say n gs (E.lines b.held.st) x.1 = .ok x.2 := fun x hx => by rw [hy]; exact M97Facts.say_more ((S.safe.told _ h).facts x (hf x hx)) ys
    unfold reserved divided at *
    dsimp only at hr ⊢
    cases e : fs[i]? with
    | none => rw [e] at hr; cases hr
    | some x =>
      rw [e] at hr
      obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp e
      have split : fs = fs.take i ++ (x.1, x.2) :: fs.drop (i + 1) := by
        rw [show (x.1, x.2) = fs[i] from e.symm, List.getElem_cons_drop, List.take_append_drop]
      have := walk_admits (c := c) (w := w) S (fs.take i) allow b hb.holds hn ho
        (by rw [← split]; exact said) (let f := fits_iff.mp hr; ⟨f.least, f.most, f.short, f.tried, Nat.lt_of_lt_of_le f.placed hm⟩)
      rw [← split] at this; exact this

variable {ord : List (Src × Row) → List (Src × Row)} (hord : ∀ fs, ∀ x ∈ ord fs, x ∈ fs)

include hord

/-- `next_ends` for any earlier facts `now` and any number `m` of places that are certainly there. -/
theorem later_ends {k fuel allow f : Nat} {left : Option Left} {a b : Kept σ ν μ} (h : I a.held.st) (e : arrive E n gs c w (k + 1) fuel allow left a = .ok (f, b)) {now : List (Src × Row)} {m : Nat}
    (hn : ∀ x ∈ now, x.2.1.length = n) (hw : Over now (E.facts b.held.st)) (hm : m ≤ free b.held.st) {ds : List (Nat × Nat)}
    (hr : ∀ p ∈ ds, reserved c.rounds allow m now (ord (E.facts a.held.st)) p = true)
    (ag : Against ((E.facts a.held.st).map (·.2) ++ ds.map (divided (ord (E.facts a.held.st))))) : Way.shown (roundsBy E n gs c w ord (k + 2) fuel allow left a).way := by
  obtain ⟨⟨h1, _⟩, u, j, hu⟩ := arrive_after S h e
  have hf := hord (E.facts a.held.st)
  have h2 := trans S h h1 (walk_after (c := c) (w := w) S (ord (E.facts a.held.st)) allow b h1.holds)
  have ho := walk_reserved (c := c) (w := w) S h h1 hf hn hw hm hr
  have told := S.safe.told _ h2.holds
  have ag' : Against ((E.facts (walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) (ord (E.facts a.held.st)) allow b).1.held.st).map (·.2)) := by
    refine M162Corner.Against.over (n := n) (fs := E.facts a.held.st ++ ds.map fun p => (.row 0, divided (ord (E.facts a.held.st)) p)) ?_ (fun x hx => ?_) told.even.facts ho
    · rw [List.map_append, List.map_map]; exact ag
    · rcases List.mem_append.mp hx with hx | hx
      · exact (S.safe.told _ h).even.facts x hx
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        have hr := hr p hp
        unfold reserved divided at *
        dsimp only at hr ⊢
        cases e : (ord (E.facts a.held.st))[p.1]? with
        | none => rw [e] at hr; cases hr
        | some x => show (x.2.1.map _).length = n; rw [List.length_map]; exact (S.safe.told _ h).even.facts x (hf x (List.mem_of_getElem? e))
  unfold roundsBy
  rw [e]
  dsimp only
  split
  · next hs =>
    -- Without a new fact this round itself had no corner.
    have hs := S.same _ _ hs
    rcases h2.count with ⟨_, h3⟩ | h3
    · rw [h3] at ag'; exact absurd hu (no_corner (S.safe.told _ h) ag')
    · exact absurd hs (Nat.ne_of_gt h3)
  · unfold roundsBy
    obtain ⟨x, hx, shown⟩ := against_ends (c := c) (w := w) (k := k) (fuel := f)
      (allow := (walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) (ord (E.facts a.held.st)) allow b).2.1)
      (left := left <|> (walk (fun a : Kept σ ν μ => E.idle a.held.st) (Kept.cut E n gs c w) (ord (E.facts a.held.st)) allow b).2.2) S h2.holds ag'
    rw [hx]; exact shown

/-- **If the facts of a round and its reserved divisions contradict one another, the next round ends the half**: with a contradiction, or at a limit of the simplex method. `b` is the state in which
the divisions of the round begin. -/
theorem next_ends {k fuel allow f : Nat} {left : Option Left} {a b : Kept σ ν μ} (h : I a.held.st) (e : arrive E n gs c w (k + 1) fuel allow left a = .ok (f, b)) {ds : List (Nat × Nat)}
    (hr : ∀ p ∈ ds, reserved c.rounds allow (free b.held.st) (E.facts b.held.st) (ord (E.facts a.held.st)) p = true)
    (ag : Against ((E.facts a.held.st).map (·.2) ++ ds.map (divided (ord (E.facts a.held.st))))) : Way.shown (roundsBy E n gs c w ord (k + 2) fuel allow left a).way :=
  later_ends S hord h e (S.safe.told _ (arrive_after S h e).1.1.holds).even.facts (fun x hx => ⟨x, hx, implied_self _⟩) (Nat.le_refl _) hr ag

/-- **The same before anything has run.** A place is kept for the bound of each unknown and of each sum. So the first round ends the half before its divisions, or the second one does. -/
theorem first_ends {k fuel allow : Nat} {left : Option Left} {a : Kept σ ν μ} (h : I a.held.st) {ds : List (Nat × Nat)}
    (hr : ∀ p ∈ ds, reserved c.rounds allow (free a.held.st - (n + E.dirs.length)) (E.facts a.held.st) (ord (E.facts a.held.st)) p = true)
    (ag : Against ((E.facts a.held.st).map (·.2) ++ ds.map (divided (ord (E.facts a.held.st))))) :
    (∃ e, arrive E n gs c w (k + 1) fuel allow left a = .error e) ∨ Way.shown (roundsBy E n gs c w ord (k + 2) fuel allow left a).way := by
  cases e : arrive E n gs c w (k + 1) fuel allow left a with
  | error x => exact .inl ⟨x, rfl⟩
  | ok x =>
    obtain ⟨⟨h1, h2⟩, _⟩ := arrive_after S h e
    exact .inr (later_ends S hord h e (S.safe.told _ h).even.facts h1.over (by omega) hr ag)

end Ends

end Cleap.Bridge.M175Round
