import Cleap.Bridge.M182Retry

/-!
# Cleap.Bridge.M221Resume: a second search that begins where the first one stood (step M221)

doc/TASK-LEAN-AFTER-1635.md M221; doc/reports/REPORT-M221.md. After a missed division the search for a change of an input makes a small second search (`M182Retry.again`). Step M210 found no safe rule to leave it out: a smaller search can find more (`M210Tests.fewer_finds`).
What the two searches do alike can be told exactly, if the first one keeps a mark: the state in which each half tries its first division (`findMarked`).

* `arrive_near`: **a round up to its divisions, with other limits.** It gets to the same state after the same steps, or it is out of steps. The state shows whether another limit made a difference (`first_near`, `later_near`): how many facts there were, and whether a sum was refused.
* `findFrom`, `findFrom_same`: **the second search from the marks is the second search**: the same reply, limits, steps and state, for any limits and orders of the two. Where a mark doesn't pass its test that half starts from the beginning.
* `outOfSteps`, `outOfSteps_none`: a test on the marks after which the second search has no answer, so that it may be left out.
* `look`, `look_same`: the command's two searches in this way.

The reply of the first search and its barriers, which is what the command keeps today, are not enough for either (`Cleap/Tests/M221Tests.lean`, `no_rule`).

**Nothing here is trusted**, and no rule, table or command reads this module.
-/

namespace Cleap.Bridge.M221Resume
open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (Reply Stop Tab Eqn start lowest Corner Best)
open Cleap.Bridge.M41Pair (Direction directions objective common)
open Cleap.Bridge.M57Bits (Gauge longest numbers allow_cases pivot_cases leaves_pos enters_ok)
open Cleap.Bridge.M63Joined (Left walk)
open Cleap.Bridge.M76Loop (Meter)
open Cleap.Bridge.M83Sums (Engine Held Place gated)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M175Order (Order firstBy laterBy findBy runBy)
open Cleap.Bridge.M175Round (arrive roundsBy rounds_arrive roundsBy_id)

/-! ## The simplex steps with another allowance -/

/-- `r` was made with `f` steps allowed and `r'` with `f'`. **Either `r'` ends as `r` does, after the same steps, or it is out of steps** because `r` needed more than `f'`. Nothing is said if `r` was refused or out of steps itself. -/
def Same {ε α : Type} (spent : α) (f f' : Nat) (r r' : Except ε ((α × Nat) × Unit)) : Prop := match r with
  | .error _ => True
  | .ok ((x, l), _) => x = spent ∨ (l ≤ f ∧ r' = .ok (if f - l ≤ f' then (x, f' - (f - l)) else (spent, 0), ()))

theorem Same.now {ε α : Type} {spent x : α} {f f' : Nat} : Same (ε := ε) spent f f' (.ok ((x, f), ())) (.ok ((x, f'), ())) :=
  .inr ⟨Nat.le_refl _, by rw [Nat.sub_self, ite_eq_left (Nat.zero_le _)]; rfl⟩

theorem Same.step {ε α : Type} {spent : α} {f f' : Nat} {r r' : Except ε ((α × Nat) × Unit)} (h : Same spent f f' r r') : Same spent (f + 1) (f' + 1) r r' := by
  match r, h with
  | .error _, _ => trivial
  | .ok ((x, l), _), .inl h => exact .inl h
  | .ok ((x, l), _), .inr ⟨hl, h⟩ =>
    refine .inr ⟨Nat.le_succ_of_le hl, h.trans ?_⟩
    by_cases hc : f - l ≤ f'
    · rw [ite_eq_left hc, ite_eq_left (by omega), show f' + 1 - (f + 1 - l) = f' - (f - l) by omega]
    · rw [ite_eq_right hc, ite_eq_right (by omega)]

/-- No step is allowed, and one is needed. -/
theorem Same.none {ε α : Type} {spent : α} {f : Nat} {r r' r₀ : Except ε ((α × Nat) × Unit)} (h : Same spent f 0 r r₀) (e : r' = .ok ((spent, 0), ())) : Same spent (f + 1) 0 r r' := by
  match r, h with
  | .error _, _ => trivial
  | .ok ((x, l), _), .inl h => exact .inl h
  | .ok ((x, l), _), .inr ⟨hl, _⟩ => exact .inr ⟨Nat.le_succ_of_le hl, by rw [ite_eq_right (by omega)]; exact e⟩

variable {g g' : Gauge Unit}

theorem settle_same (le : g.digits ≤ g'.digits) : ∀ (f f' : Nat) (t : Tab), Same .spent f f' (g.settle f t ()) (g'.settle f' t ()) := by
  intro f
  induction f with
  | zero =>
    intro f' t
    unfold Gauge.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact .now
    | some r =>
      dsimp only
      cases t.enters r (· < 0) with
      | none => exact .now
      | some q => exact .inl rfl
  | succ f ih =>
    intro f' t
    unfold Gauge.settle
    dsimp only
    generalize t.eqns.foldl _ _ = bad
    cases bad with
    | none => exact .now
    | some r =>
      dsimp only
      cases e : t.enters r (· < 0) with
      | none => exact .now
      | some q =>
        have nz : r.entries.getD q 0 ≠ 0 := by have := of_decide_eq_true (enters_ok e); omega
        dsimp only
        rcases pivot_cases le t nz () () with ⟨s₁, s₂, h, h'⟩ | h
        · rw [h]
          cases f' with
          | zero => exact (ih 0 _).none rfl
          | succ f' => dsimp only; rw [h']; exact (ih f' _).step
        · rw [h]; trivial

theorem bound_same (le : g.digits ≤ g'.digits) (j : Nat) : ∀ (f f' : Nat) (t : Tab), Same .spent f f' (g.bound j f t ()) (g'.bound j f' t ()) := by
  intro f
  induction f with
  | zero =>
    intro f' t
    unfold Gauge.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact .now
      | some q =>
        dsimp only
        rcases allow_cases le (.ratio t q) () () with ⟨h, h'⟩ | h
        · rw [h, h']
          dsimp only
          generalize t.eqns.foldl _ _ = leaves
          cases leaves with
          | none => exact .now
          | some => exact .inl rfl
        · rw [h]; trivial
  | succ f ih =>
    intro f' t
    unfold Gauge.bound
    dsimp only
    generalize t.eqns.find? _ = owned
    cases owned <;> dsimp only
    case' none => generalize t.columns.findIdx? _ = enters
    case' some => generalize t.enters _ _ = enters
    all_goals
      cases enters with
      | none => exact .now
      | some q =>
        dsimp only
        rcases allow_cases le (.ratio t q) () () with ⟨h, h'⟩ | h
        · rw [h, h']
          dsimp only
          generalize e : t.eqns.foldl _ _ = leaves
          cases leaves with
          | none => exact .now
          | some p =>
            have nz := leaves_pos (q := q) (fun b r => by cases b <;> rfl) e
            dsimp only
            rcases pivot_cases le t nz (g.note (.ratio t q) ()) (g'.note (.ratio t q) ()) with ⟨s₁, s₂, h, h'⟩ | h
            · rw [h]
              cases f' with
              | zero => exact (ih 0 _).none rfl
              | succ f' => dsimp only; rw [h']; exact (ih f' _).step
            · rw [h]; trivial
        · rw [h]; trivial

theorem solve_same {m m' : Meter Unit} (le : m.digits ≤ m'.digits) (f f' : Nat) (t : Tab) : Same .spent f f' (m.solve f t ()) (m'.solve f' t ()) := by
  unfold Meter.solve
  rcases M76Loop.enter_cases m t () with ⟨h, e⟩ | ⟨_, e⟩
  · rcases M76Loop.enter_cases m' t () with ⟨_, e'⟩ | ⟨h', _⟩
    · rw [e, e']
      have := settle_same (g := m.toGauge) (g' := m'.toGauge) le f f' t
      dsimp only
      generalize m.settle f t _ = r at this ⊢
      match r, this with
      | .error _, _ => trivial
      | .ok ((x, l), _), .inl h => exact .inl h
      | .ok ((x, l), _), .inr ⟨hl, h⟩ => exact .inr ⟨hl, by show M76Loop.lift (m'.settle f' t ()) = _; rw [h]; rfl⟩
    · exact absurd (Nat.le_trans h le) (Nat.not_le.mpr h')
  · rw [e]; trivial

/-! ## A round up to its divisions, with other limits -/

/-- `E'` adds what `E` adds, as long as the result is `ok`. What isn't ok stays so. `I` holds of every state of `E`. -/
structure Near {σ : Type} (E E' : Engine σ) (I ok : σ → Prop) : Prop where
  keeps : ∀ a p ps d, I a → I (E.add a p ps d)
  add : ∀ a p ps d, I a → ok (E.add a p ps d) → ok a ∧ E'.add a p ps d = E.add a p ps d
  lines : E'.lines = E.lines
  facts : E'.facts = E.facts
  dirs : E'.dirs = E.dirs

section Round

variable {σ : Type} {E E' : Engine σ} {I ok : σ → Prop} {n : Nat} {gs : List Con} {c c' : Inner}

/-- Nothing was refused, and the state is `ok`. -/
def Fits (ok : σ → Prop) (a : Kept σ Unit Unit) : Prop := ok a.held.st ∧ a.held.refused = 0

theorem add_unit (a : Kept σ Unit Unit) (p : Place) (ps : List (Int × Src)) (d : Row → Nat) :
    a.add E n gs c .none p ps d = ⟨(gated E n gs (some c.rounds)).add a.held p ps d, (), ()⟩ := by
  unfold Kept.add; dsimp only; split <;> rfl

theorem add_keeps (N : Near E E' I ok) {a : Kept σ Unit Unit} (h : I a.held.st) (p : Place) (ps : List (Int × Src)) (d : Row → Nat) : I (a.add E n gs c .none p ps d).held.st := by
  rw [add_unit]
  show I (if _ then _ else _ : Held σ).st
  split
  · exact N.keeps _ _ _ _ h
  · exact h

theorem add_near (N : Near E E' I ok) (hc : c.rounds ≤ c'.rounds) {a : Kept σ Unit Unit} (h : I a.held.st) {p : Place} {ps : List (Int × Src)} {d : Row → Nat} (ho : Fits ok (a.add E n gs c .none p ps d)) :
    Fits ok a ∧ a.add E' n gs c' .none p ps d = a.add E n gs c .none p ps d := by
  rw [add_unit] at ho ⊢
  rw [add_unit]
  unfold gated at ho ⊢
  dsimp only at ho ⊢
  rw [N.lines]
  by_cases hw : M83Sums.estimate n gs (E.lines a.held.st) p ps ≤ c.rounds
  · rw [ite_eq_left hw] at ho ⊢
    rw [ite_eq_left (Nat.le_trans hw hc)]
    obtain ⟨h1, h2⟩ := N.add _ _ _ _ h ho.1
    exact ⟨⟨h1, ho.2⟩, by rw [h2]⟩
  · rw [ite_eq_right hw] at ho
    exact absurd ho.2 (Nat.succ_ne_zero _)

theorem visit_unit (t : Tab) (a : Kept σ Unit Unit) : visit n gs .none t a = ((t.corner n).bind (M30Bound.tryPoint n gs), a) := by
  unfold visit; cases t.corner n <;> rfl

/-- What a stage says with the other limits: `x` with the first ones, `y` with the others. It is the same as long as the steps are enough, and else it is out of steps, whatever state it began with. -/
def Stage (I ok : σ → Prop) (f f' : Nat) (a : Kept σ Unit Unit) (x : Option (Out n gs) × Nat × Kept σ Unit Unit) (y : Kept σ Unit Unit → Option (Out n gs) × Nat × Kept σ Unit Unit) : Prop :=
  match x with
  | (some _, _) => True
  | (none, l, b) => l ≤ f ∧ (I a.held.st → I b.held.st) ∧ (f - l ≤ f' → (I a.held.st → Fits ok b → Fits ok a ∧ y a = (none, f' - (f - l), b)) ∧ ∀ a', ∃ b', y a' = (none, f' - (f - l), b')) ∧
      (f' < f - l → ∀ a', ∃ b', y a' = (some (.reply (.stopped .pivots)), 0, b'))

theorem steps_left {f f' l m : Nat} (h1 : m ≤ l) (h2 : l ≤ f) : f' - (f - l) - (l - m) = f' - (f - m) := by rw [Nat.sub_sub, Nat.sub_add_sub_cancel h2 h1]

theorem enough_left {f f' l m : Nat} (hl : l ≤ f) (hm : f - m ≤ f') (h1 : m ≤ l) : l - m ≤ f' - (f - l) := Nat.le_sub_of_add_le (by rw [Nat.add_comm, Nat.sub_add_sub_cancel hl h1]; exact hm)

theorem short_left {f f' l m : Nat} (hl : l ≤ f) (hf : f - l ≤ f') (hm : f' < f - m) (h1 : m ≤ l) : f' - (f - l) < l - m :=
  Nat.sub_lt_left_of_lt_add hf (by rw [Nat.sub_add_sub_cancel hl h1]; exact hm)

/-- After a part of the steps. -/
theorem Stage.after {f f' l : Nat} {a b : Kept σ Unit Unit} {x : Option (Out n gs) × Nat × Kept σ Unit Unit} {y z : Kept σ Unit Unit → Option (Out n gs) × Nat × Kept σ Unit Unit} {g : Kept σ Unit Unit → Kept σ Unit Unit}
    (hl : l ≤ f) (hf : f - l ≤ f') (h : Stage I ok l (f' - (f - l)) b x y) (hz : ∀ a', z a' = y (g a')) (hi : I a.held.st → I b.held.st) (hg : I a.held.st → Fits ok b → Fits ok a ∧ g a = b) : Stage I ok f f' a x z := by
  obtain ⟨o, m, d⟩ := x
  cases o with
  | some => trivial
  | none =>
    obtain ⟨h1, h0, h2, h3⟩ := h
    have e : f' - (f - l) - (l - m) = f' - (f - m) := steps_left h1 hl
    refine ⟨Nat.le_trans h1 hl, fun h => h0 (hi h), fun hm => ⟨fun ha hd => ?_, fun a' => ?_⟩, fun hm a' => ?_⟩
    · obtain ⟨h4, h6⟩ := (h2 (enough_left hl hm h1)).1 (hi ha) hd
      obtain ⟨h7, h8⟩ := hg ha h4
      exact ⟨h7, by rw [hz, h8, h6, e]⟩
    · obtain ⟨b', h⟩ := (h2 (enough_left hl hm h1)).2 (g a')
      exact ⟨b', by rw [hz, h, e]⟩
    · obtain ⟨b', h⟩ := h3 (short_left hl hf hm h1) (g a')
      exact ⟨b', (hz a').trans h⟩

/-- The steps weren't enough for the first part. -/
theorem Stage.short {f f' l : Nat} {a b : Kept σ Unit Unit} {x : Option (Out n gs) × Nat × Kept σ Unit Unit} {y z : Kept σ Unit Unit → Option (Out n gs) × Nat × Kept σ Unit Unit} {f'' : Nat}
    (hl : l ≤ f) (hf : f' < f - l) (h : Stage I ok l f'' b x y) (hi : I a.held.st → I b.held.st) (hz : ∀ a', ∃ b', z a' = (some (.reply (.stopped .pivots)), 0, b')) : Stage I ok f f' a x z := by
  obtain ⟨o, m, d⟩ := x
  cases o with
  | some => trivial
  | none => exact ⟨Nat.le_trans h.1 hl, fun ha => h.2.1 (hi ha), fun hm => absurd hf (by have := h.1; omega), fun _ => hz⟩

theorem bounds_near (N : Near E E' I ok) (ht : c.table ≤ c'.table) (hc : c.rounds ≤ c'.rounds) : ∀ (js : List Nat) (f f' : Nat) (t : Tab) (a : Kept σ Unit Unit),
    Stage I ok f f' a (bounds E n gs c .none js f t a) (bounds E' n gs c' .none js f' t)
  | [], f, f', t, a => ⟨Nat.le_refl _, id, fun _ => ⟨fun _ h => ⟨h, by rw [Nat.sub_self]; rfl⟩, fun a' => ⟨a', by rw [Nat.sub_self]; rfl⟩⟩, fun h => absurd h (by omega)⟩
  | j :: js, f, f', t, a => by
    have hb := bound_same (g := (Notes.none.meter c).toGauge) (g' := (Notes.none.meter c').toGauge) ht j f f' t
    unfold bounds
    dsimp only
    change Same _ _ _ ((Notes.none.meter c).bound j f t a.tables) _ at hb
    generalize (Notes.none.meter c).bound j f t a.tables = r at hb ⊢
    match r, hb with
    | .error _, _ => trivial
    | .ok ((.spent, _), _), _ => trivial
    | .ok ((.bounded t r, l), _), .inl h | .ok ((.unbounded t, l), _), .inl h => cases h
    | .ok ((.unbounded t, l), _), .inr ⟨hl, h⟩ =>
      dsimp only
      rw [visit_unit]
      generalize hv : (t.corner n).bind (M30Bound.tryPoint n gs) = v
      cases v with
      | some => trivial
      | none =>
        dsimp only
        have ih := bounds_near N ht hc js l (f' - (f - l)) t a
        by_cases hf : f - l ≤ f'
        · rw [ite_eq_left hf] at h
          refine .after (g := id) hl hf ih (fun a' => ?_) id fun _ h => ⟨h, rfl⟩
          conv => lhs; unfold bounds
          dsimp only
          rw [show (Notes.none.meter c').bound j f' _ a'.tables = _ from h]
          dsimp only
          rw [visit_unit, hv]; rfl
        · rw [ite_eq_right hf] at h
          refine .short hl (Nat.not_le.mp hf) ih id fun a' => ?_
          unfold bounds; dsimp only
          rw [show (Notes.none.meter c').bound j f' _ a'.tables = _ from h]
          exact ⟨_, rfl⟩
    | .ok ((.bounded t r, l), _), .inr ⟨hl, h⟩ =>
      dsimp only
      rw [visit_unit]
      generalize hv : (t.corner n).bind (M30Bound.tryPoint n gs) = v
      cases v with
      | some => trivial
      | none =>
        dsimp only
        have ih := bounds_near N ht hc js l (f' - (f - l)) t (Kept.add E n gs c .none a (.bound j) (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat)
        by_cases hf : f - l ≤ f'
        · rw [ite_eq_left hf] at h
          refine .after (g := fun a => Kept.add E' n gs c' .none a (.bound j) (lowest (t.parts r)) fun row => (row.1.getD j 0).toNat) hl hf ih (fun a' => ?_) (add_keeps N · _ _ _) fun h => add_near N hc h
          conv => lhs; unfold bounds
          dsimp only
          rw [show (Notes.none.meter c').bound j f' _ a'.tables = _ from h]
          dsimp only
          rw [visit_unit, hv]; rfl
        · rw [ite_eq_right hf] at h
          refine .short hl (Nat.not_le.mp hf) ih (add_keeps N · _ _ _) fun a' => ?_
          unfold bounds; dsimp only
          rw [show (Notes.none.meter c').bound j f' _ a'.tables = _ from h]
          exact ⟨_, rfl⟩

theorem sums_near (N : Near E E' I ok) (ht : c.table ≤ c'.table) (hc : c.rounds ≤ c'.rounds) : ∀ (ds : List Direction) (f f' : Nat) (t : Tab) (a : Kept σ Unit Unit),
    Stage I ok f f' a (sums E n gs c .none ds f t a) (sums E' n gs c' .none ds f' t)
  | [], f, f', t, a => ⟨Nat.le_refl _, id, fun _ => ⟨fun _ h => ⟨h, by rw [Nat.sub_self]; rfl⟩, fun a' => ⟨a', by rw [Nat.sub_self]; rfl⟩⟩, fun h => absurd h (by omega)⟩
  | dir :: ds, f, f', t, a => by
    have hb := bound_same (g := (Notes.none.meter c).toGauge) (g' := (Notes.none.meter c').toGauge) ht n f f' { t with eqns := t.eqns ++ [objective n t dir] }
    unfold sums
    dsimp only
    by_cases hw : longest (numbers (objective n t dir)) ≤ c.table
    case neg => rw [ite_eq_right hw]; trivial
    rw [ite_eq_left hw]
    change Same _ _ _ ((Notes.none.meter c).bound n f _ (note .none (.objective t dir) a).tables) _ at hb
    generalize (Notes.none.meter c).bound n f _ (note .none (.objective t dir) a).tables = r at hb ⊢
    match r, hb with
    | .error _, _ => trivial
    | .ok ((.spent, _), _), _ => trivial
    | .ok ((.bounded t r, l), _), .inl h | .ok ((.unbounded t, l), _), .inl h => cases h
    | .ok ((.unbounded t, l), _), .inr ⟨hl, h⟩ =>
      dsimp only
      rw [visit_unit]
      generalize hv : (({ t with eqns := t.eqns.filter (·.owner != .unknown n) } : Tab).corner n).bind (M30Bound.tryPoint n gs) = v
      cases v with
      | some => trivial
      | none =>
        dsimp only
        have ih := sums_near N ht hc ds l (f' - (f - l)) { t with eqns := t.eqns.filter (·.owner != .unknown n) } a
        by_cases hf : f - l ≤ f'
        · rw [ite_eq_left hf] at h
          refine .after (g := id) hl hf ih (fun a' => ?_) id fun _ h => ⟨h, rfl⟩
          conv => lhs; unfold sums
          dsimp only; rw [ite_eq_left (Nat.le_trans hw ht)]
          rw [show (Notes.none.meter c').bound n f' _ (note .none (.objective _ dir) a').tables = _ from h]
          dsimp only
          rw [visit_unit, hv]; rfl
        · rw [ite_eq_right hf] at h
          refine .short hl (Nat.not_le.mp hf) ih id fun a' => ?_
          unfold sums; dsimp only; rw [ite_eq_left (Nat.le_trans hw ht)]
          rw [show (Notes.none.meter c').bound n f' _ (note .none (.objective _ dir) a').tables = _ from h]
          exact ⟨_, rfl⟩
    | .ok ((.bounded t r, l), _), .inr ⟨hl, h⟩ =>
      dsimp only
      rw [visit_unit]
      generalize hv : (({ t with eqns := t.eqns.filter (·.owner != .unknown n) } : Tab).corner n).bind (M30Bound.tryPoint n gs) = v
      cases v with
      | some => trivial
      | none =>
        dsimp only
        have ih := sums_near N ht hc ds l (f' - (f - l)) { t with eqns := t.eqns.filter (·.owner != .unknown n) } (Kept.add E n gs c .none a (.sum dir) (lowest (t.parts r)) common)
        by_cases hf : f - l ≤ f'
        · rw [ite_eq_left hf] at h
          refine .after (g := fun a => Kept.add E' n gs c' .none a (.sum dir) (lowest (t.parts r)) common) hl hf ih (fun a' => ?_) (add_keeps N · _ _ _) fun h => add_near N hc h
          conv => lhs; unfold sums
          dsimp only; rw [ite_eq_left (Nat.le_trans hw ht)]
          rw [show (Notes.none.meter c').bound n f' _ (note .none (.objective _ dir) a').tables = _ from h]
          dsimp only
          rw [visit_unit, hv]; rfl
        · rw [ite_eq_right hf] at h
          refine .short hl (Nat.not_le.mp hf) ih (add_keeps N · _ _ _) fun a' => ?_
          unfold sums; dsimp only; rw [ite_eq_left (Nat.le_trans hw ht)]
          rw [show (Notes.none.meter c').bound n f' _ (note .none (.objective _ dir) a').tables = _ from h]
          exact ⟨_, rfl⟩

/-- **The round up to its divisions, with other limits.** It got there with `f` steps, of which `l` are left, and with the state `b`. With `f'` steps it gets there too, with the same state, if nothing in `b` shows that a limit made a difference. If more than `f'` steps were needed, it is out of steps. -/
theorem arrive_near (N : Near E E' I ok) (ht : c.table ≤ c'.table) (hc : c.rounds ≤ c'.rounds) {k k' f f' al al' l : Nat} {left left' : Option Left} {a b : Kept σ Unit Unit} (h : arrive E n gs c .none k f al left a = .ok (l, b)) :
    (f - l ≤ f' → I a.held.st → Fits ok b → arrive E' n gs c' .none k' f' al' left' a = .ok (f' - (f - l), b)) ∧
    (f' < f - l → ∃ e, arrive E' n gs c' .none k' f' al' left' a = .error e ∧ e.way = .met (.reply (.stopped .pivots)) ∧ e.pivots = 0) := by
  have hs := solve_same (m := Notes.none.meter c) (m' := Notes.none.meter c') ht f f' (start n (E.facts a.held.st))
  unfold arrive at h ⊢
  rw [N.facts, N.dirs]
  change Same _ _ _ ((Notes.none.meter c).solve f _ a.tables) _ at hs
  generalize (Notes.none.meter c).solve f _ a.tables = r at h hs
  match r, hs with
  | .error _, _ => cases h
  | .ok ((.spent, _), _), _ | .ok ((.clash .., _), _), _ => cases h
  | .ok ((.reached t, m), _), .inl h => cases h
  | .ok ((.reached t, m), _), .inr ⟨hm, hs⟩ =>
    have hs : (Notes.none.meter c').solve f' (start n (E.facts a.held.st)) a.tables = _ := hs
    dsimp only at h
    rw [visit_unit] at h
    generalize hv : (t.corner n).bind (M30Bound.tryPoint n gs) = v at h
    cases v with
    | some => cases h
    | none =>
      dsimp only at h
      have hb := bounds_near (n := n) (gs := gs) N ht hc (List.range n) m (f' - (f - m)) t a
      change Stage _ _ _ _ _ (bounds E n gs c .none (List.range n) m t { a with tables := _ }) _ at hb
      generalize bounds E n gs c .none (List.range n) m t _ = x at h hb
      obtain ⟨o, m₁, a₁⟩ := x
      cases o with
      | some => cases h
      | none =>
        dsimp only at h
        have hd := sums_near (n := n) (gs := gs) N ht hc E.dirs m₁ (f' - (f - m₁)) t a₁
        generalize sums E n gs c .none E.dirs m₁ t a₁ = x at h hd
        obtain ⟨o, m₂, a₂⟩ := x
        cases o with
        | some => cases h
        | none =>
          cases h
          obtain ⟨b1, b0, b2, b3⟩ := hb
          obtain ⟨d1, d0, d2, d3⟩ := hd
          by_cases h1 : f - m ≤ f'
          · rw [ite_eq_left h1] at hs
            rw [hs]
            dsimp only
            rw [visit_unit, hv]
            dsimp only
            by_cases h2 : f - m₁ ≤ f'
            · refine ⟨fun h3 hi hok => ?_, fun h3 => ?_⟩
              · obtain ⟨e1, e2⟩ := (d2 (enough_left (Nat.le_trans b1 hm) h3 d1)).1 (b0 hi) hok
                obtain ⟨e3, e4⟩ := (b2 (enough_left hm h2 b1)).1 hi e1
                have e4 : bounds E' n gs c' .none (List.range n) (f' - (f - m)) t { a with tables := () } = _ := e4
                rw [e4]
                dsimp only
                rw [show f' - (f - m) - (m - m₁) = f' - (f - m₁) from steps_left b1 hm, e2, show f' - (f - m₁) - (m₁ - l) = f' - (f - l) from steps_left d1 (Nat.le_trans b1 hm)]
              · obtain ⟨b', e⟩ := (b2 (enough_left hm h2 b1)).2 { a with tables := () }
                rw [e]
                dsimp only
                rw [show f' - (f - m) - (m - m₁) = f' - (f - m₁) from steps_left b1 hm]
                obtain ⟨b'', e⟩ := d3 (short_left (Nat.le_trans b1 hm) h2 h3 d1) b'
                rw [e]
                exact ⟨_, rfl, rfl, rfl⟩
            · refine ⟨fun h3 => absurd h3 (by omega), fun _ => ?_⟩
              obtain ⟨b', e⟩ := b3 (short_left hm h1 (Nat.not_le.mp h2) b1) { a with tables := () }
              rw [e]
              exact ⟨_, rfl, rfl, rfl⟩
          · rw [ite_eq_right h1] at hs
            rw [hs]
            exact ⟨fun h3 => absurd h3 (by omega), fun _ => ⟨_, rfl, rfl, rfl⟩⟩

end Round

/-! ## The two halves -/

/-- **The first half with fewer facts.** No fact ever leaves it, so their number at the end is the largest. -/
theorem first_near {n : Nat} {gs : List Con} {m m' : Nat} (h : m' ≤ m) (e e' : M63Joined.Early) :
    Near (M83Sums.firstHalf n gs m e) (M83Sums.firstHalf n gs m' e') (fun _ => True) fun st => st.facts.length ≤ m' where
  keeps _ _ _ _ _ := trivial
  lines := rfl
  facts := rfl
  dirs := rfl
  add a p ps d _ ho := by
    unfold M83Sums.firstHalf at ho ⊢
    dsimp only at ho ⊢
    unfold M30Bound.State.add at ho ⊢
    dsimp only at ho ⊢
    split at ho
    · exact ⟨ho, rfl⟩
    · split at ho
      · next hi => exact ⟨ho, by rw [ite_eq_left hi, ite_eq_left hi]⟩
      · next hi =>
        rw [ite_eq_right hi, ite_eq_right hi]
        split at ho
        · next hl =>
          have ho : a.facts.length ≤ m' := ho
          exact ⟨ho, by rw [ite_eq_left hl, ite_eq_left (Nat.le_trans h hl)]⟩
        · next hl =>
          have ho : (a.facts ++ [_]).length ≤ m' := ho
          rw [List.length_append, List.length_singleton] at ho
          exact ⟨by omega, by rw [ite_eq_right hl, ite_eq_right (by omega)]⟩

/-- **The second half with fewer facts.** Facts may leave it, and it notes the most that it had. -/
theorem later_near {n : Nat} {gs : List Con} {m m' : M51Retire.Limits} (ha : m'.archive = m.archive) (hd : m'.dominance = m.dominance) (e e' : M63Joined.Early) :
    Near (M83Sums.secondHalf n gs m e) (M83Sums.secondHalf n gs m' e') (fun st => st.facts.length ≤ st.peak) fun st => st.peak ≤ m'.facts ∧ st.full = false ∧ st.spent = false := by
  have touch (st : M51Retire.State) (ps) : (st.touch ps).facts.length = st.facts.length := List.length_map ..
  have keeps (st : M51Retire.State) (ps d) (hi : st.facts.length ≤ st.peak) : (st.add m n gs ps d).facts.length ≤ (st.add m n gs ps d).peak := by
    unfold M51Retire.State.add
    split
    · exact hi
    · split
      · exact hi
      · dsimp only
        split
        · exact hi
        · split
          · exact hi
          · show (_ ++ [_]).length ≤ max _ _
            rw [List.length_append, List.length_singleton]; exact Nat.le_max_right ..
  have add (st : M51Retire.State) (ps d) (hi : st.facts.length ≤ st.peak) (ho : (st.add m n gs ps d).peak ≤ m'.facts ∧ (st.add m n gs ps d).full = false ∧ (st.add m n gs ps d).spent = false) :
      (st.peak ≤ m'.facts ∧ st.full = false ∧ st.spent = false) ∧ st.add m' n gs ps d = st.add m n gs ps d := by
    unfold M51Retire.State.add at ho ⊢
    cases hp : M51Retire.propose n gs st.lines ps d with
    | none => rw [hp] at ho; exact ⟨ho, rfl⟩
    | some x =>
      obtain ⟨lines, s, r⟩ := x
      rw [hp] at ho
      dsimp only at ho ⊢
      by_cases hr : st.facts.any (M30Bound.implied r ·.row) = true
      · rw [ite_eq_left hr] at ho ⊢; rw [ite_eq_left hr]; exact ⟨ho, rfl⟩
      · rw [ite_eq_right hr] at ho ⊢; rw [ite_eq_right hr, hd, ha]
        have hk : (if m.dominance = true then M51Retire.undominated r st.facts else st.facts).length ≤ st.facts.length := by
          split
          · exact List.length_filter_le ..
          · exact Nat.le_refl _
        revert hk ho
        generalize (if m.dominance = true then M51Retire.undominated r st.facts else st.facts) = kept
        intro ho hk
        by_cases hl : kept.length < m.facts
        · have e : M51Retire.room m kept = some (kept, 0) := ite_eq_left hl
          rw [e] at ho ⊢
          dsimp only at ho ⊢
          split at ho
          · exact nomatch ho.2.2
          · next hs =>
            have ho : max st.peak (kept.length + 1) ≤ m'.facts ∧ (st.full || (0 : Nat) != 0) = false ∧ st.spent = false := ho
            have e' : M51Retire.room m' kept = some (kept, 0) := ite_eq_left (by omega)
            rw [e', ite_eq_right hs]
            exact ⟨⟨by omega, (Bool.or_eq_false_iff.mp ho.2.1).1, ho.2.2⟩, by dsimp only; rw [ite_eq_right hs]⟩
        · exfalso
          have e : M51Retire.room m kept = if m.evict && kept.length == m.facts then (M51Retire.evict kept).map (·, 1) else none := ite_eq_right hl
          rw [e] at ho
          generalize M51Retire.evict kept = v at ho
          by_cases hv : (m.evict && kept.length == m.facts) = true
          · rw [ite_eq_left hv] at ho
            cases v with
            | none => exact nomatch ho.2.1
            | some left =>
              dsimp only [Option.map] at ho
              split at ho
              · exact nomatch ho.2.2
              · exact nomatch (Bool.or_eq_false_iff.mp ho.2.1).2
          · rw [ite_eq_right hv] at ho; exact nomatch ho.2.1
  refine ⟨fun a p ps d hi => ?_, fun a p ps d hi ho => ?_, rfl, rfl, rfl⟩
  · cases p with
    | cut => exact keeps _ _ _ hi
    | _ => exact keeps _ _ _ (by rw [touch]; exact hi)
  · cases p with
    | cut => exact add _ _ _ hi ho
    | _ => exact add (a.touch ps) _ _ (by rw [touch]; exact hi) ho

/-! ## The second search, from there -/

section Resume

variable {σ : Type} {n : Nat} {gs : List Con}

/-- **Where a search stood before its first divisions**: the steps that it was allowed, those that were left, and its state. -/
structure Mark (σ : Type) where
  allowed : Nat
  left : Nat
  state : Kept σ Unit Unit

def Mark.used (m : Mark σ) : Nat := m.allowed - m.left

section Run

variable (E : Engine σ) (n gs) (c : Inner) (ord : Order)

/-- The rest of the first round, from `b`, and the rounds after it. -/
def onward (k fuel allow : Nat) (a b : Kept σ Unit Unit) : End n gs σ Unit Unit :=
  let x := walk (fun a => E.idle a.held.st) (Kept.cut E n gs c .none) (ord (E.facts a.held.st)) allow b
  if E.same x.1.held.st a.held.st then
    ⟨.met ((E.quiet x.1.held.st).elim .archive fun s => .reply (.stopped s)), k + 1, fuel, x.2.1, x.2.2, a, x.1⟩
  else roundsBy E n gs c .none ord k fuel x.2.1 x.2.2 x.1

/-- The rounds, with a mark. -/
def marked : (k fuel allow : Nat) → Kept σ Unit Unit → End n gs σ Unit Unit × Option (Mark σ)
  | 0, fuel, allow, a => (roundsBy E n gs c .none ord 0 fuel allow none a, none)
  | k + 1, fuel, allow, a => match arrive E n gs c .none k fuel allow none a with
    | .error e => (e, none)
    | .ok (left, b) => (onward n gs E c ord k left allow a b, some ⟨fuel, left, b⟩)

/-- **The rounds from a mark**, if it passes the test and the steps are enough. Else from the beginning. -/
def resumed (test : Kept σ Unit Unit → Bool) (k fuel allow : Nat) (a : Kept σ Unit Unit) (m : Option (Mark σ)) : End n gs σ Unit Unit := match k, m with
  | k + 1, some m => if m.used ≤ fuel && test m.state then onward n gs E c ord k (fuel - m.used) allow a m.state else roundsBy E n gs c .none ord (k + 1) fuel allow none a
  | k, _ => roundsBy E n gs c .none ord k fuel allow none a

end Run

theorem roundsBy_onward {E : Engine σ} {c : Inner} {ord : Order} {k fuel allow : Nat} {a : Kept σ Unit Unit} :
    roundsBy E n gs c .none ord (k + 1) fuel allow none a = match arrive E n gs c .none k fuel allow none a with
      | .error e => e
      | .ok (left, b) => onward n gs E c ord k left allow a b := by
  conv => lhs; unfold roundsBy
  cases arrive E n gs c .none k fuel allow none a <;> rfl

theorem marked_same {E : Engine σ} {c : Inner} {ord : Order} : ∀ {k fuel allow : Nat} {a : Kept σ Unit Unit}, (marked n gs E c ord k fuel allow a).1 = roundsBy E n gs c .none ord k fuel allow none a
  | 0, _, _, _ => rfl
  | k + 1, fuel, allow, a => by
    rw [roundsBy_onward]; unfold marked; dsimp only
    cases arrive E n gs c .none k fuel allow none a <;> rfl

/-- What a mark says. -/
theorem marked_arrive {E : Engine σ} {c : Inner} {ord : Order} {k fuel allow : Nat} {a : Kept σ Unit Unit} {m : Mark σ} (h : (marked n gs E c ord k fuel allow a).2 = some m) :
    m.allowed = fuel ∧ ∃ k', arrive E n gs c .none k' fuel allow none a = .ok (m.left, m.state) := by
  cases k with
  | zero => cases h
  | succ k =>
    unfold marked at h
    dsimp only at h
    cases e : arrive E n gs c .none k fuel allow none a with
    | error => rw [e] at h; cases h
    | ok x => rw [e] at h; cases h; exact ⟨rfl, k, e⟩

/-- **From the mark it is the same search**, in everything that it returns. -/
theorem resumed_same {E E' : Engine σ} {I ok : σ → Prop} {c c' : Inner} {ord ord' : Order} {test : Kept σ Unit Unit → Bool} (ht : ∀ b, test b = true → Near E E' I ok ∧ c.table ≤ c'.table ∧ c.rounds ≤ c'.rounds ∧ Fits ok b)
    {k f al k' f' al' : Nat} {a : Kept σ Unit Unit} (hi : I a.held.st) : resumed n gs E' c' ord' test k' f' al' a (marked n gs E c ord k f al a).2 = roundsBy E' n gs c' .none ord' k' f' al' none a := by
  cases k' with
  | zero => rfl
  | succ k' =>
    cases e : (marked n gs E c ord k f al a).2 with
    | none => rfl
    | some m =>
      unfold resumed
      dsimp only
      split
      · next h =>
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨N, t1, t2, t3⟩ := ht _ h2
        obtain ⟨e1, kk, e2⟩ := marked_arrive e
        have h1 : f - m.left ≤ f' := e1 ▸ of_decide_eq_true h1
        rw [roundsBy_onward, (arrive_near N t1 t2 e2).1 h1 hi t3, show m.used = f - m.left by unfold Mark.used; rw [e1]]
      · rfl

end Resume

/-! ## The finder -/

section Finder

variable (n : Nat) (gs : List Con)

structure Marks where
  first : Option (Mark M30Bound.State) := none
  later : Option (Mark M51Retire.State) := none

/-- Nothing that the limits `lim'` would have changed is in the first half's state. -/
def test₁ (lim lim' : Limits) (b : Kept M30Bound.State Unit Unit) : Bool :=
  lim.caps.table ≤ lim'.caps.table && lim.caps.rounds ≤ lim'.caps.rounds && lim'.facts ≤ lim.facts && b.held.st.facts.length ≤ lim'.facts && b.held.refused == 0

def test₂ (lim lim' : Limits) (b : Kept M51Retire.State Unit Unit) : Bool :=
  lim.caps.table ≤ lim'.caps.table && lim.caps.rounds ≤ lim'.caps.rounds && lim'.archive == lim.archive && lim'.dominance == lim.dominance &&
    b.held.st.peak ≤ lim'.facts && !b.held.st.full && !b.held.st.spent && b.held.refused == 0

def start₁ : Kept M30Bound.State Unit Unit := ⟨{ st := M46Allow.initial gs }, (), ()⟩
def start₂ : Kept M51Retire.State Unit Unit := ⟨{ st := M51Retire.initial gs }, (), ()⟩

/-- **The finder, with the marks of its halves.** -/
def findMarked (ord : Order) (lim : Limits) : Result n gs Unit Unit × Marks :=
  let E := M83Sums.firstHalf n gs lim.facts lim.early
  let (x, m) := marked n gs E lim.caps.inner ord lim.rounds lim.pivots lim.divisors (start₁ gs)
  let a : Part n gs _ Unit Unit := ⟨x.told E lim.caps, x⟩
  if a.told.answers then (⟨one a, a, none⟩, ⟨m, none⟩)
  else
    let E := M83Sums.secondHalf n gs lim.toLimits lim.early
    let (x, m') := marked n gs E lim.caps.inner ord lim.rounds (lim.pivots - (lim.pivots - a.ending.pivots)) (lim.second.getD a.ending.divisors) (start₂ gs)
    let b : Part n gs _ Unit Unit := ⟨x.told E lim.caps, x⟩
    (⟨two a b, a, some b⟩, ⟨m, m'⟩)

/-- **The finder with the limits `lim'`**, from the marks of a search with `lim`. -/
def findFrom (ord : Order) (lim lim' : Limits) (ms : Marks) : Result n gs Unit Unit :=
  let E := M83Sums.firstHalf n gs lim'.facts lim'.early
  let x := resumed n gs E lim'.caps.inner ord (test₁ lim lim') lim'.rounds lim'.pivots lim'.divisors (start₁ gs) ms.first
  let a : Part n gs _ Unit Unit := ⟨x.told E lim'.caps, x⟩
  if a.told.answers then ⟨one a, a, none⟩
  else
    let E := M83Sums.secondHalf n gs lim'.toLimits lim'.early
    let x := resumed n gs E lim'.caps.inner ord (test₂ lim lim') lim'.rounds (lim'.pivots - (lim'.pivots - a.ending.pivots)) (lim'.second.getD a.ending.divisors) (start₂ gs) ms.later
    let b : Part n gs _ Unit Unit := ⟨x.told E lim'.caps, x⟩
    ⟨two a b, a, some b⟩

variable {n gs} {ord ord' : Order} {lim lim' : Limits}

theorem findMarked_same : (findMarked n gs ord lim).1 = runBy ord n gs lim := by
  unfold findMarked
  dsimp only
  rw [marked_same]
  show _ = findBy ord n gs lim .none () ()
  unfold findBy
  dsimp only
  show Prod.fst (if (firstBy ord n gs lim .none () ()).told.answers = true then _ else _) = _
  by_cases h : (firstBy ord n gs lim .none () ()).told.answers = true
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h, marked_same]; rfl

theorem test₁_ok {b : Kept M30Bound.State Unit Unit} (h : test₁ lim lim' b = true) : lim'.facts ≤ lim.facts ∧ lim.caps.table ≤ lim'.caps.table ∧ lim.caps.rounds ≤ lim'.caps.rounds ∧ Fits (fun st => st.facts.length ≤ lim'.facts) b := by
  unfold test₁ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.2, h.1.1.1.1, h.1.1.1.2, h.1.2, h.2⟩

theorem test₂_ok {b : Kept M51Retire.State Unit Unit} (h : test₂ lim lim' b = true) : (lim'.archive = lim.archive ∧ lim'.dominance = lim.dominance) ∧
    lim.caps.table ≤ lim'.caps.table ∧ lim.caps.rounds ≤ lim'.caps.rounds ∧ Fits (fun st => st.peak ≤ lim'.facts ∧ st.full = false ∧ st.spent = false) b := by
  unfold test₂ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨⟨h4, h5⟩, h1, h2, ⟨h6, h7, h8⟩, h9⟩

/-- **The second search may begin at the first one's marks**: the same answer, the same evidence, the same steps and limits, whatever the limits and orders of the two are. -/
theorem findFrom_same : findFrom n gs ord' lim lim' (findMarked n gs ord lim).2 = runBy ord' n gs lim' := by
  have h₁ : resumed n gs (M83Sums.firstHalf n gs lim'.facts lim'.early) lim'.caps.inner ord' (test₁ lim lim') lim'.rounds lim'.pivots lim'.divisors (start₁ gs) (findMarked n gs ord lim).2.first =
      roundsBy (M83Sums.firstHalf n gs lim'.facts lim'.early) n gs lim'.caps.inner .none ord' lim'.rounds lim'.pivots lim'.divisors none (start₁ gs) := by
    have e : (findMarked n gs ord lim).2.first = (marked n gs (M83Sums.firstHalf n gs lim.facts lim.early) lim.caps.inner ord lim.rounds lim.pivots lim.divisors (start₁ gs)).2 := by
      unfold findMarked; dsimp only; split <;> rfl
    rw [e]
    exact resumed_same (fun b h => have h := test₁_ok h; ⟨first_near h.1 .., h.2⟩) trivial
  have h₂ (f al : Nat) : resumed n gs (M83Sums.secondHalf n gs lim'.toLimits lim'.early) lim'.caps.inner ord' (test₂ lim lim') lim'.rounds f al (start₂ gs) (findMarked n gs ord lim).2.later =
      roundsBy (M83Sums.secondHalf n gs lim'.toLimits lim'.early) n gs lim'.caps.inner .none ord' lim'.rounds f al none (start₂ gs) := by
    have e : (findMarked n gs ord lim).2.later = none ∨ ∃ f₀ al₀, (findMarked n gs ord lim).2.later =
        (marked n gs (M83Sums.secondHalf n gs lim.toLimits lim.early) lim.caps.inner ord lim.rounds f₀ al₀ (start₂ gs)).2 := by
      unfold findMarked; dsimp only; split
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    rcases e with e | ⟨f₀, al₀, e⟩
    · rw [e]; unfold resumed; split <;> first | rfl | (rename_i h; cases h)
    · rw [e]
      refine resumed_same (fun b h => have h := test₂_ok h; ⟨later_near h.1.1 h.1.2 .., h.2⟩) ?_
      show (gs.zipIdx.map _).length ≤ gs.length
      rw [List.length_map, List.length_zipIdx]; exact Nat.le_refl _
  unfold findFrom
  dsimp only
  rw [h₁]
  simp only [h₂]
  rfl

/-- **Both halves of a search with `lim'` are out of steps before their first divisions**, as the marks of a search with `lim` show. -/
def outOfSteps (lim lim' : Limits) (ms : Marks) : Bool := match ms.first, ms.later with
  | some a, some b => lim'.pivots < a.used && 0 < b.used && 0 < lim'.rounds &&
      (lim.caps.table ≤ lim'.caps.table && lim.caps.rounds ≤ lim'.caps.rounds && lim'.facts ≤ lim.facts && lim'.archive == lim.archive && lim'.dominance == lim.dominance)
  | _, _ => false

/-- **Then the second search may be left out**: it has no answer. -/
theorem outOfSteps_none (h : outOfSteps lim lim' (findMarked n gs ord lim).2 = true) : M144Stops.foundOf (runBy ord' n gs lim') = .stopped .limit := by
  unfold outOfSteps at h
  cases e₁ : (findMarked n gs ord lim).2.first with
  | none => rw [e₁] at h; cases h
  | some a =>
    cases e₂ : (findMarked n gs ord lim).2.later with
    | none => rw [e₁, e₂] at h; cases h
    | some b =>
      rw [e₁, e₂] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨ha, hb⟩, hr⟩, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      have e₁ : (marked n gs (M83Sums.firstHalf n gs lim.facts lim.early) lim.caps.inner ord lim.rounds lim.pivots lim.divisors (start₁ gs)).2 = some a := by
        rw [← e₁]; unfold findMarked; dsimp only; split <;> rfl
      obtain ⟨f₀, al₀, e₂⟩ : ∃ f₀ al₀, (marked n gs (M83Sums.secondHalf n gs lim.toLimits lim.early) lim.caps.inner ord lim.rounds f₀ al₀ (start₂ gs)).2 = some b := by
        unfold findMarked at e₂; dsimp only at e₂; split at e₂
        · cases e₂
        · exact ⟨_, _, e₂⟩
      obtain ⟨a1, _, a2⟩ := marked_arrive e₁
      obtain ⟨b1, _, b2⟩ := marked_arrive e₂
      obtain ⟨k, hk⟩ : ∃ k, lim'.rounds = k + 1 := ⟨lim'.rounds - 1, by omega⟩
      unfold Mark.used at ha hb
      obtain ⟨x, x1, x2, x3⟩ := (arrive_near (c' := lim'.caps.inner) (k' := k) (f' := lim'.pivots) (al' := lim'.divisors) (left' := none) (first_near (n := n) (gs := gs) h3 lim.early lim'.early) h1 h2 a2).2 (by omega)
      have x1 : roundsBy (M83Sums.firstHalf n gs lim'.facts lim'.early) n gs lim'.caps.inner .none ord' lim'.rounds lim'.pivots lim'.divisors none (start₁ gs) = x := by
        rw [hk, roundsBy_onward, x1]
      have part₁ : firstBy ord' n gs lim' .none () () = ⟨x.told (M83Sums.firstHalf n gs lim'.facts lim'.early) lim'.caps, x⟩ := by
        unfold firstBy; dsimp only
        rw [show roundsBy _ n gs lim'.caps.inner .none ord' lim'.rounds lim'.pivots lim'.divisors none ⟨{ st := M46Allow.initial gs }, (), ()⟩ = x from x1]
      obtain ⟨y, y1, y2, _⟩ := (arrive_near (c' := lim'.caps.inner) (k' := k) (f' := lim'.pivots - (lim'.pivots - x.pivots)) (al' := lim'.second.getD x.divisors) (left' := none)
        (later_near (n := n) (gs := gs) h4 h5 lim.early lim'.early) h1 h2 b2).2 (by omega)
      have y1 : roundsBy (M83Sums.secondHalf n gs lim'.toLimits lim'.early) n gs lim'.caps.inner .none ord' lim'.rounds (lim'.pivots - (lim'.pivots - x.pivots)) (lim'.second.getD x.divisors) none (start₂ gs) = y := by
        rw [hk, roundsBy_onward, y1]
      unfold runBy findBy
      dsimp only
      rw [part₁]
      have tx : x.told (M83Sums.firstHalf n gs lim'.facts lim'.early) lim'.caps = .closed (.said (.replied (.stopped .pivots))) := by unfold End.told; rw [x2]; rfl
      rw [tx]
      have part₂ : laterBy ord' n gs lim' .none ⟨.closed (.said (.replied (.stopped .pivots))), x⟩ = ⟨y.told (M83Sums.secondHalf n gs lim'.toLimits lim'.early) lim'.caps, y⟩ := by
        unfold laterBy; dsimp only
        rw [show roundsBy _ n gs lim'.caps.inner .none ord' lim'.rounds _ _ none ⟨{ st := M51Retire.initial gs }, _, _⟩ = y from y1]
      have ty : y.told (M83Sums.secondHalf n gs lim'.toLimits lim'.early) lim'.caps = .closed (.said (.replied (.stopped .pivots))) := by unfold End.told; rw [y2]; rfl
      rw [part₂, ty]
      unfold M144Stops.foundOf two M83Sums.conclude Told.halt
      dsimp only
      cases x.last.held.wide <;> cases y.last.held.wide <;> cases y.left <;> rfl

end Finder

/-! ## The command's two searches -/

open Cleap.Bridge.M20Linear (gcds)
open Cleap.Bridge.NegFind (Found)
open Cleap.Bridge.M135Miss (Barrier)

/-- **`M182Retry.look`, where the second search begins at the first one's marks**, or is left out if they say that it has no answer. The marks are of the guards divided by their common divisors, so where there is one, the second search starts from the beginning. -/
def look (n : Nat) (gs : List Con) (lim : Limits) : Found × List Barrier :=
  if gs.all fun c => gcds c.cs ≤ 1 then
    let (r, ms) := findMarked n gs id lim
    match M144Stops.foundOf r with
    | .stopped why =>
      if M182Retry.missed r.barriers && !outOfSteps lim (M182Retry.small lim) ms then match M144Stops.foundOf (findFrom n gs M182Retry.order lim (M182Retry.small lim) ms) with
        | .stopped _ => (.stopped why, r.barriers)
        | found => (found, r.barriers)
      else (.stopped why, r.barriers)
    | found => (found, r.barriers)
  else M182Retry.look n gs lim ()

/-- **It gives the command's answer**, and what stopped the first search. -/
theorem look_same (n : Nat) (gs : List Con) (lim : Limits) : look n gs lim = M182Retry.look n gs lim () := by
  unfold look
  split
  case isFalse => rfl
  case isTrue h =>
    have h := List.all_eq_true.mp h
    have first : M174Divide.look n gs lim () = (M144Stops.foundOf (findMarked n gs id lim).1, (findMarked n gs id lim).1.barriers) := by
      rw [M174Divide.look_plain fun c hc => of_decide_eq_true (h c hc), findMarked_same]
      show (M144Stops.foundOf (M113Look.run n gs lim), (M113Look.run n gs lim).barriers) = _
      rw [M113Look.run_same]
      unfold runBy
      rw [M175Order.findBy_id]; rfl
    unfold M182Retry.look
    rw [first]
    have again : M144Stops.foundOf (findFrom n gs M182Retry.order lim (M182Retry.small lim) (findMarked n gs id lim).2) = M182Retry.again n gs lim := by rw [findFrom_same]; rfl
    dsimp only
    rw [again]
    cases M144Stops.foundOf (findMarked n gs id lim).1 with
    | stopped why =>
      dsimp only
      cases ho : outOfSteps lim (M182Retry.small lim) (findMarked n gs id lim).2 with
      | false => rw [Bool.not_false, Bool.and_true]; cases M182Retry.again n gs lim <;> rfl
      | true =>
        have : M182Retry.again n gs lim = .stopped .limit := outOfSteps_none ho
        rw [this, Bool.not_true, Bool.and_false]
        rw [ite_eq_right Bool.false_ne_true]
        split <;> rfl
    | _ => rfl

end Cleap.Bridge.M221Resume
