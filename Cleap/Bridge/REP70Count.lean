import Cleap.Bridge.REP32Cost

/-!
# Cleap.Bridge.REP70Count: how many runs of a reading end with one value (step REP70)

doc/TASK-LEAN-AFTER-811.md; doc/DESIGN.md D24, D33, Q22. Step REP32 counts the choices of a reading. Here its runs are
counted, and only those that end with a value of one kind.

* `ends p o n D`: the runs of `o` from `D` that end within `n` choices, with a value that has `p`.
* **`ends_same`**: two readings that have their results in the same maps have equally many runs of each kind. So the
  order in which some fields are asked for doesn't change the number of runs that end with given values.
* `ends_mul`: if another reading follows, with `T` runs after each end of that kind, there are `T` times as many.
* **`not_late`**: two readings, each followed by another one that depends on the values alone. If the whole runs are
  alike, and for each value there are equally many first runs, then the first readings end at the same time.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open KicsLean
open PairEnv (Two)

section Count

variable {β γ δ : Type}

/-- **The runs that end from `D` within `n` choices, with a value that has `p`.** -/
def ends (p : β → Bool) (o : DecisionMap → List Bool → Walk β) : Nat → DecisionMap → Nat
  | 0, D => match o D [] with
    | .ok y _ _ => if p y then 1 else 0
    | _ => 0
  | n + 1, D => match o D [] with
    | .ok y _ _ => if p y then 1 else 0
    | .need i => ends p o n ((i, dec false) :: D) + ends p o n ((i, dec true) :: D)
    | .bad => 0

variable {o : DecisionMap → List Bool → Walk β} {o' : DecisionMap → List Bool → Walk γ} {D E : DecisionMap} {n : Nat}
  {i : ID} {p : β → Bool} {p' : γ → Bool}

theorem ends_ok {y : β} {D' : DecisionMap} {r : List Bool} (h : o D [] = .ok y D' r) :
    ∀ n, ends p o n D = if p y then 1 else 0
  | 0 => by unfold ends; rw [h]
  | _ + 1 => by unfold ends; rw [h]

theorem ends_need (h : o D [] = .need i) (n : Nat) :
    ends p o (n + 1) D = ends p o n ((i, dec false) :: D) + ends p o n ((i, dec true) :: D) := by
  conv => lhs; unfold ends
  rw [h]

/-- **Two readings that go alike** have equally many runs of a kind. -/
theorem ends_like (ho : Reading o) (ho' : Reading o') : ∀ (n : Nat) {D E : DecisionMap},
    (∀ ks, Like (fun _ _ => True) (fun y _ y' _ => p y = p' y') (o D ks) (o' E ks)) →
    ends p o n D = ends p' o' n E := by
  have both : ∀ {n : Nat} {D E : DecisionMap} {y D' r y' E' r'}, o D [] = .ok y D' r → o' E [] = .ok y' E' r' →
      (∀ ks, Like (fun _ _ => True) (fun y _ y' _ => p y = p' y') (o D ks) (o' E ks)) →
      ends p o n D = ends p' o' n E := fun hr hr' h => by
    have h₀ := h []
    rw [hr, hr'] at h₀
    rw [ends_ok hr, ends_ok hr', h₀.2]
  intro n
  induction n with
  | zero =>
    intro D E h
    have h₀ := h []
    cases hr : o D [] <;> cases hr' : o' E [] <;> rw [hr, hr'] at h₀ <;> first | exact h₀.elim | skip
    · exact both hr hr' h
    · unfold ends; rw [hr, hr']
  | succ n ih =>
    intro D E h
    have h₀ := h []
    cases hr : o D [] <;> cases hr' : o' E [] <;> rw [hr, hr'] at h₀ <;> first | exact h₀.elim | skip
    · exact both hr hr' h
    · have next := fun k => ih fun ks => by
        have := h (k :: ks)
        rwa [(ho.step hr).2, (ho'.step hr').2] at this
      rw [ends_need hr, ends_need hr', next false, next true]

/-- More choices than are needed change nothing. -/
theorem ends_le : ∀ {n m : Nat} {D : DecisionMap}, Within o n D → n ≤ m → ends p o m D = ends p o n D
  | 0, m, D, ⟨y, h⟩, _ => by rw [ends_ok (h []), ends_ok (h [])]
  | n + 1, m, D, .inl ⟨y, h⟩, _ => by rw [ends_ok (h []), ends_ok (h [])]
  | n + 1, m + 1, D, .inr ⟨i, hi, hw⟩, hm => by
    rw [ends_need hi, ends_need hi, ends_le (hw false) (Nat.le_of_succ_le_succ hm),
      ends_le (hw true) (Nat.le_of_succ_le_succ hm)]
  | _ + 1, 0, _, _, hm => (Nat.not_succ_le_zero _ hm).elim

theorem ends_look (ho : Reading o) (h : ∀ j, D.lookup j = E.lookup j) (hw : Within o n D) :
    ends p o n D = ends p o n E := by
  induction n generalizing D E with
  | zero =>
    obtain ⟨y, hd⟩ := hw
    rw [ends_ok (hd []), ends_ok (ho.done (hd []) (fun j d hj => (h j).symm.trans hj) [])]
  | succ n ih =>
    rcases hw with ⟨y, hd⟩ | ⟨i, hi, hw⟩
    · rw [ends_ok (hd []), ends_ok (ho.done (hd []) (fun j d hj => (h j).symm.trans hj) [])]
    · rw [ends_need hi, ends_need ((same_look ho h).2 i hi), ih (lookup_cons_congr h _) (hw false),
        ih (lookup_cons_congr h _) (hw true)]

/-- **A choice that the reading can't end without may be made first**, with the same number of runs. -/
theorem ends_first (ho : Reading o) : ∀ {n : Nat} {D : DecisionMap}, Two D → Within o n D → D.lookup i = none →
    (∀ E, Two E → Ext D E → Done o E → E.lookup i ≠ none) → ∃ m, n = m + 1 ∧ (∀ k, Within o m ((i, dec k) :: D)) ∧
      ends p o n D = ends p o m ((i, dec false) :: D) + ends p o m ((i, dec true) :: D)
  | 0, D, hT, hw, hi, hd => (hd D hT (Ext.refl D) hw hi).elim
  | _ + 1, D, hT, .inl hw, hi, hd => (hd D hT (Ext.refl D) hw hi).elim
  | n + 1, D, hT, .inr ⟨j, hj, hw⟩, hi, hd => by
    refine ⟨n, rfl, ?_⟩
    by_cases hij : j = i
    · subst hij
      exact ⟨hw, ends_need hj n⟩
    · have hjD := (ho.step hj).1
      have open_ : ∀ k, DecisionMap.lookup ((j, dec k) :: D) i = none := fun k =>
        (Grows.lookup_cons_ne (Ne.symm hij) _ _).trans hi
      have ih := fun k => ends_first ho (two_cons hT j k) (hw k) (open_ k) fun E hT hE =>
        hd E hT ((Ext.cons hjD _).trans hE)
      obtain ⟨m, rfl, w₀, c₀⟩ := ih false
      obtain ⟨m', hm, w₁, c₁⟩ := ih true
      cases hm
      have wait : ∀ k, o ((i, dec k) :: D) [] = .need j := fun k =>
        ho.later hj (Ext.cons hi _) ((Grows.lookup_cons_ne hij _ _).trans hjD)
      have sw := fun k b : Bool => lookup_swap (Ne.symm hij) (dec k) (dec b) D
      refine ⟨fun k => .inr ⟨j, wait k, fun b => ?_⟩, ?_⟩
      · cases b
        · exact (w₀ k).look ho (sw k false)
        · exact (w₁ k).look ho (sw k true)
      · rw [ends_need hj, c₀, c₁, ends_need (wait false), ends_need (wait true), ends_look ho (sw false false) (w₀ _),
          ends_look ho (sw true false) (w₀ _), ends_look ho (sw false true) (w₁ _), ends_look ho (sw true true) (w₁ _)]
        exact Nat.add_add_add_comm ..

/-- **Two readings that have their results in the same maps**, with values of the same kind, have equally many runs of
that kind. -/
theorem ends_same (ho : Reading o) (ho' : Reading o') : ∀ {n : Nat} {D : DecisionMap}, Two D → Within o n D →
    Within o' n D → (∀ E, Two E → Ext D E → Done o' E → Done o E) →
    (∀ E y y', Two E → Ext D E → (∀ ks, o E ks = .ok y E ks) → (∀ ks, o' E ks = .ok y' E ks) → p y = p' y') →
    (∀ E, Two E → Ext D E → Done o E → Done o' E) → ends p o n D = ends p' o' n D := by
  have now : ∀ {n : Nat} {D : DecisionMap}, Two D → Done o D →
      (∀ E y y', Two E → Ext D E → (∀ ks, o E ks = .ok y E ks) → (∀ ks, o' E ks = .ok y' E ks) → p y = p' y') →
      (∀ E, Two E → Ext D E → Done o E → Done o' E) → ends p o n D = ends p' o' n D := fun {n D} hT hd hv h => by
    obtain ⟨y', hy'⟩ := h D hT (Ext.refl D) hd
    obtain ⟨y, hy⟩ := hd
    rw [ends_ok (hy []), ends_ok (hy' []), hv D y y' hT (Ext.refl D) hy hy']
  intro n
  induction n with
  | zero => exact fun hT hw _ _ hv h => now hT hw hv h
  | succ n ih =>
    intro D hT hw hw' h' hv h
    rcases hw with hd | ⟨i, hi, hw⟩
    · exact now hT hd hv h
    have hiD := (ho.step hi).1
    obtain ⟨m, hm, w, c⟩ := ends_first (p := p') ho' hT hw' hiD fun E hT hE hd hl =>
      (h' E hT hE hd).not_need (ho.later hi hE hl)
    cases hm
    have ih := fun k => ih (two_cons hT i k) (hw k) (w k) (fun E hT hE => h' E hT ((Ext.cons hiD _).trans hE))
      (fun E y y' hT hE => hv E y y' hT ((Ext.cons hiD _).trans hE)) fun E hT hE => h E hT ((Ext.cons hiD _).trans hE)
    rw [ends_need hi, c, ih false, ih true]

/-- A run of the kind is counted. -/
theorem ends_pos (ho : Reading o) : ∀ {n : Nat} {D : DecisionMap} {u : List Bool} {y : β} {D' : DecisionMap},
    Within o n D → o D u = .ok y D' [] → p y = true → 1 ≤ ends p o n D := by
  have now : ∀ {n : Nat} {D : DecisionMap} {u : List Bool} {y : β} {D' : DecisionMap}, Done o D → o D u = .ok y D' [] →
      p y = true → 1 ≤ ends p o n D := fun ⟨z, hz⟩ h hp => by
    rw [hz] at h
    cases h
    rw [ends_ok (hz []), hp]
    exact Nat.le_refl 1
  intro n
  induction n with
  | zero => exact fun hw h hp => now hw h hp
  | succ n ih =>
    intro D u y D' hw h hp
    rcases hw with hd | ⟨i, hi, hw⟩
    · exact now hd h hp
    rw [ends_need hi]
    match u, h with
    | [], h => rw [hi] at h; cases h
    | false :: u, h => exact Nat.le_trans (ih (hw false) (((ho.step hi).2 _ _).symm.trans h) hp) (Nat.le_add_right ..)
    | true :: u, h => exact Nat.le_trans (ih (hw true) (((ho.step hi).2 _ _).symm.trans h) hp) (Nat.le_add_left ..)

/-! ## One reading after another -/

/-- The value `y`, after the reading `f`. -/
abbrev late (f : DecisionMap → List Bool → Walk γ) (y : β) (D : DecisionMap) (ks : List Bool) : Walk β :=
  (f D ks).bind fun _ D ks => .ok y D ks

/-- `o` and then `f`, with the value of `o`. -/
abbrev thenRun (o : DecisionMap → List Bool → Walk β) (f : DecisionMap → List Bool → Walk γ) (D : DecisionMap)
    (ks : List Bool) : Walk β := (o D ks).bind (late f)

variable {f : DecisionMap → List Bool → Walk γ}

theorem late_reading (hf : Reading f) (y : β) : Reading (late f y) := hf.bind fun _ => .ok _

theorem thenRun_reading (ho : Reading o) (hf : Reading f) : Reading (thenRun o f) := ho.bind (late_reading hf)

theorem ends_late {y : β} (hp : p y = true) : ∀ (n : Nat) (D : DecisionMap),
    ends p (late f y) n D = ends (fun _ => true) f n D := by
  intro n
  induction n with
  | zero =>
    intro D
    unfold ends late
    cases f D [] with
    | ok z E r => exact ite_eq_left hp
    | need i => rfl
    | bad => rfl
  | succ n ih =>
    intro D
    cases h : f D [] with
    | ok z E r => rw [ends_ok h, ends_ok (y := y) (by unfold late; rw [h]; rfl), hp]
    | need i => rw [ends_need h, ends_need (by unfold late; rw [h]; rfl), ih, ih]
    | bad => unfold ends late; rw [h]; rfl

theorem ends_late_none {y : β} (hp : p y = false) : ∀ (n : Nat) (D : DecisionMap), ends p (late f y) n D = 0 := by
  have hn : ¬ p y = true := fun h => nomatch hp.symm.trans h
  intro n
  induction n with
  | zero =>
    intro D
    unfold ends late
    cases f D [] with
    | ok z E r => exact ite_eq_right hn
    | need i => rfl
    | bad => rfl
  | succ n ih =>
    intro D
    cases h : f D [] with
    | ok z E r => exact (ends_ok (y := y) (by unfold late; rw [h]; rfl) _).trans (ite_eq_right hn)
    | need i => rw [ends_need (by unfold late; rw [h]; rfl), ih, ih]
    | bad => unfold ends late; rw [h]; rfl

/-- **With `T` runs of `f` after each end of the kind, there are `T` times as many runs.** -/
theorem ends_mul (ho : Reading o) (hf : Reading f) {M T : Nat} : ∀ {n : Nat} {D : DecisionMap}, Within o n D →
    (∀ ks, thenRun o f D ks ≠ .bad) →
    (∀ u y E, o D u = .ok y E [] → p y = true → Within f M E ∧ ends (fun _ => true) f M E = T) →
    ends p (thenRun o f) (n + M) D = ends p o n D * T := by
  have now : ∀ {n : Nat} {D : DecisionMap}, Done o D → (∀ ks, thenRun o f D ks ≠ .bad) →
      (∀ u y E, o D u = .ok y E [] → p y = true → Within f M E ∧ ends (fun _ => true) f M E = T) →
      ends p (thenRun o f) (n + M) D = ends p o n D * T := fun {n D} ⟨y, hy⟩ hb h => by
    have e : ends p (thenRun o f) (n + M) D = ends p (late f y) (n + M) D :=
      ends_like (thenRun_reading ho hf) (late_reading hf y) _ fun ks => by
        have : thenRun o f D ks = late f y D ks := by unfold thenRun; rw [hy]; rfl
        rw [this]
        cases hl : late f y D ks with
        | need i => trivial
        | ok y D r => exact ⟨rfl, rfl⟩
        | bad => exact hb ks (this.trans hl)
    rw [e, ends_ok (hy [])]
    cases hp : p y with
    | false => exact (ends_late_none hp ..).trans (Nat.zero_mul T).symm
    | true =>
      obtain ⟨w, hT⟩ := h [] y D (hy []) hp
      rw [ends_late hp, ends_le w (Nat.le_add_left ..), hT]
      exact (Nat.one_mul T).symm
  intro n
  induction n with
  | zero => exact fun hw hb h => now hw hb h
  | succ n ih =>
    intro D hw hb h
    rcases hw with hd | ⟨i, hi, hw⟩
    · exact now hd hb h
    have hj : thenRun o f D [] = .need i := by unfold thenRun; rw [hi]; rfl
    have next := fun k => ih (hw k) (fun ks => by
      rw [← ((thenRun_reading ho hf).step hj).2]; exact hb _)
      fun u y E hu => h (k :: u) y E (((ho.step hi).2 _ _).trans hu)
    rw [Nat.succ_add, ends_need hj, ends_need hi, next false, next true, Nat.add_mul]

/-! ## Two readings in step -/

variable {o₁ o₂ : DecisionMap → List Bool → Walk β} {f₁ f₂ : DecisionMap → List Bool → Walk γ}

/-- What is said of a reading `o`, and a reading `f` after it that depends on the value of `o` alone. -/
structure Stage (o : DecisionMap → List Bool → Walk β) (f : DecisionMap → List Bool → Walk γ) (n : Nat) : Prop where
  first : Reading o
  second : Reading f
  bound : Within o n []
  whole : ∀ ks, thenRun o f [] ks ≠ .bad
  after : ∀ {u y E}, o [] u = .ok y E [] → ∃ M, Within f M E
  only : ∀ {u u' y E E'}, o [] u = .ok y E [] → o [] u' = .ok y E' [] → Pace f f E E'

/-- Alternatives that are left over stay. -/
theorem more (ho : Reading o) : ∀ {w : List Bool} {D : DecisionMap} {y : β} {G : DecisionMap},
    (∀ ks, o D ks ≠ .bad) → o D w = .ok y G [] → ∀ r, o D (w ++ r) = .ok y G r
  | [], D, y, G, _, h, r => by
    have := ho.done h (Ext.refl D)
    cases h.symm.trans (this [])
    exact this r
  | k :: w, D, y, G, hb, h, r => by
    cases h₀ : o D [] with
    | need i =>
      have hs := (ho.step h₀).2 k
      exact (hs (w ++ r)).trans (more ho (fun ks => by rw [← hs]; exact hb _) ((hs w).symm.trans h) r)
    | ok z E s => rw [ho.done h₀ (Ext.refl D)] at h; cases h
    | bad => exact (hb _ h₀).elim

/-- Where a reading waits after some alternatives: a map from which it goes on. -/
theorem wait_at (ho : Reading o) : ∀ {n : Nat} {w : List Bool} {D : DecisionMap}, Within o n D → o D w = .need i →
    ∃ E, o E [] = .need i ∧ Within o n E ∧ ∀ ks, o D (w ++ ks) = o E ks
  | _, [], D, hw, h => ⟨D, h, hw, fun _ => rfl⟩
  | 0, _ :: _, _, ⟨_, hy⟩, h => by rw [hy] at h; cases h
  | _ + 1, _ :: _, _, .inl ⟨_, hy⟩, h => by rw [hy] at h; cases h
  | _ + 1, k :: w, _, .inr ⟨_, hj, hw⟩, h => by
    have hs := (ho.step hj).2 k
    obtain ⟨E, h₁, h₂, h₃⟩ := wait_at ho (hw k) ((hs w).symm.trans h)
    exact ⟨E, h₁, h₂.succ, fun ks => (hs (w ++ ks)).trans (h₃ ks)⟩

/-- After each end with one value `f` ends within one number of choices, in equally many runs. -/
theorem Stage.count (S : Stage o f n) {u : List Bool} {y : β} (hu : o [] u = .ok y E []) : ∃ M T, 1 ≤ T ∧
    ∀ {u' E'}, o [] u' = .ok y E' [] → ∀ m, M ≤ m → Within f m E' ∧ ends (fun _ => true) f m E' = T := by
  obtain ⟨M, w⟩ := S.after hu
  obtain ⟨r, z, G, hr⟩ := w.run S.second
  refine ⟨M, ends (fun _ => true) f M E, ends_pos S.second w hr rfl, fun hu' m hm => ?_⟩
  have pace := S.only hu hu'
  have w' := pace.within S.second S.second w
  refine ⟨w'.le hm, (ends_le w' hm).trans (ends_like S.second S.second M fun ks => ?_).symm⟩
  have := pace ks
  revert this
  cases f E ks <;> cases f _ ks <;> intro h <;> first | exact h.elim | trivial | exact ⟨h.1, rfl⟩

/-- **The second program's first reading doesn't go on when the first one's has ended.** Say it did, with the value `y`.
Then all its runs from there have this value, and there are at least two. So `f₁` has more runs after `y` than `f₂`.
But both have equally many whole runs with `y`, and equally many first runs, so `f₁` and `f₂` have equally many. -/
theorem not_late [DecidableEq β] (S₁ : Stage o₁ f₁ n) (S₂ : Stage o₂ f₂ n)
    (same : ∀ y, ends (fun z => decide (z = y)) o₁ n [] = ends (fun z => decide (z = y)) o₂ n [])
    (whole : ∀ ks, Like (fun _ _ => True) (fun y _ y' _ => y = y') (thenRun o₁ f₁ [] ks) (thenRun o₂ f₂ [] ks))
    {u : List Bool} {y : β} (hu : o₁ [] u = .ok y D []) (hi : o₂ [] u = .need i) : False := by
  obtain ⟨E, hEi, hw, hE⟩ := wait_at S₂.first S₂.bound hi
  have hD := more S₁.first (fun ks hb => S₁.whole ks (by unfold thenRun; rw [hb]; rfl)) hu
  have tail : ∀ ks, Like (fun _ _ => True) (fun y _ y' _ => y = y') (late f₁ y D ks) (thenRun o₂ f₂ E ks) :=
      fun ks => by
    have := whole (u ++ ks)
    unfold thenRun at this
    rwa [hD, hE] at this
  have to : ∀ {w z G}, o₂ E w = .ok z G [] → o₂ [] (u ++ w) = .ok z G [] := fun h => (hE _).trans h
  have good : ∀ ks, o₂ E ks ≠ .bad := fun ks hb => S₂.whole (u ++ ks) (by unfold thenRun; rw [hE, hb]; rfl)
  -- Whatever comes next, the first reading of the second program can still end, and with `y`.
  have run : ∀ k, ∃ w G, o₂ E (k :: w) = .ok y G [] := fun k => by
    match n, hw with
    | 0, hw => exact (hw.not_need hEi).elim
    | n + 1, hw =>
      obtain ⟨w, z, G, h⟩ := (hw.need hEi k).run S₂.first
      have h := ((S₂.first.step hEi).2 k w).trans h
      obtain ⟨M, hM⟩ := S₂.after (to h)
      obtain ⟨r, x, H, hr⟩ := hM.run S₂.second
      have t := tail (k :: w ++ r)
      unfold thenRun late at t
      rw [more S₂.first good h r] at t
      change Like _ _ _ ((f₂ G r).bind _) at t
      rw [hr] at t
      refine ⟨w, G, ?_⟩
      cases hf : f₁ D (k :: w ++ r) with
      | ok _ _ _ => rw [hf] at t; cases t.2; exact h
      | need _ => rw [hf] at t; exact t.elim
      | bad => rw [hf] at t; exact t.elim
  obtain ⟨w₀, G₀, r₀⟩ := run false
  obtain ⟨w₁, G₁, r₁⟩ := run true
  obtain ⟨M₁, T₁, _, c₁⟩ := S₁.count hu
  obtain ⟨M₂, T₂, pos, c₂⟩ := S₂.count (to r₀)
  have m₁ := Nat.le_max_left M₁ M₂
  have m₂ := Nat.le_max_right M₁ M₂
  generalize max M₁ M₂ = M at m₁ m₂
  let p : β → Bool := fun z => decide (z = y)
  have hp : p y = true := decide_eq_true rfl
  have eqs : ∀ {z}, p z = true → z = y := fun h => of_decide_eq_true h
  have all : ends p (thenRun o₁ f₁) (n + M) [] = ends p (thenRun o₂ f₂) (n + M) [] :=
    ends_like (thenRun_reading S₁.first S₁.second) (thenRun_reading S₂.first S₂.second) _ fun ks =>
      (whole ks).imp fun _ _ _ _ h => by rw [h]
  rw [ends_mul S₁.first S₁.second S₁.bound S₁.whole fun u' z E' h hz => c₁ (eqs hz ▸ h) M m₁,
    ends_mul S₂.first S₂.second S₂.bound S₂.whole fun u' z E' h hz => c₂ (eqs hz ▸ h) M m₂, same y] at all
  have a : 1 ≤ ends p o₂ n [] := ends_pos S₂.first S₂.bound (to r₀) hp
  have hT : T₁ = T₂ := Nat.eq_of_mul_eq_mul_left a all
  have rest : ends p (late f₁ y) (n + M) D = ends p (thenRun o₂ f₂) (n + M) E :=
    ends_like (late_reading S₁.second y) (thenRun_reading S₂.first S₂.second) _ fun ks =>
      (tail ks).imp fun _ _ _ _ h => by rw [h]
  rw [ends_late hp, (c₁ hu (n + M) (Nat.le_trans m₁ (Nat.le_add_left ..))).2,
    ends_mul S₂.first S₂.second hw (fun ks => by
      have := S₂.whole (u ++ ks)
      unfold thenRun at this
      rwa [hE] at this) fun u' z E' h hz => c₂ (to (eqs hz ▸ h)) M m₂, hT] at rest
  have two : 2 ≤ ends p o₂ n E := by
    match n, hw with
    | 0, hw => exact (hw.not_need hEi).elim
    | n + 1, hw =>
      rw [ends_need hEi]
      have s := (S₂.first.step hEi).2
      exact Nat.add_le_add (ends_pos S₂.first (hw.need hEi false) ((s _ _).symm.trans r₀) hp)
        (ends_pos S₂.first (hw.need hEi true) ((s _ _).symm.trans r₁) hp)
  have := Nat.mul_le_mul_right T₂ two
  omega

end Count

end Cleap.Trace.Obs.FieldsEnv
