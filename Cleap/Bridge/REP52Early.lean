import Cleap.Bridge.REP32Cost
import Cleap.Bridge.REP42Uses

/-!
# Cleap.Bridge.REP52Early: two pieces that end alike when run once end at the same time (step REP52)

doc/TASK-LEAN-AFTER-726.md; doc/DESIGN.md D24, D33, Q22. An environment `x` of one bit, and a piece that gives a bit and
may read `x`. A client asks for the result and then for `x`; another runs the piece twice. Do these two tests decide?

The test `(y, x)` leaves open where the result ends and `x` begins: a toss may be the last of the piece or the first of
`x`. The test with two runs shows it, on average:

* `Known v D`: from the map `D` on `x` is `v`. **`touch`**: a run of the piece either has all of `x`, or nothing of it.
* **`early`**: suppose that both tests agree, and that one piece ends its run without having asked for `x`. Then the
  other can't still be running. Else it would ask for `x` in all the runs that go on from there. So what is left to it
  of the two runs costs as much, on average, as `x` with a run, whereas the first has only a second run before it,
  which costs less.
-/

namespace Cleap.Trace.Obs.Reruns

open KicsLean
open FieldsEnv Uses
open PairEnv (Two beside_refl demand_traced demands_traced)

/-! ## Readings -/

section Readings

variable {β : Type} {o : DecisionMap → List Bool → Walk β}

theorem two_of {D : DecisionMap} (h : TwoMap D) : Two D := fun _ _ hd => two_look h hd

/-- **Where a reading waits after some alternatives**: a map from which it goes on. -/
theorem mid (ho : Reading o) : ∀ {w : List Bool} {D : DecisionMap} {i : ID}, (∀ ks, o D ks ≠ .bad) → TwoMap D →
    o D w = .need i → ∃ E, o E [] = .need i ∧ Ext D E ∧ TwoMap E ∧ ∀ ks, o D (w ++ ks) = o E ks
  | [], D, _, _, hT, h => ⟨D, h, Ext.refl D, hT, fun _ => rfl⟩
  | k :: w, D, i, hb, hT, h => by
    cases h₀ : o D [] with
    | bad => exact (hb _ h₀).elim
    | ok y D' r => rw [ho.done h₀ (Ext.refl D)] at h; cases h
    | need j =>
      obtain ⟨hj, hs⟩ := ho.step h₀
      obtain ⟨E, h₁, h₂, h₃, h₄⟩ := mid ho (fun ks => by rw [← hs]; exact hb _) (hT.cons j k) ((hs k w).symm.trans h)
      exact ⟨E, h₁, (Ext.cons hj _).trans h₂, h₃, fun ks => (hs k (w ++ ks)).trans (h₄ ks)⟩

/-- **Two complete runs from one map, whose decisions never disagree, are one run.** -/
theorem compat (ho : Reading o) : ∀ {w w' : List Bool} {D E E' : DecisionMap} {y y' : β},
    (∀ {D D' ks r y}, o D ks = .ok y D' r → Ends o D ks y D' r) → (∀ ks, o D ks ≠ .bad) →
    o D w = .ok y E [] → o D w' = .ok y' E' [] →
        (∀ i k k', E.lookup i = some (dec k) → E'.lookup i = some (dec k') → k = k') →
    E = E' := by
  intro w
  induction w with
  | nil =>
    intro w' D E E' y y' _ _ h h' _
    have hD := ho.done h (Ext.refl D)
    rw [hD] at h h'
    cases h; cases h'; rfl
  | cons k w ih =>
    intro w' D E E' y y' he hb h h' hc
    cases h₀ : o D [] with
    | bad => exact (hb _ h₀).elim
    | ok z D' r => rw [ho.done h₀ (Ext.refl D)] at h; cases h
    | need j =>
      obtain ⟨hj, hs⟩ := ho.step h₀
      cases w' with
      | nil => rw [h₀] at h'; cases h'
      | cons k' w' =>
        rw [hs] at h h'
        have e := (he h).ext j _ (Grows.lookup_cons_self ..)
        have e' := (he h').ext j _ (Grows.lookup_cons_self ..)
        cases hc j k k' e e'
        exact ih he (fun ks => by rw [← hs]; exact hb _) h h' hc

theorem done_sub {a : Ty} {x : L a} {g t : List (Leaf a)} (h : ∀ l ∈ t, l ∈ g) {E : DecisionMap} :
    FieldsEnv.Done (demands g x) E → FieldsEnv.Done (demands t x) E :=
  fun ⟨_, hd⟩ => FieldsEnv.demands_known fun l hl => settled_of_ok (hd []) l (h l hl)

theorem pace_of {γ : Type} {o' : DecisionMap → List Bool → Walk γ} {D E : DecisionMap} {N : ID → ID → Prop}
    {Q : β → DecisionMap → γ → DecisionMap → Prop} (h : ∀ ks,
        Like N Q (o D ks) (o' E ks)) : Pace o o' D E := fun ks => by
  have h := h ks
  revert h
  cases o D ks <;> cases o' E ks <;> intro h <;> first | exact h.elim | trivial | exact ⟨h.1, trivial⟩

/-- One number of alternatives is enough for several readings. -/
theorem bound {a : Ty} (x : L a) (D : DecisionMap) (hb : ∀ g ks, demands g x D ks ≠ .bad) : ∀ gs : List (List (Leaf a)),
    ∃ n, ∀ g ∈ gs, ∀ m, n ≤ m → Within (demands g x) m D
  | [] => ⟨0, fun _ h => (List.not_mem_nil h).elim⟩
  | g :: gs => by
    obtain ⟨n, hn⟩ := bound x D hb gs
    obtain ⟨m, hm⟩ := demands_within g x (hb g)
    refine ⟨max n m, fun g' hg k hk => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hm.le (Nat.le_trans (Nat.le_max_right ..) hk)
    · exact hn g' hg k (Nat.le_trans (Nat.le_max_left ..) hk)

end Readings

/-! ## The environment, and two runs -/

section Trio

/-- `x`, and the results of two runs. -/
abbrev Trio : Ty := .pair .bit (.pair .bit .bit)
abbrev lx : Leaf Trio := .fst .bit
abbrev l₁ : Leaf Trio := .snd (.fst .bit)
abbrev l₂ : Leaf Trio := .snd (.snd .bit)

variable (d : Tm [] .bit) (e e' : Tm [.shared .bit] .bit) (s₁ s₂ : Supply)

abbrev trio : L Trio := Pair.L.mk (envOf d) (show L (.pair .bit .bit) from Pair.L.mk (runOf d e s₁) (runOf d e s₂))

/-- The reading of `x`, and that of the run at `s`. -/
abbrev readX : DecisionMap → List Bool → Walk Bool := demand .bit (envOf d)
abbrev readY (s : Supply) : DecisionMap → List Bool → Walk Bool := demand .bit (runOf d e s)

/-- The two runs and the environment have their choices apart. -/
structure Apart : Prop where
  env₁ : ∀ i, Under s₁ i → ¬ OfEnv d i
  env₂ : ∀ i, Under s₂ i → ¬ OfEnv d i
  runs : ∀ i, Under s₁ i → ¬ Under s₂ i

/-- From `D` on, `x` is `v`, without a choice. -/
def Known (v : Bool) (D : DecisionMap) : Prop := ∀ ks, readX d D ks = .ok v D ks
/-- Nothing of `x` has been asked for. -/
abbrev Fresh (D : DecisionMap) : Prop := LookOn (OfEnv d) D []

variable {d e e' s₁ s₂} {D E : DecisionMap} {v : Bool}

theorem Known.of_ok {D' : DecisionMap} {ks r : List Bool} (h : readX d D ks = .ok v D' r) : Known d v D' :=
  (demand_ends _ _ h).settled D' (Ext.refl D')

theorem Known.mono (h : Known d v D) (hE : Ext D E) : Known d v E := (demand_ends _ _ (h [])).settled E hE

theorem Known.look (hD : TwoMap D) (hE : LookOn (OfEnv d) D E) (h : Known d v E) : Known d v D := fun ks => by
  have T := copy_local d 0 [] hD hE .bit D E (beside_refl ..) ks
  change Like _ _ (readX d D ks) (readX d E ks) at T
  rw [h ks] at T
  cases hr : readX d D ks with
  | need i => rw [hr] at T; exact T.elim
  | bad => rw [hr] at T; exact T.elim
  | ok v' D' r =>
    rw [hr] at T
    obtain ⟨rfl, rfl, l, rfl, hl, _⟩ := T
    cases List.append_cancel_right (as := []) hl
    rfl

/-- Nothing of `x` has been asked for, so it has the same reading as at the start. -/
theorem fresh_like (hD : TwoMap D) (h : Fresh d D) (ks : List Bool) : Like (fun i j => i = j ∧ OfEnv d i)
    (fun v D' v' E' => v = v' ∧ Beside (OfEnv d) D [] D' E') (readX d D ks) (readX d [] ks) :=
  copy_local d 0 [] hD h .bit D [] (beside_refl ..) ks

/-- **After a run of the piece either `x` is known, or nothing of it has been asked for.** -/
theorem touch {s : Supply} (hs : ∀ i, Under s i → ¬ OfEnv d i) {ks r : List Bool} {y : Bool} (hD : TwoMap D)
    (h : readY d e s [] ks = .ok y D r) : (∃ v, Known d v D) ∨ Fresh d D := by
  obtain ⟨g, u, vs, D₁, hg, hl⟩ := run_reach hs (fun _ h => (List.not_mem_nil h).elim) h
  cases g with
  | nil => cases hg; exact .inr hl
  | cons l g =>
    obtain ⟨v, hv⟩ := settled_of_ok hg l List.mem_cons_self
    cases l
    exact .inl ⟨v, Known.look hD hl fun ks => hv D₁ (Ext.refl _) ks⟩

/-- What a run decides, and what `x` does. -/
theorem run_adds {s : Supply} (hD : TwoMap D) {ks r : List Bool} {y : Bool} {D' : DecisionMap}
    (h : readY d e s D ks = .ok y D' r) : ∃ n, D' = n ++ D ∧ TwoMap n ∧ ∀ x ∈ n, Near d s x.1 :=
  adds_of_sim (x := Uses.both d e s) (l := .snd .bit) (both_local hD fun _ _ => rfl) h
theorem env_adds (hD : TwoMap D) {ks r : List Bool} {y : Bool} {D' : DecisionMap}
    (h : readX d D ks = .ok y D' r) : ∃ n, D' = n ++ D ∧ TwoMap n ∧ ∀ x ∈ n, OfEnv d x.1 :=
  adds_of_sim (copy_local d 0 [] hD fun _ _ => rfl) h

theorem run_far (ap : Apart d s₁ s₂) (hD : TwoMap D) {ks r : List Bool} {y : Bool} {D' : DecisionMap}
    (h : readY d e s₁ D ks = .ok y D' r) (hl : LookOn (Under s₂) D []) : TwoMap D' ∧ LookOn (Under s₂) D' [] := by
  obtain ⟨n, rfl, hn, hR⟩ := run_adds hD h
  exact ⟨two_append hn hD, fun i hi => (LookOn.outside (R := Under s₂) (fun x hx hu =>
    (hR x hx).elim (ap.env₂ _ hu) fun h₁ => ap.runs _ h₁ hu) i hi).trans (hl i hi)⟩
theorem env_far (ap : Apart d s₁ s₂) (hD : TwoMap D) {ks r : List Bool} {y : Bool} {D' : DecisionMap}
    (h : readX d D ks = .ok y D' r) (hl : LookOn (Under s₂) D []) : TwoMap D' ∧ LookOn (Under s₂) D' [] := by
  obtain ⟨n, rfl, hn, hR⟩ := env_adds hD h
  exact ⟨two_append hn hD, fun i hi =>
      (LookOn.outside (R := Under s₂) (fun x hx hu => ap.env₂ _ hu (hR x hx)) i hi).trans
    (hl i hi)⟩

theorem run_not_bad (s : Supply) (hD : TwoMap D) (ks : List Bool) : readY d e s D ks ≠ .bad :=
  (both_local (e := e) (s := s) hD (fun _ _ => rfl) (.snd .bit) D D (beside_refl ..) ks).left

theorem trio_not_bad (hD : TwoMap D) (g : List (Leaf Trio)) (ks : List Bool) :
    demands g (trio d e s₁ s₂) D ks ≠ .bad := by
  let R : ID → Prop := fun i => OfEnv d i ∨ Under s₁ i ∨ Under s₂ i
  have fr : ∀ i, R i → Free (fun i j => i = j ∧ R i) (Beside R D D) i := fun i hi => beside_free hD (fun _ _ => rfl) hi
  have env : SimVal _ _ .bit (envOf d) (envOf d) := tr_sim 0 d (fits_reg d fun i hi => fr i (.inl hi)) .nil
  have h₁ := tr_sim 0 e (fits_run e fun i (hi : Under s₁ i) => fr i (.inr (.inl hi))) (.shared env .nil)
  have h₂ := tr_sim 0 e (fits_run e fun i (hi : Under s₂ i) => fr i (.inr (.inr hi))) (.shared env .nil)
  exact ((SimVal.pair env (.pair h₁ h₂)).demands g (beside_refl ..) ks).left

/-- **A run in two maps in which `x` has the same value**, if it has decided nothing itself. -/
theorem known_runs {s : Supply} (hs : ∀ i, Under s i → ¬ OfEnv d i) (P : ID → Option Nat)
    (hD : TwoMap D) (hE : TwoMap E)
    (h : Known d v D) (h' : Known d v E) (hl : LookOn (Under s) D []) (hl' : LookOn (Under s) E []) :
    Alike P P (Uses.both d e s) (Uses.both d e s) D E := by
  refine both_env hs hD hE (fun g ks => ?_) fun i hi => (hl i hi).trans (hl' i hi).symm
  have all : ∀ {D}, Known d v D → ∀ g : List (Leaf .bit), ∀ ks,
      demands g (envOf d) D ks = .ok (g.map fun _ => v) D ks := by
    intro D h g
    induction g with
    | nil => exact fun _ => rfl
    | cons l g ih =>
      cases l
      intro ks
      show (readX d D ks).bind _ = _
      rw [h ks]
      show (demands g (envOf d) D ks).bind _ = _
      rw [ih]
      rfl
  rw [all h, all h']
  exact ⟨rfl, rfl, [], [], rfl, rfl, rfl⟩

/-- The result, and then `x`. -/
theorem yx_ok {ks r vs : List Bool} {D' : DecisionMap} (h : demands [l₁, lx] (trio d e s₁ s₂) D ks = .ok vs D' r) :
    ∃ y D₁ r₁ v, readY d e s₁ D ks = .ok y D₁ r₁ ∧ readX d D₁ r₁ = .ok v D' r ∧ vs = [y, v] := by
  change (readY d e s₁ D ks).bind _ = _ at h
  cases h₁ : readY d e s₁ D ks with
  | need i => rw [h₁] at h; cases h
  | bad => rw [h₁] at h; cases h
  | ok y D₁ r₁ =>
    rw [h₁] at h
    change ((readX d D₁ r₁).bind _).bind _ = _ at h
    cases h₂ : readX d D₁ r₁ with
    | need i => rw [h₂] at h; cases h
    | bad => rw [h₂] at h; cases h
    | ok v D₂ r₂ =>
      rw [h₂] at h
      cases h
      exact ⟨y, D₁, r₁, v, rfl, h₂, rfl⟩

end Trio

/-! ## The two tests -/

section Early

variable (d : Tm [] .bit) (e e' : Tm [.shared .bit] .bit) (s₁ s₂ : Supply) (P P' : ID → Option Nat)

/-- **What the two tests say**, of `x` and two runs numbered at `s₁` and `s₂`. -/
structure Tests : Prop where
  apart : Apart d s₁ s₂
  /-- The two runs are of one piece. -/
  one : ∀ g ks, LikeLog P P (demands g (Uses.both d e s₁) [] ks) (demands g (Uses.both d e s₂) [] ks)
  one' : ∀ g ks, LikeLog P' P' (demands g (Uses.both d e' s₁) [] ks) (demands g (Uses.both d e' s₂) [] ks)
  yx : ∀ ks, LikeLog P P' (demands [l₁, lx] (trio d e s₁ s₂) [] ks) (demands [l₁, lx] (trio d e' s₁ s₂) [] ks)
  yy : ∀ ks, LikeLog P P' (demands [l₁, l₂] (trio d e s₁ s₂) [] ks) (demands [l₁, l₂] (trio d e' s₁ s₂) [] ks)

variable {d e e' s₁ s₂ P P'}

theorem like_flip {β γ : Type} {v : Walk β} {w : Walk γ} {Q : β → DecisionMap → γ → DecisionMap → Prop}
    (h : Like (fun i j => P i = P' j) Q v w) : Like (fun i j => P' i = P j) (fun y E x D => Q x D y E) w v := by
  cases v <;> cases w <;> first | exact h.elim | exact Eq.symm h | exact ⟨h.1.symm, h.2⟩

theorem Tests.symm (h : Tests d e e' s₁ s₂ P P') : Tests d e' e s₁ s₂ P' P :=
  ⟨h.apart, h.one', h.one, fun ks => (like_flip (h.yx ks)).imp fun _ _ _ _ h => ⟨h.1.symm, h.2.symm⟩,
    fun ks => (like_flip (h.yy ks)).imp fun _ _ _ _ h => ⟨h.1.symm, h.2.symm⟩⟩

theorem two_nil : TwoMap [] := fun _ h => (List.not_mem_nil h).elim

/-- **One piece ends without having asked for `x`: then the other doesn't go on.** -/
theorem early (h : Tests d e e' s₁ s₂ P P') {w : List Bool} {y : Bool} {E : DecisionMap}
    (hE : readY d e' s₁ [] w = .ok y E []) (hx : ∀ v, ¬ Known d v E) {i : ID} :
        readY d e s₁ [] w ≠ .need i := fun hi => by
  have ap := h.apart
  have rd := demand_reading .bit (runOf d e s₁)
  have ends := fun {D D' ks r y} =>
    demand_ends (x := runOf d e s₁) .bit (D := D) (D' := D') (ks := ks) (ks' := r) (v := y)
  obtain ⟨D, hD, _, hT, hw⟩ := mid rd (run_not_bad s₁ two_nil) two_nil hi
  have hD : readY d e s₁ D [] = .need i := hD
  have hw : ∀ ks, readY d e s₁ [] (w ++ ks) = readY d e s₁ D ks := hw
  -- The second piece is at `E`.
  have hwE : ∀ ks, readY d e' s₁ [] (w ++ ks) = .ok y E ks := by
    obtain ⟨⟨u, hu, hm⟩, _, _⟩ := demand_ends _ _ hE
    rw [List.append_nil] at hu
    subst hu
    exact hm
  obtain ⟨hET, rE⟩ := run_far ap two_nil hE fun _ _ => rfl
  have fE : Fresh d E := (touch ap.env₁ hET hE).elim (fun ⟨v, hv⟩ => (hx v hv).elim) id
  -- What is left of the first piece's run, and then `x`, is seen as `x` alone.
  have hb : ∀ ks, Like (fun _ _ => True) (fun vs D' b D'' => ∃ y, vs = [y, b] ∧ TwoMap D' ∧ TwoMap D'' ∧ Known d b D' ∧
      Known d b D'' ∧ LookOn (Under s₂) D' [] ∧ LookOn (Under s₂) D'' [])
      (demands [l₁, lx] (trio d e s₁ s₂) D ks) (readX d [] ks) := fun ks => by
    have a := h.yx (w ++ ks)
    have c := fresh_like hET fE ks
    have ea : demands [l₁, lx] (trio d e s₁ s₂) [] (w ++ ks) = demands [l₁, lx] (trio d e s₁ s₂) D ks := by
      show (readY d e s₁ [] (w ++ ks)).bind _ = (readY d e s₁ D ks).bind _
      rw [hw]
    have eb : demands [l₁, lx] (trio d e' s₁ s₂) [] (w ++ ks) =
        ((readX d E ks).bind fun v D ks => .ok [v] D ks).bind fun vs D ks => .ok (y :: vs) D ks := by
      show (readY d e' s₁ [] (w ++ ks)).bind _ = _
      rw [hwE]
      rfl
    rw [← ea]
    rw [eb] at a
    cases hr : demands [l₁, lx] (trio d e s₁ s₂) [] (w ++ ks) <;> cases hr' : readX d E ks <;>
      cases hr'' : readX d [] ks <;> rw [hr, hr'] at a <;> rw [hr', hr''] at c <;>
      first | exact a.elim | exact c.elim | trivial | skip
    obtain ⟨rfl, rfl, _⟩ := a
    obtain ⟨rfl, rfl, _⟩ := c
    obtain ⟨y', D₁, r₁, v, h₁, h₂, hv⟩ := yx_ok hr
    cases hv
    obtain ⟨T₁, u₁⟩ := run_far ap two_nil h₁ fun _ _ => rfl
    obtain ⟨T₂, u₂⟩ := env_far ap T₁ h₂ u₁
    obtain ⟨T₃, u₃⟩ := env_far ap two_nil hr'' fun _ _ => rfl
    exact ⟨rfl, _, rfl, T₂, T₃, .of_ok h₂, .of_ok hr'', u₂, u₃⟩
  -- One number of alternatives for all averages.
  obtain ⟨n₁, b₁⟩ := bound (trio d e s₁ s₂) D (trio_not_bad hT) [[lx], [l₁, lx], [l₁, l₂], [l₁, lx, l₂]]
  obtain ⟨n₂, b₂⟩ := bound (trio d e s₁ s₂) [] (trio_not_bad two_nil) [[lx, l₂], [l₂, lx]]
  obtain ⟨n₃, b₃⟩ := bound (trio d e' s₁ s₂) [] (trio_not_bad two_nil) [[l₂], [l₂, lx]]
  let n := max n₁ (max n₂ n₃)
  have b₁ := fun g hg => b₁ g hg n (Nat.le_max_left ..)
  have b₂ := fun g hg => b₂ g hg n (Nat.le_trans (Nat.le_max_left n₂ n₃) (Nat.le_max_right ..))
  have b₃ := fun g hg => b₃ g hg n (Nat.le_trans (Nat.le_max_right n₂ n₃) (Nat.le_max_right ..))
  let C : Tm [.shared .bit] .bit → List (Leaf Trio) → DecisionMap → Nat := fun e g D =>
    cost (demands g (trio d e s₁ s₂)) n D
  have R : ∀ e g, Reading (demands g (trio d e s₁ s₂)) := fun e g => demands_reading g _
  -- **Whenever the first piece ends from here, it has asked for `x`.**
  have asked : ∀ D', Two D' → Ext D D' → FieldsEnv.Done (readY d e s₁) D' → ∃ v, Known d v D' := by
    rintro D' hT' hE' ⟨z, hz⟩
    obtain ⟨u, F, hF, hu⟩ := (demand_traced .bit (runOf d e s₁)).follow hT' hE' (run_not_bad s₁ hT) (hz [])
    have hu := hu []
    rw [List.append_nil] at hu
    have hF₀ : readY d e s₁ [] (w ++ u) = .ok z F [] := (hw u).trans hu
    rcases touch ap.env₁ (run_far ap two_nil hF₀ fun _ _ => rfl).1 hF₀ with ⟨v, hv⟩ | fF
    · exact ⟨v, hv.mono hF⟩
    have DF := (demand_ends _ _ hu).ext
    have fD : Fresh d D := fun j hj => by
      cases hj' : D.lookup j with
      | none => rfl
      | some k => exact nomatch (DF j k hj').symm.trans (fF j hj)
    -- Both cost the same, so the piece has ended wherever `x` has.
    have p : C e [lx] D = C e [l₁, lx] D := by
      have p₁ : Pace (demands [lx] (trio d e s₁ s₂)) (readX d) D [] := pace_of (N := fun _ _ => True)
          (Q := fun _ _ _ _ => True) fun ks => by
        have a := fresh_like hT fD ks
        show Like _ _ ((readX d D ks).bind _) _
        cases h₁ : readX d D ks <;> cases h₂ : readX d [] ks <;> rw [h₁, h₂] at a <;>
          first | exact a.elim | trivial | exact ⟨a.1, trivial⟩
      exact (p₁.cost (R e _) (demand_reading _ _) n).trans ((pace_of hb).cost (R e _) (demand_reading _ _) n).symm
    have low : ∀ {u y : List Bool} {D' : DecisionMap} {r : List Bool}, demands [lx] (trio d e s₁ s₂) D u = .ok y D' r →
        FieldsEnv.Done (demands [l₁, lx] (trio d e s₁ s₂)) D' :=
          (cost_le (R e [lx]) (R e [l₁, lx]) (two_of hT) (b₁ _ (by simp)) (b₁ _ (by simp))
      fun _ _ _ => done_sub (by simp)).2 p
    obtain ⟨u', b, G, hG⟩ := (b₁ [lx] (by simp)).run (R e [lx])
    obtain ⟨q, hq⟩ := done_sub (t := [l₁]) (by simp) (low hG)
    have DG : Ext D G := (demands_ends _ _ hG).ext
    have hi₀ : D.lookup i = none := (rd.step hD).1
    -- But the piece waits for a choice at `D`, and this is one of `x`.
    have env : ¬ OfEnv d i := fun hie => by
      have := rd.later hD DF (fF i hie)
      rw [(demand_ends _ _ hu).settled F (Ext.refl F) []] at this
      cases this
    have open_ : G.lookup i = none := by
      change (readX d D u').bind _ = _ at hG
      cases hx : readX d D u' with
      | need j => rw [hx] at hG; cases hG
      | bad => rw [hx] at hG; cases hG
      | ok b' G' r =>
        rw [hx] at hG
        cases hG
        obtain ⟨m, rfl, _, hR⟩ := env_adds hT hx
        exact (LookOn.outside (R := fun j => j = i) (fun x hx (e : x.1 = i) => env (e ▸ hR x hx)) i rfl).trans hi₀
    have := rd.later hD DG open_
    have hq := hq []
    change (readY d e s₁ G []).bind _ = _ at hq
    rw [show readY d e s₁ G [] = _ from this] at hq
    cases hq
  -- So the rest of its two runs costs as much as that with `x` between them.
  have q₁ : C e [l₁, l₂] D = C e [l₁, lx, l₂] D := by
    refine Nat.le_antisymm (cost_le (R e _) (R e _) (two_of hT) (b₁ _ (by simp)) (b₁ _ (by simp))
      fun _ _ _ => done_sub (by simp)).1 (cost_le (R e _) (R e _) (two_of hT) (b₁ _ (by simp)) (b₁ _ (by simp))
      fun D' hT' hE' hd => ?_).1
    obtain ⟨z, hz⟩ := hd
    obtain ⟨v₁, h₁⟩ := settled_of_ok (hz []) l₁ (by simp)
    obtain ⟨v₂, h₂⟩ := settled_of_ok (hz []) l₂ (by simp)
    obtain ⟨v, hv⟩ := asked D' hT' hE' ⟨v₁, fun ks => h₁ D' (Ext.refl D') ks⟩
    refine FieldsEnv.demands_known fun l hl => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨v₁, h₁⟩
    · exact ⟨v, fun E hE ks => hv.mono hE ks⟩
    · exact ⟨v₂, h₂⟩
  -- And this is `x` with a run, from the start.
  have q₂ : C e [l₁, lx, l₂] D = C e [lx, l₂] [] := by
    refine (pace_of (N := fun _ _ => True) (Q := fun _ _ _ _ => True) fun ks => ?_).cost (R e _) (R e _) n
    rw [show ([l₁, lx, l₂] : List (Leaf Trio)) = [l₁, lx] ++ [l₂] from rfl, demands_append]
    refine Like.bind (f' := fun v D ks => ((readY d e s₂ D ks).bind fun v D ks => .ok [v] D ks).bind fun vs D ks =>
      .ok (v :: vs) D ks) (hb ks) ?_
    rintro vs D' b D'' r ⟨y', rfl, T, T', k, k', u, u'⟩
    have a := (known_runs (e := e) ap.env₂ P T T' k k' u u').one (.snd .bit) r
    change Like _ _ (readY d e s₂ D' r) (readY d e s₂ D'' r) at a
    show Like _ _ (((readY d e s₂ D' r).bind _).bind _) _
    cases h₁ : readY d e s₂ D' r <;> cases h₂ : readY d e s₂ D'' r <;> rw [h₁, h₂] at a <;>
      first | exact a.elim | trivial | exact ⟨a.1, trivial⟩
  have q₃ : C e [lx, l₂] [] = C e [l₂, lx] [] :=
    cost_again _ (by simp) (by simp) (two_of two_nil) (b₂ _ (by simp)) (b₂ _ (by simp))
  have q₄ : C e [l₂, lx] [] = C e' [l₂, lx] [] := by
    have p₁ : Pace (demands [l₁, lx] (trio d e s₁ s₂)) (demands [l₂, lx] (trio d e s₁ s₂)) [] [] :=
      pace_of (h.one [.snd .bit, .fst .bit])
    have p₂ : Pace (demands [l₁, lx] (trio d e' s₁ s₂)) (demands [l₂, lx] (trio d e' s₁ s₂)) [] [] :=
      pace_of (h.one' [.snd .bit, .fst .bit])
    exact (p₁.symm.trans ((pace_of h.yx).trans p₂)).cost (R e _) (R e' _) n
  -- The second piece has only its second run before it.
  have q₅ : C e [l₁, l₂] D = C e' [l₂] [] := by
    refine (pace_of (N := fun _ _ => True) (Q := fun _ _ _ _ => True) fun ks => ?_).cost (R e _) (R e' _) n
    have a := h.yy (w ++ ks)
    have ea : demands [l₁, l₂] (trio d e s₁ s₂) [] (w ++ ks) = demands [l₁, l₂] (trio d e s₁ s₂) D ks := by
      show (readY d e s₁ [] (w ++ ks)).bind _ = (readY d e s₁ D ks).bind _
      rw [hw]
    have eb : demands [l₁, l₂] (trio d e' s₁ s₂) [] (w ++ ks) =
        ((readY d e' s₂ E ks).bind fun v D ks => .ok [v] D ks).bind fun vs D ks => .ok (y :: vs) D ks := by
      show (readY d e' s₁ [] (w ++ ks)).bind _ = _
      rw [hwE]
      rfl
    have c := (both_same (e := e') (s := s₂) (P := P') (P' := P') (fun _ _ => rfl) hET
      fun i hi => hi.elim (fE i) (rE i)).one (.snd .bit) ks
    change Like _ _ (readY d e' s₂ E ks) (readY d e' s₂ [] ks) at c
    rw [ea, eb] at a
    show Like _ _ _ ((readY d e' s₂ [] ks).bind _)
    cases h₁ : demands [l₁, l₂] (trio d e s₁ s₂) D ks <;> cases h₂ : readY d e' s₂ E ks <;>
      cases h₃ : readY d e' s₂ [] ks <;> rw [h₁, h₂] at a <;> rw [h₂, h₃] at c <;>
      first | exact a.elim | exact c.elim | trivial | exact ⟨a.1.trans c.1, trivial⟩
  have low : ∀ {u y : List Bool} {D' : DecisionMap} {r : List Bool}, demands [l₂] (trio d e' s₁ s₂) [] u = .ok y D' r →
      FieldsEnv.Done (demands [l₂, lx] (trio d e' s₁ s₂)) D' :=
        (cost_le (R e' [l₂]) (R e' [l₂, lx]) (two_of two_nil) (b₃ _ (by simp)) (b₃ _ (by simp))
    fun _ _ _ => done_sub (by simp)).2 (q₅.symm.trans (q₁.trans (q₂.trans (q₃.trans q₄))))
  -- So wherever its run has ended, `x` would be known.
  have a₁ := h.one' [.snd .bit] w
  change LikeLog _ _ ((readY d e' s₁ [] w).bind _) (demands [l₂] (trio d e' s₁ s₂) [] w) at a₁
  rw [hE] at a₁
  cases h₂ : demands [l₂] (trio d e' s₁ s₂) [] w with
  | need j => rw [h₂] at a₁; exact a₁.elim
  | bad => rw [h₂] at a₁; exact a₁.elim
  | ok vs E₂ r =>
    rw [h₂] at a₁
    cases a₁.1
    obtain ⟨z, hz⟩ := done_sub (t := [lx]) (by simp) (low h₂)
    have a₂ := h.one' [.snd .bit, .fst .bit] w
    change LikeLog _ _ ((readY d e' s₁ [] w).bind _) (demands ([l₂] ++ [lx]) (trio d e' s₁ s₂) [] w) at a₂
    rw [demands_append, h₂, hE] at a₂
    change LikeLog _ _ (((readX d E []).bind _).bind _) ((demands [lx] (trio d e' s₁ s₂) E₂ []).bind _) at a₂
    rw [hz] at a₂
    cases h₃ : readX d E [] with
    | need j => rw [h₃] at a₂; exact a₂.elim
    | bad => rw [h₃] at a₂; exact a₂.elim
    | ok v E₃ r =>
      obtain ⟨rfl, rfl⟩ := (demand_traced _ _).still h₃
      exact hx v (.of_ok h₃)

end Early

end Cleap.Trace.Obs.Reruns
