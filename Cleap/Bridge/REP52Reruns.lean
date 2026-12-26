import Cleap.Bridge.REP52Early

/-!
# Cleap.Bridge.REP52Reruns: what the two tests say of all others (step REP52)

doc/TASK-LEAN-AFTER-726.md; doc/DESIGN.md D24, D33, Q22. Two pieces pass the test `(y, x)` and the test with two runs.

* **`ends`**: they end their runs at the same time, with the same result, and both have asked for `x` or neither has.
* `Tests.y`: so they pass the test that asks for the result alone.
* **`Tests.xy`**: and the one that asks for `x` first. If a run asks for `x` at all, then there is one that finds each
  value `x` can have (`asked_value`), and its second run is a run with that value known. If no run asks for `x`, then to
  know it changes nothing (`carry`).
-/

namespace Cleap.Trace.Obs.Reruns

open KicsLean
open FieldsEnv Uses
open PairEnv (Two beside_refl demand_traced demands_traced)

section Laws

variable {β : Type} {o : DecisionMap → List Bool → Walk β} {P P' P'' : ID → Option Nat}

/-- **A run in a map that knows more, but nothing that the run asks for, is the same run.** -/
theorem carry (ho : Reading o) {y : β} {D' : DecisionMap} : ∀ {w : List Bool} {D M : DecisionMap},
    (∀ {D D' ks r y}, o D ks = .ok y D' r → Ends o D ks y D' r) → (∀ ks, o D ks ≠ .bad) →
        o D w = .ok y D' [] → Ext D M →
    (∀ i, D.lookup i = none → D'.lookup i ≠ none → M.lookup i = none) →
    ∃ n, D' = n ++ D ∧ (∀ ks, o M (w ++ ks) = .ok y (n ++ M) ks) ∧
        ∀ r u i, w = r ++ u → o D r = .need i → o M r = .need i
  | [], D, M, _, _, h, hM, _ => by
    have h₀ := ho.done h (Ext.refl D)
    rw [h₀] at h
    cases h
    refine ⟨[], rfl, ho.done (h₀ []) hM, fun r u i hr hi => ?_⟩
    cases (List.append_eq_nil_iff.mp hr.symm).1
    rw [h₀] at hi
    cases hi
  | k :: w, D, M, he, hb, h, hM, hd => by
    cases h₀ : o D [] with
    | bad => exact (hb _ h₀).elim
    | ok z D₁ r => rw [ho.done h₀ (Ext.refl D)] at h; cases h
    | need j =>
      obtain ⟨hj, hs⟩ := ho.step h₀
      rw [hs] at h
      have hjM := hd j hj fun hn => nomatch hn.symm.trans ((he h).ext j _ (Grows.lookup_cons_self ..))
      have hM₀ := ho.later h₀ hM hjM
      obtain ⟨_, hsM⟩ := ho.step hM₀
      obtain ⟨n, hn, hr, hi⟩ := carry ho (M := (j, dec k) :: M) he (fun ks => by rw [← hs]; exact hb _) h
        (fun i d hi => by
          by_cases e : i = j
          · subst e
            rw [Grows.lookup_cons_self] at hi ⊢
            exact hi
          · rw [Grows.lookup_cons_ne e] at hi ⊢
            exact hM i d hi) fun i hi hi' => by
          by_cases e : i = j
          · subst e
            rw [Grows.lookup_cons_self] at hi
            cases hi
          · rw [Grows.lookup_cons_ne e] at hi ⊢
            exact hd i hi hi'
      refine ⟨n ++ [(j, dec k)], by rw [hn, List.append_assoc]; rfl, fun ks => ?_, fun r u i hr hi' => ?_⟩
      · rw [List.append_assoc]
        exact (hsM k (w ++ ks)).trans (hr ks)
      · cases r with
        | nil => rw [h₀] at hi'; cases hi'; exact hM₀
        | cons k' r =>
          cases hr
          rw [hsM]
          exact hi r u i rfl ((hs _ _).symm.trans hi')

theorem like_trans {α γ : Type} {v : Walk α} {w : Walk β} {z : Walk γ} {Q : α → DecisionMap → β → DecisionMap → Prop}
    {Q' : β → DecisionMap → γ → DecisionMap → Prop} {R : α → DecisionMap → γ → DecisionMap → Prop}
    (h : Like (fun i j => P i = P' j) Q v w) (h' : Like (fun i j => P' i = P'' j) Q' w z)
    (hR : ∀ {x D y E z F}, Q x D y E → Q' y E z F → R x D z F) : Like (fun i j => P i = P'' j) R v z := by
  cases v <;> cases w <;> cases z <;>
    first | exact h.elim | exact h'.elim | exact Eq.trans h h' | exact ⟨h.1.trans h'.1, hR h.2 h'.2⟩

/-- Logs and results that agree one after the other. -/
theorem log_trans {v w z : Walk β} (h : LikeLog P P' v w) (h' : LikeLog P' P'' w z) : LikeLog P P'' v z :=
  like_trans h h' fun h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem log_symm {v w : Walk β} (h : LikeLog P P' v w) : LikeLog P' P w v :=
  (like_flip h).imp fun _ _ _ _ h => ⟨h.1.symm, h.2.symm⟩

theorem nil_ext {M : DecisionMap} : Ext [] M := fun _ _ h => nomatch h

theorem lookup_append {D E : DecisionMap} {i : ID} (h : D.lookup i = none) :
    (D ++ E : DecisionMap).lookup i = E.lookup i := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    by_cases hi : i = e.1
    · subst hi
      exact nomatch (Grows.lookup_cons_self ..).symm.trans h
    · exact (Grows.lookup_cons_ne hi _ _).trans (ih ((Grows.lookup_cons_ne hi _ _).symm.trans h))

theorem ext_append (D E : DecisionMap) : Ext D (D ++ E) := by
  induction D with
  | nil => exact fun _ _ h => nomatch h
  | cons e D ih =>
    intro i k h
    by_cases hi : i = e.1
    · subst hi
      exact (Grows.lookup_cons_self ..).trans ((Grows.lookup_cons_self ..).symm.trans h)
    · exact (Grows.lookup_cons_ne hi _ _).trans (ih i k ((Grows.lookup_cons_ne hi _ _).symm.trans h))

end Laws

section Ends

variable {d : Tm [] .bit} {e e' : Tm [.shared .bit] .bit} {s₁ s₂ : Supply} {P P' : ID → Option Nat}

theorem used {s : Supply} {D E : DecisionMap} {ks r : List Bool} {y : Bool} (h : readY d e s D ks = .ok y E r) :
    ∃ u, ks = u ++ r ∧ ∀ more, readY d e s D (u ++ more) = .ok y E more := (demand_ends _ _ h).used

theorem run_far' {s : Supply} {D D' : DecisionMap} (hD : TwoMap D) {ks r : List Bool} {y : Bool}
    (h : readY d e s D ks = .ok y D' r) : TwoMap D' := by
  obtain ⟨n, rfl, hn, _⟩ := run_adds hD h
  exact two_append hn hD

/-- `x` is known, or it waits. -/
theorem known_or {D : DecisionMap} (hD : TwoMap D) : (∃ v, Known d v D) ∨ ∃ i, readX d D [] = .need i := by
  cases h : readX d D [] with
  | need i => exact .inr ⟨i, rfl⟩
  | bad => exact ((copy_local d 0 [] hD (fun _ _ => rfl) .bit D D (beside_refl ..) []).left h).elim
  | ok v D' r =>
    obtain ⟨rfl, rfl⟩ := (demand_traced _ _).still h
    exact .inl ⟨v, .of_ok h⟩

theorem not_known {D : DecisionMap} {i : ID} (h : readX d D [] = .need i) (v : Bool) : ¬ Known d v D := fun hv => by
  rw [hv] at h; cases h

/-- **Two pieces that pass both tests end their runs at the same time**, with the same result and the same events. Both
have asked for `x`, or neither has. -/
theorem ends (h : Tests d e e' s₁ s₂ P P') {w : List Bool} {y : Bool} {D : DecisionMap}
    (hD : readY d e s₁ [] w = .ok y D []) : ∃ E, readY d e' s₁ [] w = .ok y E [] ∧
      D.map (decisionView P) = E.map (decisionView P') ∧
          ((∃ v, Known d v D ∧ Known d v E) ∨ (Fresh d D ∧ Fresh d E)) := by
  have ap := h.apart
  have TD := (run_far ap two_nil hD fun _ _ => rfl).1
  have a := h.yx w
  change LikeLog _ _ ((readY d e s₁ [] w).bind _) ((readY d e' s₁ [] w).bind _) at a
  rw [hD] at a
  change LikeLog _ _ (((readX d D []).bind _).bind _) _ at a
  cases h₂ : readY d e' s₁ [] w with
  | bad => exact (run_not_bad s₁ two_nil w h₂).elim
  | need j =>
    rcases known_or (d := d) TD with ⟨v, hv⟩ | ⟨i, hi⟩
    · rw [h₂, hv] at a
      exact a.elim
    · exact (early h.symm hD (not_known hi) h₂).elim
  | ok y' E r =>
    have TE := (run_far ap two_nil h₂ fun _ _ => rfl).1
    obtain ⟨u, hu, hm⟩ := used h₂
    cases r with
    | cons k r =>
      -- The second piece would have ended before the first.
      exfalso
      have hE := hm []
      rw [List.append_nil] at hE
      have hn : ∃ i, readY d e s₁ [] u = .need i := by
        cases h₁ : readY d e s₁ [] u with
        | need i => exact ⟨i, rfl⟩
        | bad => exact (run_not_bad s₁ two_nil u h₁).elim
        | ok z F t =>
          obtain ⟨u', hu', hm'⟩ := used h₁
          have := hm' (t ++ k :: r)
          rw [← List.append_assoc, ← hu', ← hu, hD] at this
          have := congrArg (fun | .ok _ _ r => r.length | _ => 0) this
          simp at this
      obtain ⟨i, hn⟩ := hn
      rcases known_or (d := d) TE with ⟨v, hv⟩ | ⟨j, hj⟩
      · have b := h.yx u
        change LikeLog _ _ ((readY d e s₁ [] u).bind _) ((readY d e' s₁ [] u).bind _) at b
        rw [hn, hE] at b
        change LikeLog _ _ _ (((readX d E []).bind _).bind _) at b
        rw [hv] at b
        exact b.elim
      · exact early h hE (not_known hj) hn
    | nil =>
      rw [h₂] at a
      change LikeLog _ _ _ (((readX d E []).bind _).bind _) at a
      rcases known_or (d := d) TD with ⟨v, hv⟩ | ⟨i, hi⟩ <;> rcases known_or (d := d) TE with ⟨v', hv'⟩ | ⟨j, hj⟩
      · rw [hv, hv'] at a
        obtain ⟨_, hvs, hl⟩ := a
        cases hvs
        exact ⟨E, rfl, hl, .inl ⟨v, hv, hv'⟩⟩
      · rw [hv, hj] at a; exact a.elim
      · rw [hi, hv'] at a; exact a.elim
      · have fD : Fresh d D := (touch ap.env₁ TD hD).elim (fun ⟨v, hv⟩ => (not_known hi v hv).elim) id
        have fE : Fresh d E := (touch ap.env₁ TE h₂).elim (fun ⟨v, hv⟩ => (not_known hj v hv).elim) id
        -- Let `x` end, which decides the same after both.
        obtain ⟨n, hn⟩ := bound (envOf d) [] (fun g ks => (((copy_local d 0 [] two_nil fun _ _ => rfl)).demands g
          (beside_refl ..) ks).left) [[.bit]]
        obtain ⟨q, vs, F, hq⟩ := (hn [.bit] (by simp) n (Nat.le_refl n)).run (demands_reading _ _)
        change (readX d [] q).bind _ = _ at hq
        cases hx : readX d [] q with
        | need i => rw [hx] at hq; cases hq
        | bad => rw [hx] at hq; cases hq
        | ok v F' r =>
          rw [hx] at hq
          cases hq
          have b := h.yx (w ++ q)
          have c := fresh_like TD fD q
          have c' := fresh_like TE fE q
          obtain ⟨u₁, hu₁, m₁⟩ := used hD
          rw [List.append_nil] at hu₁ hu
          subst hu₁
          subst hu
          change LikeLog _ _ ((readY d e s₁ [] _).bind _) ((readY d e' s₁ [] _).bind _) at b
          rw [m₁, hm] at b
          change LikeLog _ _ (((readX d D q).bind _).bind _) (((readX d E q).bind _).bind _) at b
          rw [hx] at c c'
          cases h₃ : readX d D q with
          | need i => rw [h₃] at c; exact c.elim
          | bad => rw [h₃] at c; exact c.elim
          | ok v₁ D₁ r₁ =>
            cases h₄ : readX d E q with
            | need i => rw [h₄] at c'; exact c'.elim
            | bad => rw [h₄] at c'; exact c'.elim
            | ok v₂ E₁ r₂ =>
              rw [h₃] at c b
              rw [h₄] at c' b
              obtain ⟨_, _, l, rfl, hl, _⟩ := c
              obtain ⟨_, _, l', rfl, hl', _⟩ := c'
              rw [List.append_nil] at hl hl'
              subst hl
              subst hl'
              obtain ⟨_, hvs, hlog⟩ := b
              cases hvs
              rw [List.map_append, List.map_append] at hlog
              exact ⟨E, rfl, (List.append_inj hlog (by rw [List.length_map, List.length_map])).2, .inr ⟨fD, fE⟩⟩

/-- **The test of the result alone.** -/
theorem Tests.y (h : Tests d e e' s₁ s₂ P P') (ks : List Bool) :
    LikeLog P P' (readY d e s₁ [] ks) (readY d e' s₁ [] ks) := by
  have go : ∀ {e e' : Tm [.shared .bit] .bit} {P P' : ID → Option Nat}, Tests d e e' s₁ s₂ P P' → ∀ {y D r},
      readY d e s₁ [] ks = .ok y D r → ∃ E, readY d e' s₁ [] ks = .ok y E r ∧
        D.map (decisionView P) = E.map (decisionView P') := by
    intro e e' P P' h y D r hr
    obtain ⟨u, rfl, hm⟩ := used hr
    have hm := hm []
    rw [List.append_nil] at hm
    obtain ⟨E, hE, hl, _⟩ := ends h hm
    obtain ⟨u', hu', hm'⟩ := used hE
    rw [List.append_nil] at hu'
    subst hu'
    exact ⟨E, hm' r, hl⟩
  cases hr : readY d e s₁ [] ks with
  | bad => exact (run_not_bad s₁ two_nil ks hr).elim
  | ok y D r =>
    obtain ⟨E, hE, hl⟩ := go h hr
    rw [hE]
    exact ⟨rfl, rfl, hl⟩
  | need i =>
    cases hr' : readY d e' s₁ [] ks with
    | bad => exact (run_not_bad s₁ two_nil ks hr').elim
    | ok y D r =>
      obtain ⟨E, hE, _⟩ := go h.symm hr'
      rw [hr] at hE
      cases hE
    | need j =>
      have a := h.yx ks
      change LikeLog _ _ ((readY d e s₁ [] ks).bind _) ((readY d e' s₁ [] ks).bind _) at a
      rw [hr, hr'] at a
      exact a

/-- From every map some run ends. -/
theorem complete (s : Supply) {M : DecisionMap} (hM : TwoMap M) : ∃ u y M', readY d e s M u = .ok y M' [] := by
  obtain ⟨n, hn⟩ := demands_within [l₁] (trio d e s s) (trio_not_bad hM _)
  obtain ⟨u, vs, M', h⟩ := hn.run (demands_reading _ _)
  change (readY d e s M u).bind _ = _ at h
  cases h' : readY d e s M u with
  | need i => rw [h'] at h; cases h
  | bad => rw [h'] at h; cases h
  | ok y M₁ r => rw [h'] at h; cases h; exact ⟨u, y, _, h'⟩

/-- **If some run asks for `x`, then one finds each value that `x` can have.** -/
theorem asked_value (ap : Apart d s₁ s₂) {w q r : List Bool} {y v v₀ : Bool} {D F : DecisionMap}
    (hD : readY d e s₁ [] w = .ok y D []) (hv : Known d v₀ D) (hF : readX d [] q = .ok v F r) :
    ∃ w' y' D', readY d e s₁ [] w' = .ok y' D' [] ∧ Known d v D' := by
  have rd := demand_reading .bit (runOf d e s₁)
  obtain ⟨F', hF', TF, RF⟩ := env_adds two_nil hF
  rw [List.append_nil] at hF'
  subst hF'
  have TD := (run_far ap two_nil hD fun _ _ => rfl).1
  -- Run the piece in a map that has this value, and otherwise the decisions of the given run.
  have TM : TwoMap (F ++ D) := two_append TF TD
  obtain ⟨u, y', M', hu⟩ := complete (d := d) (e := e) s₁ TM
  have MM' := (demand_ends _ _ hu).ext
  have TM' := (run_far' TM hu)
  obtain ⟨w', D', hD', hw'⟩ := (demand_traced .bit (runOf d e s₁))
    |>.follow (two_of TM') nil_ext
    (run_not_bad s₁ two_nil) ((demand_ends _ _ hu).settled M' (Ext.refl M') [])
  have hw' : readY d e s₁ [] w' = .ok y' D' [] := by have := hw' []; rwa [List.append_nil] at this
  have kF : Known d v M' := (Known.of_ok hF).mono ((ext_append F D).trans MM')
  have same : ∀ {v'}, Known d v' D' → Known d v D' := fun {v'} h' => by
    have := (h'.mono hD') []
    rw [kF []] at this
    cases this
    exact h'
  refine ⟨w', y', D', hw', ?_⟩
  rcases touch ap.env₁ (run_far ap two_nil hw' fun _ _ => rfl).1 hw' with ⟨v', h'⟩ | fD'
  · exact same h'
  · -- It has asked for nothing of `x`, so it is the given run.
    have := compat rd (fun h => demand_ends _ _ h) (run_not_bad s₁ two_nil) hw' hD fun i k k' h h' => by
      have hi : F.lookup i = none := by
        have := LookOn.outside (R := fun j => j = i) (D := []) (l := F) (fun x hx (e : x.1 = i) => by
          have := fD' i (e ▸ RF x hx)
          rw [h] at this
          cases this) i rfl
        rwa [List.append_nil] at this
      have h₁ := hD' i _ h
      have h₂ := MM' i _ ((lookup_append hi).trans h')
      exact PairEnv.dec_inj (Option.some.inj (h₁.symm.trans h₂))
    exact same (this ▸ hv)

/-- **The test that asks for `x` first.** -/
theorem Tests.xy (h : Tests d e e' s₁ s₂ P P') (hP : ∀ i, OfEnv d i → P i = P' i) (ks : List Bool) :
    LikeLog P P' (demands [lx, l₁] (trio d e s₁ s₂) [] ks) (demands [lx, l₁] (trio d e' s₁ s₂) [] ks) := by
  have ap := h.apart
  show LikeLog _ _ ((readX d [] ks).bind _) ((readX d [] ks).bind _)
  cases hF : readX d [] ks with
  | bad => exact ((copy_local d 0 [] two_nil (fun _ _ => rfl) .bit [] [] (beside_refl ..) ks).left hF).elim
  | need i =>
    have := copy_local d 0 [] two_nil (fun _ _ => rfl) .bit [] [] (beside_refl ..) ks
    change Like _ _ (readX d [] ks) (readX d [] ks) at this
    rw [hF] at this
    exact hP i this.2
  | ok v F r =>
    obtain ⟨TF, uF⟩ := env_far ap two_nil hF fun _ _ => rfl
    obtain ⟨F', hF', _, RF⟩ := env_adds two_nil hF
    rw [List.append_nil] at hF'
    subst hF'
    have lF : F.map (decisionView P) = F.map (decisionView P') := List.map_congr_left fun x hx => by
      show (_, _) = (_, _)
      rw [hP _ (RF x hx)]
    -- It is enough to compare the runs from `F` on, of the first piece run or of the second.
    have wrap : ∀ {s}, LikeLog P P' (readY d e s F r) (readY d e' s F r) →
        LikeLog P P' (((readY d e s F r).bind fun v D ks => .ok [v] D ks).bind fun vs D ks => .ok (v :: vs) D ks)
          (((readY d e' s F r).bind fun v D ks => .ok [v] D ks).bind fun vs D ks => .ok (v :: vs) D ks) :=
            fun {s} h => by
      cases h₁ : readY d e s F r <;> cases h₂ : readY d e' s F r <;> rw [h₁, h₂] at h <;>
        first | exact h.elim | exact h | skip
      obtain ⟨rfl, rfl, hl⟩ := h
      exact ⟨rfl, rfl, hl⟩
    -- If some run asks for `x`, the second run after it tells.
    have asked : ∀ {w y v₀ D}, readY d e s₁ [] w = .ok y D [] → Known d v₀ D →
        LikeLog P P' (demands [lx, l₁] (trio d e s₁ s₂) [] ks) (demands [lx, l₁] (trio d e' s₁ s₂) [] ks) := by
      intro w y v₀ D hD hv
      obtain ⟨w', y', D', hw', hv'⟩ := asked_value ap hD hv hF
      obtain ⟨E', hE', hl, hs⟩ := ends h hw'
      have kE : Known d v E' := by
        rcases hs with ⟨v', h₁, h₂⟩ | ⟨h₁, h₂⟩
        · have := h₁ []
          rw [hv' []] at this
          cases this
          exact h₂
        · -- Then `x` never waits, and is known from the start.
          have k₀ : Known d v [] := (Known.look two_nil (fun i hi => (h₁ i hi).symm) hv')
          exact k₀.mono fun _ _ h => nomatch h
      obtain ⟨TD, uD⟩ := run_far ap two_nil hw' fun _ _ => rfl
      obtain ⟨TE, uE⟩ := run_far ap two_nil hE' fun _ _ => rfl
      have a₁ := (known_runs (e := e) ap.env₂ P TF TD (.of_ok hF) hv' uF uD).one (.snd .bit) r
      have a₂ := (known_runs (e := e') ap.env₂ P' TE TF kE (.of_ok hF) uE uF).one (.snd .bit) r
      have a₃ := h.yy (w' ++ r)
      obtain ⟨u₁, hu₁, m₁⟩ := used hw'
      obtain ⟨u₂, hu₂, m₂⟩ := used hE'
      rw [List.append_nil] at hu₁ hu₂
      subst hu₁
      subst hu₂
      change LikeLog _ _ ((readY d e s₁ [] _).bind _) ((readY d e' s₁ [] _).bind _) at a₃
      rw [m₁, m₂] at a₃
      change LikeLog _ _ (((readY d e s₂ D' r).bind _).bind _) (((readY d e' s₂ E' r).bind _).bind _) at a₃
      change Like _ _ (readY d e s₂ F r) (readY d e s₂ D' r) at a₁
      change Like _ _ (readY d e' s₂ E' r) (readY d e' s₂ F r) at a₂
      have second : LikeLog P P' (readY d e s₂ F r) (readY d e' s₂ F r) := by
        cases h₁ : readY d e s₂ F r <;> cases h₂ : readY d e s₂ D' r <;> cases h₃ : readY d e' s₂ E' r <;>
          cases h₄ : readY d e' s₂ F r <;> rw [h₁, h₂] at a₁ <;> rw [h₂, h₃] at a₃ <;> rw [h₃, h₄] at a₂ <;>
          first | exact a₁.elim | exact a₂.elim | exact a₃.elim | exact Eq.trans a₁ (Eq.trans a₃ a₂) | skip
        obtain ⟨rfl, rfl, ⟨n₁, n₁', rfl, rfl, e₁⟩, _⟩ := a₁
        obtain ⟨rfl, rfl, ⟨n₂, n₂', rfl, rfl, e₂⟩, _⟩ := a₂
        obtain ⟨rfl, hvs, e₃⟩ := a₃
        cases hvs
        rw [List.map_append, List.map_append, hl] at e₃
        refine ⟨rfl, rfl, ?_⟩
        rw [List.map_append, List.map_append, lF, e₁, List.append_cancel_right e₃, e₂]
      have b : LikeLog P P' (demands [lx, l₂] (trio d e s₁ s₂) [] ks) (demands [lx, l₂] (trio d e' s₁ s₂) [] ks) := by
        show LikeLog _ _ ((readX d [] ks).bind _) ((readX d [] ks).bind _)
        rw [hF]
        exact wrap second
      have c₁ : LikeLog P P (demands [lx, l₁] (trio d e s₁ s₂) [] ks) (demands [lx, l₂] (trio d e s₁ s₂) [] ks) :=
        h.one [.fst .bit, .snd .bit] ks
      have c₂ : LikeLog P' P' (demands [lx, l₁] (trio d e' s₁ s₂) [] ks) (demands [lx, l₂] (trio d e' s₁ s₂) [] ks) :=
        h.one' [.fst .bit, .snd .bit] ks
      exact log_trans (log_trans c₁ b) (log_symm c₂)
    have asked := fun {w y v₀ D} (hD : readY d e s₁ [] w = .ok y D []) (hv : Known d v₀ D) => by
      have := asked hD hv
      change LikeLog _ _ ((readX d [] ks).bind _) ((readX d [] ks).bind _) at this
      rw [hF] at this
      exact this
    -- Otherwise to know `x` changes nothing.
    have step : ∀ {e} {w y D}, readY d e s₁ [] w = .ok y D [] → Fresh d D →
        (∀ ks, readY d e s₁ F (w ++ ks) = .ok y (D ++ F) ks) ∧
        ∀ r u i, w = r ++ u → readY d e s₁ [] r = .need i → readY d e s₁ F r = .need i := by
      intro e w y D hD fD
      obtain ⟨n, hn, h₁, h₂⟩ := carry (demand_reading .bit (runOf d e s₁)) (fun h => demand_ends _ _ h)
        (run_not_bad s₁ two_nil) hD (M := F) (fun _ _ h => nomatch h) fun i _ hi => by
          have := LookOn.outside (R := fun j => j = i) (D := []) (l := F) (fun x hx (e : x.1 = i) =>
            hi (fD i (e ▸ RF x hx))) i rfl
          rwa [List.append_nil] at this
      rw [List.append_nil] at hn
      subst hn
      exact ⟨h₁, h₂⟩
    cases hr : readY d e s₁ [] r with
    | bad => exact (run_not_bad s₁ two_nil r hr).elim
    | ok y D r' =>
      obtain ⟨u, rfl, hm⟩ := used hr
      have hm := hm []
      rw [List.append_nil] at hm
      obtain ⟨E, hE, hl, ⟨v₀, hv, _⟩ | ⟨fD, fE⟩⟩ := ends h hm
      · exact asked hm hv
      · refine wrap ?_
        rw [(step hm fD).1, (step hE fE).1]
        refine ⟨rfl, rfl, ?_⟩
        rw [List.map_append, List.map_append, hl, lF]
    | need i =>
      obtain ⟨M, _, _, TM, hM⟩ := mid (demand_reading .bit (runOf d e s₁)) (run_not_bad s₁ two_nil) two_nil hr
      obtain ⟨u, y, D, hu⟩ := complete (d := d) (e := e) s₁ TM
      have hD : readY d e s₁ [] (r ++ u) = .ok y D [] := (hM u).trans hu
      obtain ⟨E, hE, hl, ⟨v₀, hv, _⟩ | ⟨fD, fE⟩⟩ := ends h hD
      · exact asked hD hv
      · refine wrap ?_
        have a := h.y r
        rw [hr] at a
        cases hr' : readY d e' s₁ [] r with
        | bad => rw [hr'] at a; exact a.elim
        | ok _ _ _ => rw [hr'] at a; exact a.elim
        | need j =>
          rw [hr'] at a
          rw [(step hD fD).2 r u i rfl hr, (step hE fE).2 r u j rfl hr']
          exact a

end Ends

end Cleap.Trace.Obs.Reruns
