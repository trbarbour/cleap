import Cleap.Bridge.REP60Envs

/-!
# Cleap.Bridge.REP60Alone: the test of `x` alone follows from four others (step REP60)

doc/TASK-LEAN-AFTER-754.md; doc/DESIGN.md D24, D33, Q22. Two pieces, each with an environment `x` of its own. They agree
in `y`, `(x, y)`, `(y, x)` and in two runs. Then the environments agree by themselves.

* `Others.after`: both runs end together, and `x` is then known in both, with one value, or in neither.
* **`Others.apace`**: suppose that `x` ends with one value in both. Then the run after it goes at one pace, whatever
  time `x` took. If some run asks for `x`, the second run after such a run shows it. If none does, `y` shows it.
* **`Others.late`**: so `x` can't end in one program and go on in the other. By `(x, y)` the rest of `x` and the run
  after it would look like that run alone. So the run would go on, after some tosses, as it began (`no_loop`).
* **`four_tests`**: these four tests decide every client, of either kind. No test of `x` alone is needed.

The two programs have nothing in common here, not even the numbers of their choices.
-/

namespace Cleap.Trace.Obs.Reruns

open KicsLean
open FieldsEnv Uses
open PairEnv (Two beside_refl demand_traced demands_traced)

/-! ## Readings -/

section Readings

variable {β γ : Type} {o : DecisionMap → List Bool → Walk β}

/-- With as many alternatives as it can need, a reading ends. -/
theorem within_ends (ho : Reading o) : ∀ {n : Nat} {D : DecisionMap} {ks : List Bool} {i : ID}, Within o n D →
    n ≤ ks.length → o D ks ≠ .need i
  | 0, D, ks, i, ⟨y, h⟩, _ => by rw [h]; nofun
  | n + 1, D, ks, i, .inl ⟨y, h⟩, _ => by rw [h]; nofun
  | n + 1, D, [], i, .inr _, hl => (Nat.not_succ_le_zero _ hl).elim
  | n + 1, D, k :: ks, i, .inr ⟨j, hj, hw⟩, hl => by
    rw [(ho.step hj).2]
    exact within_ends ho (hw k) (Nat.le_of_succ_le_succ hl)

/-- Each alternative that is used makes one decision. -/
theorem sized (ho : Reading o) : ∀ {w : List Bool} {D D' : DecisionMap} {y : β}, (∀ ks, o D ks ≠ .bad) →
    o D w = .ok y D' [] → D'.length = D.length + w.length
  | [], D, D', y, _, h => by
    have h₀ := ho.done h (Ext.refl D) []
    rw [h] at h₀
    cases h₀
    rfl
  | k :: w, D, D', y, hb, h => by
    cases h₀ : o D [] with
    | bad => exact (hb _ h₀).elim
    | ok z E r => rw [ho.done h₀ (Ext.refl D)] at h; cases h
    | need j =>
      obtain ⟨_, hs⟩ := ho.step h₀
      rw [hs] at h
      rw [sized ho (fun ks => by rw [← hs]; exact hb _) h, List.length_cons, List.length_cons]
      omega

/-- **A reading that goes on, after some alternatives, as it began never ends.** -/
theorem no_loop (ho : Reading o) {D : DecisionMap} {i : ID} {t : List Bool} {n : Nat} (hw : Within o n D) (ht : t ≠ [])
    (h₀ : o D [] = .need i)
    (h : ∀ ks, Like (fun _ _ => True) (fun _ _ _ _ => True) (o D (t ++ ks)) (o D ks)) : False := by
  have go : ∀ m : Nat, ∃ ks j, m ≤ ks.length ∧ o D ks = .need j := by
    intro m
    induction m with
    | zero => exact ⟨[], i, Nat.zero_le _, h₀⟩
    | succ m ih =>
      obtain ⟨ks, j, hl, hj⟩ := ih
      have a := h ks
      rw [hj] at a
      cases hr : o D (t ++ ks) with
      | bad => rw [hr] at a; exact a.elim
      | ok _ _ _ => rw [hr] at a; exact a.elim
      | need j' =>
        refine ⟨t ++ ks, j', ?_, hr⟩
        have := List.length_pos_iff.mpr ht
        rw [List.length_append]
        omega
  obtain ⟨ks, j, hl, hj⟩ := go n
  exact within_ends ho hw hl hj

/-- Two lists with a common end: one of them is longer at the front, or neither is. -/
theorem fronts {α : Type} : ∀ {u u' r r' : List α}, u ++ r = u' ++ r' →
    (∃ t, t ≠ [] ∧ u' = u ++ t) ∨ (∃ t, t ≠ [] ∧ u = u' ++ t) ∨ (u = u' ∧ r = r')
  | [], [], _, _, h => .inr (.inr ⟨rfl, h⟩)
  | [], x :: u', _, _, _ => .inl ⟨x :: u', nofun, rfl⟩
  | x :: u, [], _, _, _ => .inr (.inl ⟨x :: u, nofun, rfl⟩)
  | x :: u, y :: u', r, r', h => by
    obtain ⟨hx, h⟩ := List.cons.inj h
    rcases fronts h with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨e, e'⟩
    · exact .inl ⟨t, ht, by rw [hx, e]; rfl⟩
    · exact .inr (.inl ⟨t, ht, by rw [hx, e]; rfl⟩)
    · exact .inr (.inr ⟨by rw [hx, e], e'⟩)

end Readings

/-! ## One program -/

section Side

variable (d : Tm [] .bit) (e : Tm [.shared .bit] .bit) (s₁ s₂ : Supply) (P : ID → Option Nat)

/-- An environment and two runs of one piece. -/
structure Side : Prop where
  apart : Apart d s₁ s₂
  one : ∀ g ks, LikeLog P P (demands g (Uses.both d e s₁) [] ks) (demands g (Uses.both d e s₂) [] ks)

variable {d e s₁ s₂ P} {v : Bool} {F : DecisionMap} {q : List Bool}

theorem x_not_bad (ks : List Bool) : readX d [] ks ≠ .bad :=
  (copy_local d 0 [] two_nil (fun _ _ => rfl) .bit [] [] (beside_refl ..) ks).left

theorem x_used {D E : DecisionMap} {ks r : List Bool} {v : Bool} (h : readX d D ks = .ok v E r) :
    ∃ u, ks = u ++ r ∧ ∀ more, readX d D (u ++ more) = .ok v E more := (demand_ends _ _ h).used

theorem x_all (h : readX d [] q = .ok v F []) (more : List Bool) : readX d [] (q ++ more) = .ok v F more := by
  obtain ⟨u, hu, hm⟩ := x_used h
  rw [List.append_nil] at hu
  subst hu
  exact hm more
theorem y_all {s : Supply} {y : Bool} {D E : DecisionMap} {w : List Bool} (h : readY d e s D w = .ok y E [])
    (more : List Bool) : readY d e s D (w ++ more) = .ok y E more := by
  obtain ⟨u, hu, hm⟩ := used h
  rw [List.append_nil] at hu
  subst hu
  exact hm more

/-- To ask for `x` and then for the result, once `x` has ended. -/
theorem xy_ok {s : Supply} {ks r : List Bool} (h : readX d [] ks = .ok v F r) (g : List (Leaf (.pair .bit .bit))) :
    demands (.fst .bit :: g) (Uses.both d e s) [] ks =
      (demands g (Uses.both d e s) F r).bind fun vs D ks => .ok (v :: vs) D ks := by
  show (readX d [] ks).bind _ = _
  rw [h]
  rfl

theorem beat {α β γ δ : Type} {N : ID → ID → Prop} {Q : α → DecisionMap → β → DecisionMap → Prop} {r : Walk α}
    {r' : Walk β} (h : Like N Q r r') {f : α → γ} {f' : β → δ} :
    Like (fun _ _ => True) (fun _ _ _ _ => True) (r.bind fun v D ks => .ok (f v) D ks)
      (r'.bind fun v D ks => .ok (f' v) D ks) := by
  cases r <;> cases r' <;> first | exact h.elim | trivial | exact ⟨h.1, trivial⟩
theorem unbeat {α β γ δ : Type} {N : ID → ID → Prop} {Q : γ → DecisionMap → δ → DecisionMap → Prop} {r : Walk α}
    {r' : Walk β} {f : α → γ} {f' : β → δ} (h : Like N Q (r.bind fun v D ks => .ok (f v) D ks)
      (r'.bind fun v D ks => .ok (f' v) D ks)) :
    Like (fun _ _ => True) (fun _ _ _ _ => True) r r' := by
  cases r <;> cases r' <;> first | exact h.elim | trivial | exact ⟨h.1, trivial⟩

/-- **After `x` the two runs are alike.** -/
theorem Side.turn (S : Side d e s₁ s₂ P) (hF : readX d [] q = .ok v F []) :
    Pace (readY d e s₁) (readY d e s₂) F F := fun ks => by
  have a := S.one [.fst .bit, .snd .bit] (q ++ ks)
  rw [xy_ok (x_all hF ks), xy_ok (x_all hF ks)] at a
  exact unbeat (unbeat a)

/-- If no run asks for `x`, to know it changes nothing. -/
theorem idle (hF : readX d [] q = .ok v F [])
    (hn : ∀ {w y D}, readY d e s₁ [] w = .ok y D [] → Fresh d D) : Pace (readY d e s₁) (readY d e s₁) F [] := by
  obtain ⟨F', hF', _, RF⟩ := env_adds two_nil hF
  rw [List.append_nil] at hF'
  subst hF'
  have step : ∀ {w y D}, readY d e s₁ [] w = .ok y D [] → (∀ ks, readY d e s₁ F (w ++ ks) = .ok y (D ++ F) ks) ∧
      ∀ r u i, w = r ++ u → readY d e s₁ [] r = .need i → readY d e s₁ F r = .need i := by
    intro w y D hD
    obtain ⟨n, hn', h₁, h₂⟩ := carry (demand_reading .bit (runOf d e s₁)) (fun h => demand_ends _ _ h)
      (run_not_bad s₁ two_nil) hD (M := F) nil_ext fun i _ hi => by
        have := LookOn.outside (R := fun j => j = i) (D := []) (l := F) (fun x hx (e : x.1 = i) =>
          hi (hn hD i (e ▸ RF x hx))) i rfl
        rwa [List.append_nil] at this
    rw [List.append_nil] at hn'
    subst hn'
    exact ⟨h₁, h₂⟩
  intro ks
  cases hr : readY d e s₁ [] ks with
  | bad => exact (run_not_bad s₁ two_nil ks hr).elim
  | ok y D r =>
    obtain ⟨u, rfl, hm⟩ := used hr
    have hm := hm []
    rw [List.append_nil] at hm
    rw [(step hm).1]
    exact ⟨rfl, trivial⟩
  | need i =>
    obtain ⟨M, _, _, TM, hM⟩ := mid (demand_reading .bit (runOf d e s₁)) (run_not_bad s₁ two_nil) two_nil hr
    obtain ⟨u, y, D, hu⟩ := complete (d := d) (e := e) s₁ TM
    rw [(step ((hM u).trans hu)).2 ks u i rfl hr]
    trivial

end Side

/-! ## Two programs -/

section Alone

variable (d d' : Tm [] .bit) (e e' : Tm [.shared .bit] .bit) (s₁ s₂ s₁' s₂' : Supply) (P P' : ID → Option Nat)

/-- **The four tests without `x` alone**, of two programs that have nothing in common. -/
structure Others : Prop where
  left : Side d e s₁ s₂ P
  right : Side d' e' s₁' s₂' P'
  y : ∀ ks, LikeLog P P' (readY d e s₁ [] ks) (readY d' e' s₁' [] ks)
  xy : ∀ ks, LikeLog P P' (demands [lx, l₁] (trio d e s₁ s₂) [] ks) (demands [lx, l₁] (trio d' e' s₁' s₂') [] ks)
  yx : ∀ ks, LikeLog P P' (demands [l₁, lx] (trio d e s₁ s₂) [] ks) (demands [l₁, lx] (trio d' e' s₁' s₂') [] ks)
  yy : ∀ ks, LikeLog P P' (demands [l₁, l₂] (trio d e s₁ s₂) [] ks) (demands [l₁, l₂] (trio d' e' s₁' s₂') [] ks)

variable {d d' e e' s₁ s₂ s₁' s₂' P P'}

theorem Others.symm (h : Others d d' e e' s₁ s₂ s₁' s₂' P P') : Others d' d e' e s₁' s₂' s₁ s₂ P' P :=
  ⟨h.right, h.left, fun ks => log_symm (h.y ks), fun ks => log_symm (h.xy ks), fun ks => log_symm (h.yx ks),
    fun ks => log_symm (h.yy ks)⟩

/-- **After a run of the piece `x` is known in both programs, with one value, or in neither.** -/
theorem Others.after (h : Others d d' e e' s₁ s₂ s₁' s₂' P P') {w : List Bool} {y : Bool} {D : DecisionMap}
    (hD : readY d e s₁ [] w = .ok y D []) : ∃ E, readY d' e' s₁' [] w = .ok y E [] ∧
      ((∃ v, Known d v D ∧ Known d' v E) ∨ ((∀ v, ¬ Known d v D) ∧ Fresh d D ∧ Fresh d' E)) := by
  have a := h.y w
  rw [hD] at a
  cases hE : readY d' e' s₁' [] w with
  | need i => rw [hE] at a; exact a.elim
  | bad => rw [hE] at a; exact a.elim
  | ok y' E r =>
    rw [hE] at a
    obtain ⟨rfl, rfl, _⟩ := a
    refine ⟨E, rfl, ?_⟩
    have TD := (run_far h.left.apart two_nil hD fun _ _ => rfl).1
    have TE := (run_far h.right.apart two_nil hE fun _ _ => rfl).1
    have b := h.yx w
    change LikeLog _ _ ((readY d e s₁ [] w).bind _) ((readY d' e' s₁' [] w).bind _) at b
    rw [hD, hE] at b
    change LikeLog _ _ (((readX d D []).bind _).bind _) (((readX d' E []).bind _).bind _) at b
    rcases known_or (d := d) TD with ⟨v, hv⟩ | ⟨i, hi⟩ <;> rcases known_or (d := d') TE with ⟨v', hv'⟩ | ⟨j, hj⟩
    · rw [hv, hv'] at b
      obtain ⟨_, hvs, _⟩ := b
      cases hvs
      exact .inl ⟨v, hv, hv'⟩
    · rw [hv, hj] at b; exact b.elim
    · rw [hi, hv'] at b; exact b.elim
    · exact .inr ⟨not_known hi, (touch h.left.apart.env₁ TD hD).elim (fun ⟨v, hv⟩ => (not_known hi v hv).elim) id,
        (touch h.right.apart.env₁ TE hE).elim (fun ⟨v, hv⟩ => (not_known hj v hv).elim) id⟩

/-- A run with `x` known, whatever else is known of `x`. -/
theorem known_pace {s : Supply} (hs : ∀ i, Under s i → ¬ OfEnv d i) {D E : DecisionMap} {v : Bool} (hD : TwoMap D)
    (hE : TwoMap E) (h : Known d v D) (h' : Known d v E) (hl : LookOn (Under s) D []) (hl' : LookOn (Under s) E []) :
    Pace (readY d e s) (readY d e s) D E := fun ks => by
  have a := (known_runs (e := e) hs (fun _ => none) hD hE h h' hl hl').one (.snd .bit) ks
  change Like _ _ (readY d e s D ks) (readY d e s E ks) at a
  cases h₁ : readY d e s D ks <;> cases h₂ : readY d e s E ks <;> rw [h₁, h₂] at a <;>
    first | exact a.elim | trivial | exact ⟨a.1, trivial⟩

/-- **When `x` ends with one value in both programs, the run after it goes at one pace**, though nothing is known yet of
the time that `x` takes. Here some run of the piece asks for `x`: the second run after such a run shows it. -/
theorem Others.apace (h : Others d d' e e' s₁ s₂ s₁' s₂' P P') {q q' : List Bool} {v : Bool} {F G : DecisionMap}
    (hF : readX d [] q = .ok v F []) (hG : readX d' [] q' = .ok v G []) {w : List Bool} {y v₀ : Bool} {D : DecisionMap}
    (hD : readY d e s₁ [] w = .ok y D []) (hv : Known d v₀ D) : Pace (readY d e s₁) (readY d' e' s₁') F G := by
  obtain ⟨w', y', D', hw', hv'⟩ := asked_value h.left.apart hD hv hF
  obtain ⟨E', hE', hs⟩ := h.after hw'
  obtain ⟨TF, uF⟩ := env_far h.left.apart two_nil hF fun _ _ => rfl
  obtain ⟨TG, uG⟩ := env_far h.right.apart two_nil hG fun _ _ => rfl
  obtain ⟨TD, uD⟩ := run_far h.left.apart two_nil hw' fun _ _ => rfl
  obtain ⟨TE, uE⟩ := run_far h.right.apart two_nil hE' fun _ _ => rfl
  have kE : Known d' v E' := by
    rcases hs with ⟨v', h₁, h₂⟩ | ⟨h₁, _⟩
    · have := h₁ []
      rw [hv' []] at this
      cases this
      exact h₂
    · exact (h₁ v hv').elim
  have second : Pace (readY d e s₂) (readY d' e' s₂') D' E' := fun ks => by
    have a := h.yy (w' ++ ks)
    change LikeLog _ _ ((readY d e s₁ [] _).bind _) ((readY d' e' s₁' [] _).bind _) at a
    rw [y_all hw', y_all hE'] at a
    exact unbeat (unbeat a)
  exact (h.left.turn hF).trans <| (known_pace h.left.apart.env₂ TF TD (.of_ok hF) hv' uF uD).trans <| second.trans <|
    (known_pace h.right.apart.env₂ TE TG kE (.of_ok hG) uE uG).trans (h.right.turn hG).symm

/-- The same if no run asks for `x`. -/
theorem Others.apace_idle (h : Others d d' e e' s₁ s₂ s₁' s₂' P P') {q q' : List Bool} {v : Bool} {F G : DecisionMap}
    (hF : readX d [] q = .ok v F []) (hG : readX d' [] q' = .ok v G [])
    (hn : ∀ {w y v D}, readY d e s₁ [] w = .ok y D [] → ¬ Known d v D) : Pace (readY d e s₁) (readY d' e' s₁') F G := by
  have l : Pace (readY d e s₁) (readY d e s₁) F [] := idle hF fun hD => by
    obtain ⟨E, _, ⟨v, hv, _⟩ | ⟨_, hf, _⟩⟩ := h.after hD
    · exact (hn hD hv).elim
    · exact hf
  have r : Pace (readY d' e' s₁') (readY d' e' s₁') G [] := idle hG fun hE => by
    obtain ⟨D, hD, ⟨v, _, hv⟩ | ⟨_, hf, _⟩⟩ := h.symm.after hE
    · exact (hn hD hv).elim
    · exact hf
  exact l.trans (Pace.trans (pace_of h.y) r.symm)

/-- **`x` doesn't go on in one program when it has ended in the other.** Otherwise the run after `x` would go on, in the
second program, after some more tosses as it began in the first, and so never end. -/
theorem Others.late (h : Others d d' e e' s₁ s₂ s₁' s₂' P P') {w : List Bool} {v : Bool} {F : DecisionMap}
    (hF : readX d [] w = .ok v F []) {i : ID} (hi : readX d' [] w = .need i) : False := by
  have rest : ∀ ks, LikeLog P P' (((readY d e s₁ F ks).bind fun v D ks => .ok [v] D ks).bind fun vs D ks =>
      .ok (v :: vs) D ks) (demands [lx, l₁] (trio d' e' s₁' s₂') [] (w ++ ks)) := fun ks => by
    have a := h.xy (w ++ ks)
    change LikeLog _ _ ((readX d [] (w ++ ks)).bind _) _ at a
    rw [x_all hF] at a
    exact a
  obtain ⟨TF, _⟩ := env_far h.left.apart two_nil hF fun _ _ => rfl
  -- In the second program `x` ends after `t`, with the same value.
  obtain ⟨u, y, M, hu⟩ := complete (d := d) (e := e) s₁ TF
  obtain ⟨t, G, ht, hG⟩ : ∃ t G, t ≠ [] ∧ readX d' [] (w ++ t) = .ok v G [] := by
    have a := rest u
    rw [hu] at a
    change LikeLog _ _ _ ((readX d' [] (w ++ u)).bind _) at a
    cases hx : readX d' [] (w ++ u) with
    | need j => rw [hx] at a; exact a.elim
    | bad => rw [hx] at a; exact a.elim
    | ok v' G r =>
      rw [hx] at a
      change LikeLog _ _ _ (((readY d' e' s₁' G r).bind _).bind _) at a
      obtain ⟨q, hq, hm⟩ := x_used hx
      have hv : v' = v := by
        cases hy : readY d' e' s₁' G r with
        | need j => rw [hy] at a; exact a.elim
        | bad => rw [hy] at a; exact a.elim
        | ok y' M' r' => rw [hy] at a; obtain ⟨_, hvs, _⟩ := a; cases hvs; rfl
      subst hv
      rcases fronts hq with ⟨t, ht, rfl⟩ | ⟨t, _, rfl⟩ | ⟨rfl, _⟩
      · exact ⟨t, G, ht, by have := hm []; rwa [List.append_nil] at this⟩
      · rw [hm t] at hi; cases hi
      · have := hm []
        rw [List.append_nil, hi] at this; cases this
  -- So the run after `x` goes on after `t` as it began.
  have loop : Pace (readY d e s₁) (readY d' e' s₁') F G → False := fun hp => by
    have h₀ : ∃ j, readY d e s₁ F [] = .need j := by
      have a := rest []
      rw [List.append_nil] at a
      change LikeLog _ _ _ ((readX d' [] w).bind _) at a
      rw [hi] at a
      cases hy : readY d e s₁ F [] with
      | need j => exact ⟨j, rfl⟩
      | bad => rw [hy] at a; exact a.elim
      | ok _ _ _ => rw [hy] at a; exact a.elim
    obtain ⟨j, h₀⟩ := h₀
    obtain ⟨n, hn⟩ := demands_within [l₁] (trio d e s₁ s₁) (trio_not_bad TF _)
    refine no_loop (demands_reading [l₁] (trio d e s₁ s₁)) hn ht (i := j) ?_ fun ks => ?_
    · show (readY d e s₁ F []).bind _ = _
      rw [h₀]; rfl
    · have a := rest (t ++ ks)
      rw [← List.append_assoc] at a
      change LikeLog _ _ _ ((readX d' [] (w ++ t ++ ks)).bind _) at a
      rw [x_all hG] at a
      have b := unbeat (unbeat a)
      change Like _ _ _ (readY d' e' s₁' G ks) at b
      have c := hp ks
      show Like _ _ ((readY d e s₁ F (t ++ ks)).bind _) ((readY d e s₁ F ks).bind _)
      refine beat (N := fun _ _ => True) (Q := fun _ _ _ _ => True) ?_
      cases h₁ : readY d e s₁ F (t ++ ks) <;> cases h₂ : readY d' e' s₁' G ks <;> cases h₃ : readY d e s₁ F ks <;>
        rw [h₁, h₂] at b <;> rw [h₃, h₂] at c <;>
        first | exact b.elim | exact c.elim | trivial | exact ⟨b.1.trans c.1.symm, trivial⟩
  exact loop (h.apace_idle hF hG fun hD hv => loop (h.apace hF hG hD hv))

/-- **The test of `x` alone follows from the other four.** -/
theorem Others.x (h : Others d d' e e' s₁ s₂ s₁' s₂' P P') (ks : List Bool) :
    LikeLog P P' (readX d [] ks) (readX d' [] ks) := by
  have ended : ∀ {d ks v F r}, readX d [] ks = .ok v F r → ∃ u, ks = u ++ r ∧ readX d [] u = .ok v F [] :=
    fun hF => by
      obtain ⟨u, hu, hm⟩ := x_used hF
      exact ⟨u, hu, by have := hm []; rwa [List.append_nil] at this⟩
  have front : ∀ {d u t v F}, t ≠ [] → readX d [] (u ++ t) = .ok v F [] → ∃ i, readX d [] u = .need i := by
    intro d u t v F ht hF
    cases hu : readX d [] u with
    | need i => exact ⟨i, rfl⟩
    | bad => exact (x_not_bad u hu).elim
    | ok v' F' r =>
      obtain ⟨u', hu', hm⟩ := x_used hu
      have := hm (r ++ t)
      rw [← List.append_assoc, ← hu', hF] at this
      exact (ht (List.append_eq_nil_iff.mp (Walk.ok.inj this).2.2.symm).2).elim
  cases hF : readX d [] ks with
  | bad => exact (x_not_bad ks hF).elim
  | need i =>
    cases hG : readX d' [] ks with
    | bad => exact (x_not_bad ks hG).elim
    | need j =>
      have a := h.xy ks
      change LikeLog _ _ ((readX d [] ks).bind _) ((readX d' [] ks).bind _) at a
      rw [hF, hG] at a
      exact a
    | ok v G r =>
      obtain ⟨u, rfl, hu⟩ := ended hG
      cases hu' : readX d [] u with
      | need j => exact (h.symm.late hu hu').elim
      | bad => exact (x_not_bad u hu').elim
      | ok v' F r' =>
        obtain ⟨u', rfl, hm⟩ := x_used hu'
        rw [List.append_assoc, hm] at hF
        cases hF
  | ok v F r =>
    obtain ⟨u, rfl, hu⟩ := ended hF
    cases hG : readX d' [] (u ++ r) with
    | bad => exact (x_not_bad _ hG).elim
    | need j =>
      cases hu' : readX d' [] u with
      | need j => exact (h.late hu hu').elim
      | bad => exact (x_not_bad u hu').elim
      | ok v' F r' =>
        obtain ⟨u', rfl, hm⟩ := x_used hu'
        rw [List.append_assoc, hm] at hG
        cases hG
    | ok v' G r' =>
      obtain ⟨u', e₀, hu'⟩ := ended hG
      rcases fronts e₀ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨i, hi⟩ := front ht hu'
        exact (h.late hu hi).elim
      · obtain ⟨i, hi⟩ := front ht hu
        exact (h.symm.late hu' hi).elim
      · -- Both end here. A whole run after `x` shows the value and the events.
        obtain ⟨TF, _⟩ := env_far h.left.apart two_nil hu fun _ _ => rfl
        obtain ⟨TG, _⟩ := env_far h.right.apart two_nil hu' fun _ _ => rfl
        obtain ⟨w, y, M, hw⟩ := complete (d := d) (e := e) s₁ TF
        have a := h.xy (u ++ w)
        change LikeLog _ _ ((readX d [] _).bind _) ((readX d' [] _).bind _) at a
        rw [x_all hu, x_all hu'] at a
        change LikeLog _ _ (((readY d e s₁ F w).bind _).bind _) (((readY d' e' s₁' G w).bind _).bind _) at a
        rw [hw] at a
        cases hw' : readY d' e' s₁' G w with
        | need j => rw [hw'] at a; exact a.elim
        | bad => rw [hw'] at a; exact a.elim
        | ok y' M' r =>
          rw [hw'] at a
          obtain ⟨_, hvs, hl⟩ := a
          cases hvs
          obtain ⟨n, rfl, _⟩ := run_adds TF hw
          obtain ⟨n', rfl, _⟩ := run_adds TG hw'
          refine ⟨rfl, rfl, ?_⟩
          have s₁ := sized (demand_reading .bit (envOf d)) x_not_bad hu
          have s₂ := sized (demand_reading .bit (envOf d')) x_not_bad hu'
          rw [List.map_append, List.map_append] at hl
          exact (List.append_inj' hl (by rw [List.length_map, List.length_map, s₁, s₂])).2

end Alone

/-! ## The programs -/

section Programs

variable {d d' : Tm [] .bit} {e e' : Tm [.shared .bit] .bit}

/-- `x` alone, by a client that shares one run and doesn't ask for it. -/
abbrev runX : Tm [.code .bit, .shared .bit] .bit := once (.fst thePair)

theorem sees_x : Sees d e runX (envOf d) :=
  sees_of runX rfl (fun l => both_start (e := e) (.fst l)) fun k q =>
    (call_place _ _ k q (Nat.le_refl _)).trans ((once_place (t := .fst thePair) (fun _ _ _ _ => rfl) _
      (0 + d.sites) (0 + d.sites) _ (Nat.lt_irrefl _)).trans (ite_eq_left rfl))

theorem shared_x : Agree d (calls d e runX) :=
  (pack_fst d e).symm.trans ((packed_agree d e (.fst thePair)).trans (shared_once d e (.fst thePair)))

theorem side : Side d e (at₁ d) (at₂ d) (places d e) := ⟨apart, one_piece⟩

/-- **`x` alone follows** from `y`, `(x, y)`, `(y, x)` and two runs. -/
theorem env_of (hy : Agree (calls d e runY) (calls d' e' runY)) (hxy : Agree (calls d e runXY) (calls d' e' runXY))
    (hyx : Agree (calls d e runYX) (calls d' e' runYX)) (hyy : Agree (calls d e rerun) (calls d' e' rerun)) :
    Agree d d' := by
  have T : Others d d' e e' (at₁ d) (at₂ d) (at₁ d') (at₂ d') (places d e) (places d' e') := {
    left := side
    right := side
    y := fun ks => (outcome_iff (sees_y ks) (sees_y ks)).mp (hy ks)
    xy := fun ks => (whole_demands ks rfl rfl rfl rfl).mp ((outcome_iff (sees_xy ks) (sees_xy ks)).mp (hxy ks))
    yx := fun ks => (whole_demands ks rfl rfl rfl rfl).mp ((outcome_iff (sees_yx ks) (sees_yx ks)).mp (hyx ks))
    yy := fun ks => (whole_demands ks rfl rfl rfl rfl).mp ((outcome_iff (sees_yy ks) (sees_yy ks)).mp (hyy ks)) }
  exact shared_x.trans (Agree.trans (fun ks => (outcome_iff (sees_x ks) (sees_x ks)).mpr (T.x ks)) shared_x.symm)

/-- **Four tests decide without `x` alone**, for two environments: the result; `x`, then the result; the result, then
`x`; and two runs. -/
theorem four_tests : (Agree (.letS d (.letS e askY)) (.letS d' (.letS e' askY)) ∧
    Agree (.letS d (.letS e askXY)) (.letS d' (.letS e' askXY)) ∧
    Agree (.letS d (.letS e askYX)) (.letS d' (.letS e' askYX)) ∧
    Agree (calls d e rerun) (calls d' e' rerun)) ↔ Same₂ d d' e e' :=
  ⟨fun ⟨hy, hxy, hyx, hyy⟩ => three_tests.mp ⟨env_of (shared_y.symm.trans (hy.trans shared_y))
      (shared_xy.symm.trans (hxy.trans shared_xy)) (shared_yx.symm.trans (hyx.trans shared_yx)) hyy, hyx, hyy⟩,
    fun h => ⟨h.1 _, h.1 _, h.1 _, h.2 _⟩⟩

end Programs

end Cleap.Trace.Obs.Reruns
