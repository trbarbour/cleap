import Cleap.Bridge.REP18Fresh
library_module bridge

/-!
# Cleap.Bridge.REP18Envs: one environment decides all environments (step REP18)

doc/TASK-LEAN-PARALLEL-501.md; doc/DESIGN.md D24, D33, Q22. The language is that of step C6; a piece has one free
shared bit `x`.

* `Tm.Avoids k t`: no choice in the text of `t` has the place `k`.
* **`Setting.sim`**: if two pieces are related with a coin of its own for `x`, they are related with the translation of
  any closed environment for `x`, for as many runs of them as there are, all with the one `x`.
* **`every_environment`**: take `false <|> true` at a place `k` that neither piece has. If the two closed programs
  `let x := false <|> true; e` pass the tests of step REP5, which look at the result only, then the pieces agree
  **in every closed environment and under every client**: with the result shared or the piece run at each use, and
  with a client that asks for `x` too. And conversely.
* **`one_test`**: for a piece that gives a bit, this is one test.
-/

namespace Cleap.Trace.Obs

open KicsLean

/-! ## From the coin to an environment -/

section Transfer

/-- What the proof needs of the numbering. `J`, `St` and `X` are those of `Exp`; `R` is the region of the environment
and `Own` the choices of the client. `P` and `P'` are the places of the two programs, and `Q` and `Q'` those of the
two programs with coins, which have the place `k`. -/
structure Setting (J : ID → ID → Prop) (St : ID → Prop) (X : L .bit) (R Own : ID → Prop)
    (P P' Q Q' : ID → Option Nat) (k : Nat) : Prop where
  sound : Sound (a := .bit) X
  env : ∀ {D E : DecisionMap}, TwoMap D → LookOn R D E →
    SimVal (fun i j => i = j ∧ R i) (Beside R D E) .bit X X
  envPlace : ∀ {i}, R i → P i = P' i
  envApart : ∀ {i j}, J i j → ¬ R i
  inj : ∀ {i j i' j'}, J i j → J i' j' → (i = i' ↔ j = j')
  coin : ∀ {i j c}, St c → J i j → j ≠ c
  place : ∀ {i j}, J i j → P i = Q j
  place' : ∀ {i j}, J i j → P' i = Q' j
  coinPlace : ∀ {c}, St c → Q c = some k
  coinPlace' : ∀ {c}, St c → Q' c = some k
  fresh : ∀ {i j}, J i j → Q j ≠ some k
  fresh' : ∀ {i j}, J i j → Q' j ≠ some k
  ownPlace : ∀ {i}, Own i → P i = P' i
  ownApart : ∀ {i j}, Own i → ¬ J i j

variable {J : ID → ID → Prop} {St : ID → Prop} {X : L .bit} {R Own : ID → Prop} {P P' Q Q' : ID → Option Nat} {k : Nat}

/-- **The two maps of the two programs**: the same events, the same decisions of the environment and of the client;
and behind them two maps with coins, which `I` relates. -/
structure Joint (J : ID → ID → Prop) (St : ID → Prop) (X : L .bit) (R Own : ID → Prop) (P P' : ID → Option Nat)
    (I : DecisionMap → DecisionMap → Prop) (D E : DecisionMap) : Prop where
  coins : ∃ D' E', I D' E' ∧ Exp J St X D D' ∧ Exp J St X E E'
  env : LookOn R D E
  own : LookOn Own D E
  log : D.map (decisionView P) = E.map (decisionView P')

theorem cons_ne {i j : ID} (h : i ≠ j) (d : Decision) (D : DecisionMap) :
    DecisionMap.lookup ((j, d) :: D) i = D.lookup i := Grows.lookup_cons_ne h _ _

/-- The piece decides one of its choices. -/
theorem Exp.own (hS : Setting J St X R Own P P' Q Q' k) {D D' : DecisionMap} (h : Exp J St X D D') {i j : ID}
    (hJ : J i j) (hi : D.lookup i = none) (b : Bool) : Exp J St X ((i, dec b) :: D) ((j, dec b) :: D') := by
  refine ⟨h.two.cons i b, h.two'.cons j b, fun i₁ j₁ h₁ => ?_, fun c v hc hv ks => ?_⟩
  · by_cases e : i₁ = i
    · cases (hS.inj h₁ hJ).mp e
      cases e
      exact (Grows.lookup_cons_self ..).trans (Grows.lookup_cons_self ..).symm
    · exact (cons_ne e _ _).trans ((h.look _ _ h₁).trans (cons_ne (fun e' => e ((hS.inj h₁ hJ).mpr e')) _ _).symm)
  · rw [cons_ne (fun e => hS.coin hc hJ e.symm)] at hv
    exact (demand_ends .bit X (h.known c v hc hv [])).settled _ (Ext.cons hi _) ks

/-- Decisions outside of the piece. -/
theorem Exp.grow {D D' : DecisionMap} (h : Exp J St X D D') {l : DecisionMap} (hl : TwoMap (l ++ D))
    (he : Ext D (l ++ D)) (ho : ∀ e ∈ l, ∀ j, ¬ J e.1 j) : Exp J St X (l ++ D) D' :=
  ⟨hl, h.two', fun i j hJ => (LookOn.outside (R := fun i => ∃ j, J i j) (fun e hm ⟨j, hJ⟩ => ho e hm j hJ) i
      ⟨j, hJ⟩).trans (h.look i j hJ),
    fun c v hc hv ks => (demand_ends .bit X (h.known c v hc hv [])).settled _ he ks⟩

/-- The coin is decided when the environment is known. -/
theorem Exp.coin (hS : Setting J St X R Own P P' Q Q' k) {D D' : DecisionMap} (h : Exp J St X D D') {c : ID} (hc : St c)
    {v : Bool} (hv : ∀ ks, demand .bit X D ks = .ok v D ks) : Exp J St X D ((c, dec v) :: D') := by
  refine ⟨h.two, h.two'.cons c v, fun i j hJ => (h.look i j hJ).trans (cons_ne (hS.coin hc hJ) _ _).symm,
    fun c' v' hc' hv' ks => ?_⟩
  by_cases e : c' = c
  · cases e
    have := (Grows.lookup_cons_self ..).symm.trans hv'
    cases v <;> cases v' <;> first | exact hv ks | cases this
  · rw [cons_ne e] at hv'
    exact h.known c' v' hc' hv' ks

variable {I : DecisionMap → DecisionMap → Prop}

/-- What a demand of the environment gives in the two programs. -/
theorem Setting.ask (hS : Setting J St X R Own P P' Q Q' k) {D E D' E' : DecisionMap} (hD : Exp J St X D D')
    (hE : Exp J St X E E') (hR : LookOn R D E) (hO : LookOn Own D E)
    (hl : D.map (decisionView P) = E.map (decisionView P')) (ks : List Bool) :
    Like (fun i j => P i = P' j) (fun v D₁ w E₁ => v = w ∧ (Exp J St X D₁ D' ∧ Exp J St X E₁ E') ∧ LookOn R D₁ E₁ ∧
        LookOn Own D₁ E₁ ∧ D₁.map (decisionView P) = E₁.map (decisionView P'))
      (demand .bit X D ks) (demand .bit X E ks) := by
  have h := hS.env hD.two hR .bit D E ⟨[], rfl, rfl, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim⟩ ks
  have xD := fun {v D₁ r} => demand_ends .bit X (D := D) (D' := D₁) (ks := ks) (ks' := r) (v := v)
  have xE := fun {v D₁ r} => demand_ends .bit X (D := E) (D' := D₁) (ks := ks) (ks' := r) (v := v)
  revert h xD xE
  cases demand .bit X D ks <;> cases demand .bit X E ks <;> intro h xD xE <;> first | exact h.elim | skip
  · obtain ⟨rfl, rfl, l, rfl, rfl, hT, hl'⟩ := h
    have ho : ∀ e ∈ l, ∀ j, ¬ J e.1 j := fun e he _ hJ => hS.envApart hJ (hl' e he)
    refine ⟨rfl, rfl, ⟨hD.grow (two_append hT hD.two) (xD rfl).ext ho, hE.grow (two_append hT hE.two) (xE rfl).ext ho⟩,
      hR.append l, hO.append l, ?_⟩
    rw [List.map_append, List.map_append, hl]
    refine congrArg (· ++ _) (List.map_congr_left fun e he => ?_)
    show (P e.1, _) = (P' e.1, _)
    rw [hS.envPlace (hl' e he)]
  · obtain ⟨rfl, h⟩ := h
    exact hS.envPlace h

/-- **A demand of the two programs**, by steps: when the coin is asked for, the environment is. The number bounds the
alternatives that are left, and the coin while it is open. -/
theorem Setting.steps (hS : Setting J St X R Own P P' Q Q' k) {o o' p p' : DecisionMap → List Bool → Walk Bool} {σ : ID}
    (hσ : St σ) (hs : ∀ D D', Exp J St X D D' → Step J X σ o p D D')
    (hs' : ∀ D D', Exp J St X D D' → Step J X σ o' p' D D') : ∀ (n : Nat) {D E D' E' : DecisionMap} (ks : List Bool),
    ks.length ≤ n → (D'.lookup σ = none → ks.length < n) → Exp J St X D D' → Exp J St X E E' → LookOn R D E →
    LookOn Own D E → D.map (decisionView P) = E.map (decisionView P') →
    (∀ ks, Like (fun i j => Q i = Q' j) (fun v D w E => v = w ∧ I D E) (p D' ks) (p' E' ks)) →
    Like (fun i j => P i = P' j) (fun v D w E => v = w ∧ Joint J St X R Own P P' I D E) (o D ks) (o' E ks) := by
  intro n
  induction n with
  | zero =>
    intro D E D' E' ks hn hc hD hE hR hO hl hL
    cases ks with
    | cons _ _ => exact absurd hn (Nat.not_succ_le_zero _)
    | nil =>
      have h := hL []
      cases hs D D' hD with
      | done v g g' =>
        rw [g' D' (Ext.refl D') hD.two' []] at h
        rw [g D (Ext.refl D) hD.two []]
        cases hs' E E' hE with
        | done w f f' =>
          rw [f' E' (Ext.refl E') hE.two' []] at h
          rw [f E (Ext.refl E) hE.two []]
          exact ⟨rfl, h.2.1, ⟨D', E', h.2.2, hD, hE⟩, hR, hO, hl⟩
        | own i j hJ f f' => rw [f'.stop] at h; exact h.elim
        | ask f f' => rw [f'.stop] at h; exact h.elim
      | own i j hJ g g' =>
        rw [g'.stop] at h
        rw [g.stop]
        cases hs' E E' hE with
        | done w f f' => rw [f' E' (Ext.refl E') hE.two' []] at h; exact h.elim
        | own i' j' hJ' f f' =>
          rw [f'.stop] at h
          rw [f.stop]
          exact (hS.place hJ).trans (h.trans (hS.place' hJ').symm)
        | ask f f' => rw [f'.stop] at h; exact (hS.fresh hJ (Eq.trans h (hS.coinPlace' hσ))).elim
      | ask g g' => exact absurd (hc g'.lone) (Nat.lt_irrefl 0)
  | succ n ih =>
    intro D E D' E' ks hn hc hD hE hR hO hl hL
    have h := hL []
    cases hs D D' hD with
    | done v g g' =>
      rw [g' D' (Ext.refl D') hD.two' []] at h
      rw [g D (Ext.refl D) hD.two ks]
      cases hs' E E' hE with
      | done w f f' =>
        rw [f' E' (Ext.refl E') hE.two' []] at h
        rw [f E (Ext.refl E) hE.two ks]
        exact ⟨rfl, h.2.1, ⟨D', E', h.2.2, hD, hE⟩, hR, hO, hl⟩
      | own i j hJ f f' => rw [f'.stop] at h; exact h.elim
      | ask f f' => rw [f'.stop] at h; exact h.elim
    | own i j hJ g g' =>
      rw [g'.stop] at h
      cases hs' E E' hE with
      | done w f f' => rw [f' E' (Ext.refl E') hE.two' []] at h; exact h.elim
      | own i' j' hJ' f f' =>
        rw [f'.stop] at h
        have hP : P i = P' i' := (hS.place hJ).trans (Eq.trans h (hS.place' hJ').symm)
        cases ks with
        | nil => rw [g.stop, f.stop]; exact hP
        | cons b ks =>
          rw [g.go, f.go]
          have hn' := Nat.le_of_succ_le_succ hn
          refine ih ks hn' (fun hσ' => ?_) (hD.own hS hJ g.lone b) (hE.own hS hJ' f.lone b) ?_ ?_ ?_ fun ks => ?_
          · rw [cons_ne (fun e => hS.coin hσ hJ e.symm)] at hσ'
            exact Nat.lt_of_succ_lt_succ (hc hσ')
          · exact fun x hx => (cons_ne (fun e : x = i => hS.envApart hJ (e ▸ hx)) _ _).trans ((hR x hx).trans
              (cons_ne (fun e : x = i' => hS.envApart hJ' (e ▸ hx)) _ _).symm)
          · exact fun x hx => (cons_ne (fun e : x = i => hS.ownApart (j := j) hx (e ▸ hJ)) _ _).trans ((hO x hx).trans
              (cons_ne (fun e : x = i' => hS.ownApart (j := j') hx (e ▸ hJ')) _ _).symm)
          · show (P i, _) :: D.map _ = (P' i', _) :: E.map _
            rw [hP, hl]
          · rw [← g'.go, ← f'.go]
            exact hL (b :: ks)
      | ask f f' => rw [f'.stop] at h; exact (hS.fresh hJ (Eq.trans h (hS.coinPlace' hσ))).elim
    | ask g g' =>
      rw [g'.stop] at h
      cases hs' E E' hE with
      | done w f f' => rw [f' E' (Ext.refl E') hE.two' []] at h; exact h.elim
      | own i' j' hJ' f f' =>
        rw [f'.stop] at h
        exact (hS.fresh' hJ' ((show Q σ = Q' j' from h).symm.trans (hS.coinPlace hσ))).elim
      | ask f f' =>
        rw [g ks, f ks]
        have hA := hS.ask hD hE hR hO hl ks
        have eD := fun {v D₁ r} => demand_ends .bit X (D := D) (D' := D₁) (ks := ks) (ks' := r) (v := v)
        have eE := fun {v D₁ r} => demand_ends .bit X (D := E) (D' := D₁) (ks := ks) (ks' := r) (v := v)
        revert hA eD eE
        cases demand .bit X D ks <;> cases demand .bit X E ks <;> intro hA eD eE <;>
          first | exact hA.elim | exact hA | skip
        rename_i v D₁ r w E₁ r'
        obtain ⟨rfl, rfl, ⟨hD₁, hE₁⟩, hR₁, hO₁, hl₁⟩ := hA
        have hr : r.length ≤ ks.length := by
          obtain ⟨u, hu, _⟩ := (eD rfl).used
          rw [hu, List.length_append]
          exact Nat.le_add_left ..
        refine ih r (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt hr (hc g'.lone)))
          (fun e => nomatch (Grows.lookup_cons_self ..).symm.trans e)
          (hD₁.coin hS hσ ((eD rfl).settled D₁ (Ext.refl _))) (hE₁.coin hS hσ ((eE rfl).settled E₁ (Ext.refl _)))
          hR₁ hO₁ hl₁ fun ks => ?_
        rw [← g'.go, ← f'.go]
        exact hL (v :: ks)

/-- **Two pieces that are related with the coin are related in the environment.** -/
theorem Setting.sim (hS : Setting J St X R Own P P' Q Q' k) {a : Ty} {y y' z z' : L a} {σ : ID} (hσ : St σ)
    (hy : Sub J St X σ a y z) (hy' : Sub J St X σ a y' z') (hz : SimVal (fun i j => Q i = Q' j) I a z z') :
    SimVal (fun i j => P i = P' j) (Joint J St X R Own P P' I) a y y' := by
  rintro l D E ⟨⟨D', E', hI, hD, hE⟩, hR, hO, hl⟩ ks
  exact hS.steps hσ (fun D D' h => hy.step l D D' h) (fun D D' h => hy'.step l D D' h) (ks.length + 1) ks
    (Nat.le_succ _) (fun _ => Nat.lt_succ_self _) hD hE hR hO hl (hz l D' E' hI)

/-- The environment is related to itself. -/
theorem Setting.sim_env (hS : Setting J St X R Own P P' Q Q' k) :
    SimVal (fun i j => P i = P' j) (Joint J St X R Own P P' I) .bit X X := fun
  | .bit, _, _, ⟨⟨D', E', hI, hD, hE⟩, hR, hO, hl⟩, ks =>
    (hS.ask hD hE hR hO hl ks).imp fun _ _ _ _ ⟨hv, hDE, h⟩ => ⟨hv, ⟨D', E', hI, hDE⟩, h.1, h.2.1, h.2.2⟩

/-- The client's choices are free. -/
theorem Setting.free (hS : Setting J St X R Own P P' Q Q' k) {i : ID} (hi : Own i) :
    Free (fun i j => P i = P' j) (Joint J St X R Own P P' I) i := by
  refine ⟨hS.ownPlace hi, fun h => h.own i hi, fun ⟨⟨_, _, _, hD, _⟩, _, _, _⟩ hd => two_look hD.two hd, ?_⟩
  rintro D E ⟨⟨D', E', hI, hD, hE⟩, hR, hO, hl⟩ hn b
  have ho : ∀ e ∈ [(i, dec b)], ∀ j, ¬ J e.1 j := fun e he j => by
    cases List.mem_singleton.mp he
    exact hS.ownApart hi
  refine ⟨⟨D', E', hI, hD.grow (l := [(i, dec b)]) (hD.two.cons i b) (Ext.cons hn _) ho,
    hE.grow (l := [(i, dec b)]) (hE.two.cons i b) (Ext.cons ((hO i hi).symm.trans hn) _) ho⟩, hR.cons _, hO.cons _, ?_⟩
  show (P i, _) :: D.map _ = (P' i, _) :: E.map _
  rw [hS.ownPlace hi, hl]

end Transfer

/-! ## Places -/

/-- **No choice in the text of the program has the place `k`.** -/
def Tm.Avoids (k : Nat) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Bool
  | _, _, .lit _ => true
  | _, _, .choice i e₀ e₁ => decide (i ≠ k) && Tm.Avoids k e₀ && Tm.Avoids k e₁
  | _, _, .ite c e₀ e₁ => Tm.Avoids k c && Tm.Avoids k e₀ && Tm.Avoids k e₁
  | _, _, .pair e₁ e₂ => Tm.Avoids k e₁ && Tm.Avoids k e₂
  | _, _, .fst e => Tm.Avoids k e
  | _, _, .snd e => Tm.Avoids k e
  | _, _, .var _ => true
  | _, _, .call _ => true
  | _, _, .letS e e' => Tm.Avoids k e && Tm.Avoids k e'
  | _, _, .letN e e' => Tm.Avoids k e && Tm.Avoids k e'

/-- The names of code don't have the place `k` either. -/
def RowAvoids (k : Nat) {Γ : Ctx} (π : Row PlaceName Γ) : Prop :=
  ∀ {a : Ty} (x : Var Γ (.code a)) (m : Nat) (rest : List Nat), π.get x m rest ≠ some k

theorem RowAvoids.nil (k : Nat) : RowAvoids k .nil := fun x _ _ => by cases x

theorem RowAvoids.shared {k : Nat} {Γ : Ctx} {π : Row PlaceName Γ} (h : RowAvoids k π) (a : Ty) :
    RowAvoids k (.cons (b := .shared a) () π) := fun | .there x, m, rest => h x m rest

theorem RowAvoids.code {k : Nat} {Γ : Ctx} {π : Row PlaceName Γ} (h : RowAvoids k π) (a : Ty)
    {g : Nat → List Nat → Option Nat} (hg : ∀ m rest, g m rest ≠ some k) :
    RowAvoids k (.cons (b := .code a) g π) := fun | .here, m, rest => hg m rest | .there x, m, rest => h x m rest

/-- Then none of its identities has it. -/
theorem place_avoids (k : Nat) : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a) (π : Row PlaceName Γ), Tm.Avoids k t = true →
    RowAvoids k π → ∀ (n m : Nat) (rest : List Nat), t.place π n m rest ≠ some k
  | _, _, .lit _, _, _, _, _, _, _ => fun h => nomatch h
  | _, _, .choice i e₀ e₁, π, h, hπ, n, m, rest => by
    obtain ⟨h, h₁⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hi, h₀⟩ := Bool.and_eq_true_iff.mp h
    simp only [Tm.place]
    split
    · exact place_avoids k e₀ π h₀ hπ _ _ _
    split
    · exact place_avoids k e₁ π h₁ hπ _ _ _
    split
    · split
      · exact fun e => of_decide_eq_true hi (Option.some.inj e)
      · exact fun e => nomatch e
    · exact fun e => nomatch e
  | _, _, .ite c e₀ e₁, π, h, hπ, n, m, rest => by
    obtain ⟨h, h₁⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc, h₀⟩ := Bool.and_eq_true_iff.mp h
    simp only [Tm.place]
    split
    · exact place_avoids k c π hc hπ _ _ _
    split
    · exact place_avoids k e₀ π h₀ hπ _ _ _
    · exact place_avoids k e₁ π h₁ hπ _ _ _
  | _, _, .pair e₁ e₂, π, h, hπ, n, m, rest => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    simp only [Tm.place]
    split
    · exact place_avoids k e₁ π h₁ hπ _ _ _
    · exact place_avoids k e₂ π h₂ hπ _ _ _
  | _, _, .fst e, π, h, hπ, n, m, rest => place_avoids k e π h hπ n m rest
  | _, _, .snd e, π, h, hπ, n, m, rest => place_avoids k e π h hπ n m rest
  | _, _, .var _, _, _, _, _, _, _ => fun h => nomatch h
  | _, _, .call x, π, _, hπ, n, m, rest => by
    simp only [Tm.place]
    split
    · split
      · exact fun e => nomatch e
      · exact hπ x _ _
    · exact fun e => nomatch e
  | _, _, .letS e e', π, h, hπ, n, m, rest => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    simp only [Tm.place]
    split
    · exact place_avoids k e π h₁ hπ _ _ _
    · exact place_avoids k e' _ h₂ (hπ.shared _) _ _ _
  | _, _, .letN e e', π, h, hπ, n, m, rest => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    exact place_avoids k e' _ h₂ (hπ.code _ fun m rest => place_avoids k e π h₁ hπ 0 m rest) n m rest

theorem ite_shift {α : Type} {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) {x x' y y' : α} (hx : x = x')
    (hy : y = y') : (if p then x else y) = if q then x' else y' := by
  subst hx; subst hy
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right fun hq => hp (h.mpr hq)]

/-- The places of a program whose numbers start one later. -/
theorem place_succ : ∀ {Γ : Ctx} {a : Ty} (t : Tm Γ a) (π : Row PlaceName Γ) (n m : Nat) (rest : List Nat),
    t.place π (n + 1) (m + 1) rest = t.place π n m rest
  | _, _, .lit _, _, _, _, _ => rfl
  | _, _, .choice _ e₀ e₁, π, n, m, rest => by
    have h₁ := place_succ e₁ π (n + e₀.sites) m rest
    rw [Nat.add_right_comm] at h₁
    exact ite_shift ⟨by omega, by omega⟩ (place_succ e₀ π n m rest) (ite_shift ⟨by omega, by omega⟩ h₁
      (ite_shift ⟨by omega, by omega⟩ rfl rfl))
  | _, _, .ite c e₀ e₁, π, n, m, rest => by
    have h₀ := place_succ e₀ π (n + c.sites) m rest
    rw [Nat.add_right_comm] at h₀
    have h₁ := place_succ e₁ π (n + c.sites + e₀.sites) m rest
    rw [Nat.add_right_comm, Nat.add_right_comm n] at h₁
    exact ite_shift ⟨by omega, by omega⟩ (place_succ c π n m rest) (ite_shift ⟨by omega, by omega⟩ h₀ h₁)
  | _, _, .pair e₁ e₂, π, n, m, rest => by
    have h₂ := place_succ e₂ π (n + e₁.sites) m rest
    rw [Nat.add_right_comm] at h₂
    exact ite_shift ⟨by omega, by omega⟩ (place_succ e₁ π n m rest) h₂
  | _, _, .fst e, π, n, m, rest => place_succ e π n m rest
  | _, _, .snd e, π, n, m, rest => place_succ e π n m rest
  | _, _, .var _, _, _, _, _ => rfl
  | _, _, .call _, _, _, _, _ => ite_shift ⟨by omega, by omega⟩ rfl rfl
  | _, _, .letS e e', π, n, m, rest => by
    have h₂ := place_succ e' (.cons (b := .shared _) () π) (n + e.sites) m rest
    rw [Nat.add_right_comm] at h₂
    exact ite_shift ⟨by omega, by omega⟩ (place_succ e π n m rest) h₂
  | _, _, .letN _ e', _, n, m, rest => place_succ e' _ n m rest

/-- The places of the program `t`, numbered from `n` at the root; none for anything else. -/
def placeFrom {Γ : Ctx} {a : Ty} (t : Tm Γ a) (π : Row PlaceName Γ) (n : Nat) : ID → Option Nat
  | .prog p => match p.reverse with
    | [] => none
    | k :: rest => t.place π n k rest
  | .arg _ _ => none

theorem placeFrom_eq {Γ : Ctx} {a : Ty} (t : Tm Γ a) (π : Row PlaceName Γ) (n : Nat) (q : List Nat) (m : Nat) :
    placeFrom t π n (.prog (q ++ [m])) = t.place π n m q.reverse := by
  unfold placeFrom
  dsimp only
  rw [List.reverse_append]
  rfl

/-! ## The coin as environment -/

/-- **A coin of its own**, at the place `k`. -/
def coinAt (k : Nat) : Tm [] .bit := .choice k (.lit false) (.lit true)

section Envs

variable {a : Ty} {k : Nat} {e e' : Tm [.shared .bit] a}

/-- Six ways to give places to the choices of a client and of the runs of a piece in it: for the runs no place, or how
deep a choice is; the places of the two programs; and those of the two pieces with the coin. -/
inductive View : Type where
  | bare | deep | left | right | coinLeft | coinRight

/-- **Every client that runs the piece at each use**, in every environment. -/
theorem code_envs (hk : Tm.Avoids k e = true) (hk' : Tm.Avoids k e' = true)
    (h : Tested (.letS (coinAt k) e) (.letS (coinAt k) e')) (d : Tm [] .bit) {b : Ty}
    (t : Tm [.code a, .shared .bit] b) : Agree (.letS d (.letN e t)) (.letS d (.letN e' t)) := by
  intro ks
  let p : Tm [.shared .bit] a → Tm [] b := fun e => .letS d (.letN e t)
  let c : Tm [.shared .bit] a → Tm [] a := fun e => .letS (coinAt k) e
  let row : (Nat → List Nat → Option Nat) → Row PlaceName [.code a, .shared .bit] := fun g =>
    .cons (b := .code a) g (.cons (b := .shared .bit) () .nil)
  let F : (Nat → List Nat → Option Nat) → ID → Option Nat := fun g => placeFrom t (row g) (0 + d.sites)
  -- The places of the piece, by its text, and those of the piece with the coin.
  let g₁ : Tm [.shared .bit] a → Nat → List Nat → Option Nat := fun e m rest =>
    e.place (.cons (b := .shared .bit) () .nil) 0 m rest
  let g₂ : Tm [.shared .bit] a → Nat → List Nat → Option Nat := fun e m rest => (c e).place .nil 0 m rest
  let Inst : Supply → Prop := fun s => ∀ (m : Nat) (q : List Nat),
    F (fun _ _ => none) (.prog (q ++ m :: s)) = none ∧
    F (fun _ rest => some rest.length) (.prog (q ++ m :: s)) = some q.reverse.length ∧
    placeOf (p e) (.prog (q ++ m :: s)) = g₁ e m q.reverse ∧
    placeOf (p e') (.prog (q ++ m :: s)) = g₁ e' m q.reverse ∧
    F (g₂ e) (.prog (q ++ m :: s)) = g₂ e m q.reverse ∧
    F (g₂ e') (.prog (q ++ m :: s)) = g₂ e' m q.reverse
  let Own : ID → Prop := fun i => ∃ site, F (fun _ _ => none) i = some site ∧
    placeOf (p e) i = some site ∧ placeOf (p e') i = some site
  let R : ID → Prop := Reg [] 0 (0 + d.sites)
  let J : ID → ID → Prop := fun i j => ∃ s, Inst s ∧ ∃ q m, i = .prog (q ++ m :: s) ∧ j = .prog (q ++ (m + 1) :: s)
  let St : ID → Prop := fun i => ∃ s, Inst s ∧ i = .prog (0 :: s)
  let X : L .bit := copy d 0 []
  have apart : ∀ {s s' : Supply} {q q' : List Nat} {m m' : Nat}, Inst s → Inst s' →
      (.prog (q ++ m :: s) : ID) = .prog (q' ++ m' :: s') → s = s' ∧ q = q' ∧ m = m' := by
    intro s s' q q' m m' hs hs' hi
    have hl := (hs m q).2.1.symm.trans ((congrArg _ hi).trans (hs' m' q').2.1)
    have hl := Option.some.inj hl
    rw [List.length_reverse, List.length_reverse] at hl
    obtain ⟨h₁, h₂⟩ := List.append_inj (ID.prog.inj hi) hl
    obtain ⟨h₂, h₃⟩ := List.cons.inj h₂
    exact ⟨h₃, h₁, h₂⟩
  have shift : ∀ (e : Tm [.shared .bit] a) (m : Nat) (rest : List Nat), g₂ e (m + 1) rest = g₁ e m rest :=
    fun e m rest =>
    (place_body (coinAt k) e .nil (n := 0) rest (Nat.not_lt.mpr (Nat.le_add_left 1 m))).trans (place_succ e _ 0 m rest)
  have regR : ∀ {q : List Nat} {s : Supply} {m : Nat}, Inst s → ¬ R (.prog (q ++ m :: s)) := by
    rintro q s m hs ⟨q', m', hi, _, hm⟩
    have h₁ := (hs m q).2.1
    rw [hi] at h₁
    have h₂ := placeFrom_eq t (row fun _ rest => some rest.length) (0 + d.sites) q' m'
    rw [t.place_outside _ _ (.inl hm)] at h₂
    exact nomatch h₁.symm.trans h₂
  have avoid : ∀ {e : Tm [.shared .bit] a}, Tm.Avoids k e = true → ∀ m rest, g₁ e m rest ≠ some k := fun h m rest =>
    place_avoids k _ _ h (RowAvoids.shared (RowAvoids.nil k) _) 0 m rest
  have hS : Setting J St X R Own (placeOf (p e)) (placeOf (p e')) (F (g₂ e)) (F (g₂ e')) k := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l D E hDE ks
      obtain ⟨rfl, hT⟩ := hDE
      have h := copy_local d 0 [] hT (fun _ _ => rfl) l D D ⟨[], rfl, rfl, fun _ h => (List.not_mem_nil h).elim,
        fun _ h => (List.not_mem_nil h).elim⟩ ks
      show Like _ _ (demand l (copy d 0 []) D ks) (demand l (copy d 0 []) D ks)
      revert h
      cases demand l (copy d 0 []) D ks with
      | ok v D₁ r => exact fun ⟨_, _, n, hn, _, hT', _⟩ => ⟨rfl, rfl, rfl, hn ▸ two_append hT' hT⟩
      | need i => exact fun _ => trivial
      | bad => exact id
    · exact fun hT hl => copy_local d 0 [] hT hl
    · rintro _ ⟨q, m, rfl, hm, hm'⟩
      exact ((placeOf_placed (p e)).bound m hm hm' q).trans ((placeOf_placed (p e')).bound m hm hm' q).symm
    · rintro _ _ ⟨s, hs, q, m, rfl, rfl⟩
      exact regR hs
    · rintro _ _ _ _ ⟨s, hs, q, m, rfl, rfl⟩ ⟨s', hs', q', m', rfl, rfl⟩
      constructor
      · intro hi
        obtain ⟨rfl, rfl, rfl⟩ := apart hs hs' hi
        rfl
      · intro hi
        obtain ⟨rfl, rfl, hm⟩ := apart hs hs' hi
        cases hm
        rfl
    · rintro _ _ _ ⟨s, hs, rfl⟩ ⟨s', hs', q, m, _, rfl⟩ hi
      exact nomatch (apart (q' := []) hs' hs hi).2.2
    · rintro _ _ ⟨s, hs, q, m, rfl, rfl⟩
      exact (hs m q).2.2.1.trans ((shift e m _).symm.trans (hs (m + 1) q).2.2.2.2.1.symm)
    · rintro _ _ ⟨s, hs, q, m, rfl, rfl⟩
      exact (hs m q).2.2.2.1.trans ((shift e' m _).symm.trans (hs (m + 1) q).2.2.2.2.2.symm)
    · rintro _ ⟨s, hs, rfl⟩
      exact (hs 0 []).2.2.2.2.1
    · rintro _ ⟨s, hs, rfl⟩
      exact (hs 0 []).2.2.2.2.2
    · rintro _ _ ⟨s, hs, q, m, rfl, rfl⟩
      rw [(hs (m + 1) q).2.2.2.2.1, shift]
      exact avoid hk m _
    · rintro _ _ ⟨s, hs, q, m, rfl, rfl⟩
      rw [(hs (m + 1) q).2.2.2.2.2, shift]
      exact avoid hk' m _
    · rintro i ⟨site, _, h₁, h₂⟩
      exact h₁.trans h₂.symm
    · rintro _ _ ⟨site, h₀, _⟩ ⟨s, hs, q, m, rfl, rfl⟩
      exact nomatch (hs m q).1.symm.trans h₀
  have hF : Frame (c e) (c e') 0 (F (g₂ e)) (F (g₂ e')) (fun _ => False) Inst := by
    refine ⟨fun _ h => h.elim, fun h => h.elim, ?_, ?_⟩
    · rintro i s s' hs hs' hne ⟨q, m, rfl⟩ ⟨q', m', hi⟩
      exact hne (apart hs hs' hi).1
    · intro s hs
      exact h.demands 0 (fun m _ _ q => (hs m q).2.2.2.2.1) (fun m _ _ q => (hs m q).2.2.2.2.2)
  -- One run of the piece, with the environment and with the coin.
  have run1 : ∀ (e : Tm [.shared .bit] a) {s : Supply}, Inst s → Sub J St X (.prog (0 :: s)) a
      (tr kics 0 e (.cons (b := .shared .bit) X .nil) s 0) (copy (c e) 0 s) := fun e s hs =>
    tr_sub hS.sound 0 e (n' := 0 + 1) (fun q m => ⟨s, hs, q, 0 + m, rfl, by
      show ID.prog (q ++ (0 + 1 + m) :: s) = _
      rw [Nat.add_right_comm]⟩) (.shared (.coin hS.sound ⟨s, hs, rfl⟩) .nil)
  refine (outcome_iff (run_log (p e) 0 ks) (run_log (p e') 0 ks)).mpr ?_
  let P : View → ID → Option Nat := fun
    | .bare => F fun _ _ => none | .deep => F fun _ rest => some rest.length
    | .left => placeOf (p e) | .right => placeOf (p e')
    | .coinLeft => F (g₂ e) | .coinRight => F (g₂ e')
  let g : View → Nat → List Nat → Option Nat := fun
    | .bare => fun _ _ => none | .deep => fun _ rest => some rest.length
    | .left => g₁ e | .right => g₁ e' | .coinLeft => g₂ e | .coinRight => g₂ e'
  have hφ : PlacedRow P (fun c => row (g c)) (.cons (b := .code a) Inst (.cons (b := .shared .bit) () .nil)) :=
    .code (fun s hs m q => ⟨hs .bare m q, hs .deep m q, hs .left m q, hs .right m q, hs .coinLeft m q,
      hs .coinRight m q⟩) (.shared .nil)
  have hP : ∀ c, Placed (P c) t (row (g c)) [] (0 + d.sites) := by
    intro c
    cases c with
    | left => exact (placeOf_placed (p e)).body
    | right => exact (placeOf_placed (p e')).body
    | bare => exact fun m _ _ q => placeFrom_eq ..
    | deep => exact fun m _ _ q => placeFrom_eq ..
    | coinLeft => exact fun m _ _ q => placeFrom_eq ..
    | coinRight => exact fun m _ _ q => placeFrom_eq ..
  have hI : Joint J St X R Own (placeOf (p e)) (placeOf (p e')) (Met (c e) (c e') 0 (F (g₂ e)) (F (g₂ e'))
      (fun _ => False) Inst) [] [] := by
    have hN : Exp J St X [] [] := ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim,
      fun _ _ _ => rfl, fun _ _ _ h => nomatch h⟩
    exact ⟨⟨[], [], .nil, hN, hN⟩, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  refine ((tr_sim 0 t (fits_of_placed (F := Free _ (Joint J St X R Own _ _ _)) (fun i site hi =>
    hS.free ⟨site, hi .bare, hi .left, hi .right⟩) t hP hφ) 
      (.code (fun s hs => ?_) (.shared hS.sim_env .nil))).whole hI ks).imp
      fun _ _ _ _ h => ⟨h.1, h.2.log⟩
  exact hS.sim ⟨s, hs, rfl⟩ (run1 e hs) (run1 e' hs) (hF.sim hs)

/-! ## Clients that share the result

A client that shares the result is a client that runs the piece once and shares what it gets. The numbers are others
there, but `eval_sim` lets the environment, the piece and the client be numbered in any three regions that are apart. -/

theorem run_two {a b c : Ty} (d : Tm [] c) (e : Tm [.shared c] a) (t : Tm [.shared a, .shared c] b)
    {P : ID → Option Nat} {s₁ s₂ s₃ : Supply} {n₁ n₂ n₃ : Nat} (hd : Placed P d .nil s₁ n₁)
    (he : Placed P e (.cons (b := .shared c) () .nil) s₂ n₂)
    (ht : Placed P t (.cons (b := .shared a) () (.cons (b := .shared c) () .nil)) s₃ n₃)
    (h₂₁ : ∀ i, Reg s₂ n₂ (n₂ + e.sites) i → ¬ Reg s₁ n₁ (n₁ + d.sites) i)
    (h₃₁ : ∀ i, Reg s₃ n₃ (n₃ + t.sites) i → ¬ Reg s₁ n₁ (n₁ + d.sites) i)
    (h₃₂ : ∀ i, Reg s₃ n₃ (n₃ + t.sites) i → ¬ Reg s₂ n₂ (n₂ + e.sites) i) (ks : List Bool) :
    Same P (Log P) (run (.letS d (.letS e t)) ks)
      (whole b (tr kics 0 t (.cons (b := .shared a) (tr kics 0 e (.cons (b := .shared c) (tr kics 0 d .nil s₁ n₁) .nil)
        s₂ n₂) (.cons (b := .shared c) (tr kics 0 d .nil s₁ n₁) .nil)) s₃ n₃) [] ks) := by
  have hI : Inv P 0 ks Idle [] (State.start ks) [] ks :=
    ⟨rfl, rfl, rfl, rfl, List.nodup_nil, fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  have hs : ∀ Q : ID → Prop, Safe Idle Q [] (State.start ks).heap [] :=
    fun _ => ⟨fun _ _ => rfl, fun _ _ _ h => (nomatch h)⟩
  obtain ⟨hI₁, hs₁⟩ := hI.push (.mk .nil hd) (hs _)
  obtain ⟨hI₂, hs₂⟩ := hI₁.push (.mk (.cell (world_new [] _) .nil) he) (hs₁ _ h₂₁ (hs _))
  let ct := t.cost (.cons (b := .shared a) (e.cost (.cons (b := .shared c) (d.cost .nil) .nil))
    (.cons (b := .shared c) (d.cost .nil) .nil))
  obtain ⟨f, hf, hc⟩ : ∃ f, (Tm.letS d (.letS e t)).cost .nil = f + 1 + 1 ∧ ct ≤ f := by
    show ∃ f, 1 + max (d.cost .nil) (1 + max (e.cost (.cons (b := .shared c) (d.cost .nil) .nil)) ct) = f + 1 + 1 ∧
      ct ≤ f
    refine ⟨max (d.cost .nil) (1 + max (e.cost (.cons (b := .shared c) (d.cost .nil) .nil)) ct) - 1, ?_, ?_⟩ <;> omega
  unfold run
  rw [hf]
  refine Same.bind (eval_sim f t hc (.cell (world_new _ _) (.cell rfl .nil)) ht (fun _ h => h.elim) hI₂
    (hs₂ _ h₃₂ (hs₁ _ h₃₁ (hs _)))) ?_
  rintro w st y D ks' ⟨l, hI', _, hw, _⟩
  refine (observe_sim (hw.weaken (Nat.le_succ_of_le (Nat.le_succ_of_le hc))) hI').imp ?_
  rintro _ _ _ _ _ ⟨hv, _, hI⟩
  exact ⟨hv, hI.input, hI.log⟩

theorem last_eq {q q' : List Nat} {m m' : Nat} (h : (.prog (q ++ [m]) : ID) = .prog (q' ++ [m'])) : m = m' :=
  (List.cons.inj (List.append_inj_right' (ID.prog.inj h) rfl)).1

/-- **To share the result is to run the piece once and to share the pair with `x`.** -/
theorem shared_once {a b c : Ty} (d : Tm [] c) (e : Tm [.shared c] a) (t : Tm [.shared (.pair c a)] b) :
    Agree (.letS d (.letS e (packed t)))
      (.letS d (.letN e (.letS (.pair (.var (.there .here)) (.call .here)) (Tm.wk [.code a, .shared c] t)))) := by
  intro ks
  let once := Tm.letS d (.letN e (.letS (.pair (.var (.there .here)) (.call .here)) (Tm.wk [.code a, .shared c] t)))
  show _ = outcome (run once ks)
  have hP := placeOf_placed once
  have hB := hP.body
  have hC : Placed (placeOf once) (.letS (.pair (.var (.there .here)) (.call .here)) (Tm.wk [.code a, .shared c] t))
    (.cons (b := .code a) (fun m rest => e.place (.cons (b := .shared c) () .nil) 0 m rest)
      (.cons (b := .shared c) () .nil)) [] (0 + d.sites) := hB
  have he : Placed (placeOf once) e (.cons (b := .shared c) () .nil) [0 + d.sites] 0 := fun m _ _ q => by
    have h := hC.bound.pair₂ (0 + d.sites) (Nat.le_refl _) (Nat.lt_succ_self _) (q ++ [m])
    rw [List.append_assoc, List.reverse_append] at h
    exact h.trans (ite_eq_left rfl)
  have ht : Placed (placeOf once) (packed (a := a) t) (.cons (b := .shared a) () (.cons (b := .shared c) () .nil)) []
      (0 + d.sites + 1) := fun m hm hm' q => by
    have hs : (packed (a := a) t).sites = t.sites :=
      (Nat.zero_add _).trans (wk_sites [.shared a, .shared c] t)
    rw [hs] at hm'
    refine (hC.body m hm (by rw [wk_sites]; exact hm') q).trans ?_
    refine (place_wk (.cons (b := .code a) _ (.cons (b := .shared c) () .nil)) t (.cons (b := .shared (.pair c a)) ()
      .nil) _ _ _).trans ?_
    refine Eq.trans ?_ (place_body _ _ _ _ (Nat.not_lt.mpr hm)).symm
    exact (place_wk (.cons (b := .shared a) () (.cons (b := .shared c) () .nil)) t (.cons (b := .shared (.pair c a)) ()
      .nil) _ _ _).symm
  have h₁ := run_two d e (packed t) hP.bound he ht ?_ ?_ ?_ ks
  · have h₂ := run_log once 0 ks
    refine (outcome_iff h₁ h₂).mpr ?_
    let x : L c := tr kics 0 d .nil [] 0
    let y : Supply → L a := fun s => tr kics 0 e (.cons (b := .shared c) x .nil) s 0
    let z : L (.pair c a) := Pair.L.mk x (y [0 + d.sites])
    have hw : tr kics 0 (packed (a := a) t) (.cons (b := .shared a) (y [0 + d.sites])
        (.cons (b := .shared c) x .nil)) [] (0 + d.sites + 1) = target once 0 := by
      have h₁ := tr_wk kics 0 (.cons (b := .shared a) (y [0 + d.sites]) (.cons (b := .shared c) x .nil)) t
        (.cons (b := .shared (.pair c a)) z .nil) [] (0 + d.sites + 1)
      have h₂ := tr_wk kics 0 (.cons (b := .code a) y (.cons (b := .shared c) x .nil)) t
        (.cons (b := .shared (.pair c a)) z .nil) [] (0 + d.sites + 1)
      exact Eq.trans h₁ h₂.symm
    rw [← hw]
    exact like_refl h₁
  · rintro _ ⟨q, m, rfl, _⟩ ⟨q', m', h, _, h'⟩
    rw [show q ++ m :: [0 + d.sites] = (q ++ [m]) ++ [0 + d.sites] by rw [List.append_assoc]; rfl] at h
    exact Nat.lt_irrefl _ (last_eq h ▸ h')
  · rintro _ ⟨q, m, rfl, hm, _⟩ ⟨q', m', h, _, h'⟩
    cases last_eq h
    exact Nat.lt_irrefl _ (Nat.lt_trans h' hm)
  · rintro _ ⟨q, m, rfl, hm, _⟩ ⟨q', m', h, _⟩
    rw [show q' ++ m' :: [0 + d.sites] = (q' ++ [m']) ++ [0 + d.sites] by rw [List.append_assoc]; rfl] at h
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (last_eq h ▸ Nat.lt_succ_self _) hm)

/-- **Every client that shares the result**, in every environment. -/
theorem shared_envs (hk : Tm.Avoids k e = true) (hk' : Tm.Avoids k e' = true)
    (h : Tested (.letS (coinAt k) e) (.letS (coinAt k) e')) (d : Tm [] .bit) {b : Ty}
    (t : Tm [.shared a, .shared .bit] b) : Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) := by
  have key : ∀ e, Agree (.letS d (.letS e t)) _ := fun e =>
    (opened_agree d e t).symm.trans ((packed_agree d e (opened t)).trans (shared_once d e (opened t)))
  exact (key e).trans ((code_envs hk hk' h d _).trans (key e').symm)

/-! ## The theorem -/

/-- A client of the program `let x := d; e`, in the scope of `x`. -/
theorem assoc_agree {a b c : Ty} (d : Tm [] c) (e : Tm [.shared c] a) (t : Tm [.shared a] b) :
    Agree (.letS (.letS d e) t) (.letS d (.letS e (Tm.wk [.shared c] t))) := by
  have hn : 0 + (Tm.letS d e).sites = 0 + d.sites + e.sites := (Nat.add_assoc 0 d.sites e.sites).symm
  refine agree_of_target ?_ fun m rest => ?_
  · show tr kics 0 t _ _ (0 + (Tm.letS d e).sites) = _
    rw [hn]
    exact (tr_wk kics 0 (.cons (b := .shared c) _ .nil) t (.cons (b := .shared a) _ .nil) _ _).symm
  · by_cases h₀ : m < 0 + d.sites
    · have h₁ : m < 0 + (Tm.letS d e).sites := by rw [hn]; exact Nat.lt_of_lt_of_le h₀ (Nat.le_add_right ..)
      exact (place_bound _ _ _ rest h₁).trans ((place_bound _ _ _ rest h₀).trans (place_bound _ _ _ rest h₀).symm)
    · by_cases h₁ : m < 0 + d.sites + e.sites
      · have h₂ : m < 0 + (Tm.letS d e).sites := by rw [hn]; exact h₁
        exact (place_bound _ _ _ rest h₂).trans ((place_body _ _ _ rest h₀).trans
          ((place_body _ _ _ rest h₀).trans (place_bound _ _ _ rest h₁)).symm)
      · have h₂ : ¬ m < 0 + (Tm.letS d e).sites := by rw [hn]; exact h₁
        refine (place_body _ _ _ rest h₂).trans (Eq.trans ?_
          ((place_body _ _ _ rest h₀).trans (place_body _ _ _ rest h₁)).symm)
        rw [hn]
        exact (place_wk (.cons (b := .shared c) () .nil) t (.cons (b := .shared a) () .nil) _ _ _).symm

/-- **One environment decides all.** `k` is a place that neither piece has. The tests of step REP5 for the type of the
result, finitely many, run with `false <|> true` at `k` for `x`, and they don't ask for `x`. They pass if and only if
the two pieces agree **in every closed environment `d` and under every client `t`**, which may ask for `x` too: with
the result shared, and with the piece run at each use. -/
theorem every_environment (hk : Tm.Avoids k e = true) (hk' : Tm.Avoids k e' = true) :
    (∀ t ∈ tests a, Agree (.letS (.letS (coinAt k) e) t.2) (.letS (.letS (coinAt k) e') t.2)) ↔
    (∀ (d : Tm [] .bit) {b : Ty} (t : Tm [.shared a, .shared .bit] b),
      Agree (.letS d (.letS e t)) (.letS d (.letS e' t))) ∧
    (∀ (d : Tm [] .bit) {b : Ty} (t : Tm [.code a, .shared .bit] b),
      Agree (.letS d (.letN e t)) (.letS d (.letN e' t))) := by
  constructor
  · intro h
    have h := tested_tests.mpr h
    exact ⟨fun d _ t => shared_envs hk hk' h d t, fun d _ t => code_envs hk hk' h d t⟩
  · exact fun h t _ => (assoc_agree _ e t.2).trans ((h.1 _ _).trans (assoc_agree _ e' t.2).symm)

end Envs

/-- **One test for a piece that gives a bit**: to run it with a coin of its own for `x`. -/
theorem one_test {k : Nat} {e e' : Tm [.shared .bit] .bit} (hk : Tm.Avoids k e = true) (hk' : Tm.Avoids k e' = true) :
    Agree (.letS (coinAt k) e) (.letS (coinAt k) e') ↔
    (∀ (d : Tm [] .bit) {b : Ty} (t : Tm [.shared .bit, .shared .bit] b),
      Agree (.letS d (.letS e t)) (.letS d (.letS e' t))) ∧
    (∀ (d : Tm [] .bit) {b : Ty} (t : Tm [.code .bit, .shared .bit] b),
      Agree (.letS d (.letN e t)) (.letS d (.letN e' t))) := by
  refine Iff.trans ?_ (every_environment hk hk')
  refine (agree_shared (.hole (a := .bit)) _ _).symm.trans ⟨fun h t ht => ?_, fun h => h ⟨_, tup .bit []⟩ ?_⟩
  · cases List.mem_singleton.mp ht
    exact h
  · exact List.mem_singleton.mpr rfl

end Cleap.Trace.Obs
