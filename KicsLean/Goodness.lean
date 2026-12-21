import KicsLean.Completeness
theorem CleapLibraryModule.KicsLean.Goodness.runtime : True := trivial

/-!
# KicsLean.Goodness: G9 for the unifiers and goodness of lifted functions (step 2d)

Step 2c proved C1, W3, S3 and E for *good* programs (`N.L.Good`, `Bool.L.Good`): scoped
terms (G10) whose guards carry bindings that are well-scoped along the maps they build
(G9, `GuardOK`). This module discharges that hypothesis for programs built from the
hand-lifted functions (doc/TASK-2d.md, parts 3 and 4):

* **Scope monotonicity.** Goodness survives extending the scope (`N.L.Good.mono`).
* **Maps only gain decisions.** A well-scoped extension of a well-scoped map keeps every
  decision (`DecisionMap.decision_extends`), because canonicalising in the larger map
  commutes with canonicalising in the smaller one (`DecisionMap.canonF_extends`). A
  successful `ctor` binding decides its ID (`DecisionMap.addBind_ctor_decides`).
* **G1, G2** (`N.L.unify_good`, `Bool.L.unify_good`): the unifiers turn good arguments
  into a good result. Their guards' bindings are parent first, so each binding is
  reachable in every map that the earlier ones build (H2).
* **P1**: every hand-lifted function at `N.L` and `Bool.L` maps good arguments to a good
  result, at every fuel.
-/

namespace KicsLean

open DecisionMap

/-! ## Scope monotonicity -/

/-- `Γ` is contained in `Γ'`. -/
def Scope.Incl (Γ Γ' : Scope) : Prop := ∀ e ∈ Γ, e ∈ Γ'

theorem Scope.Incl.refl (Γ : Scope) : Scope.Incl Γ Γ := fun _ h => h

theorem Scope.Incl.cons {Γ Γ' : Scope} (h : Scope.Incl Γ Γ') (e : ID × Nat) :
    Scope.Incl (e :: Γ) (e :: Γ') := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h x hx)

theorem Scope.Incl.cons_right {Γ Γ' : Scope} (h : Scope.Incl Γ Γ') (e : ID × Nat) :
    Scope.Incl Γ (e :: Γ') := fun x hx => List.mem_cons_of_mem _ (h x hx)

theorem Scope.Incl.trans {Γ₁ Γ₂ Γ₃ : Scope} (h₁ : Scope.Incl Γ₁ Γ₂) (h₂ : Scope.Incl Γ₂ Γ₃) :
    Scope.Incl Γ₁ Γ₃ := fun x hx => h₂ x (h₁ x hx)

theorem Scope.Incl.extend {Γ Γ' : Scope} (h : Scope.Incl Γ Γ') (b : ID × Decision) :
    Scope.Incl (Γ.extend b) (Γ'.extend b) := by
  obtain ⟨i, d⟩ := b
  cases d with
  | ctor k a => exact h.cons _
  | alias _ => exact h

theorem Scope.Incl.extend_right {Γ Γ' : Scope} (h : Scope.Incl Γ Γ') (b : ID × Decision) :
    Scope.Incl Γ (Γ'.extend b) := by
  obtain ⟨i, d⟩ := b
  cases d with
  | ctor k a => exact h.cons_right _
  | alias _ => exact h

theorem InScope.mono_incl {Γ Γ' : Scope} (h : Scope.Incl Γ Γ') : ∀ {i : ID}, InScope Γ i → InScope Γ' i
  | .prog _, _ => trivial
  | .arg _ _, ⟨hp, a, hm, ht⟩ => ⟨InScope.mono_incl h hp, a, h _ hm, ht⟩

theorem BindsScoped.mono_incl : ∀ (bs : Binds) {Γ Γ' : Scope}, Scope.Incl Γ Γ' →
    BindsScoped Γ bs → BindsScoped Γ' bs
  | [], _, _, _, _ => trivial
  | (_, _) :: bs, _, _, h, ⟨hi, hj, hbs⟩ =>
    ⟨InScope.mono_incl h hi, fun j hd => InScope.mono_incl h (hj j hd), BindsScoped.mono_incl bs (h.extend _) hbs⟩

theorem Constraint.Scoped.mono {Γ Γ' : Scope} (h : Scope.Incl Γ Γ') :
    ∀ {c : Constraint}, c.Scoped Γ → c.Scoped Γ'
  | .bind bs, hc => BindsScoped.mono_incl bs h hc
  | .atom _, _ => trivial

theorem ScopeIn.anti_incl {D : DecisionMap} {Γ Γ' : Scope} (h : Scope.Incl Γ Γ') (hΓ : ScopeIn D Γ') :
    ScopeIn D Γ := fun p a hm => hΓ p a (h _ hm)

theorem GuardOK.mono_incl {Γ Γ' : Scope} (h : Scope.Incl Γ Γ') {c : Constraint} (hc : GuardOK Γ c) :
    GuardOK Γ' c :=
  ⟨Constraint.Scoped.mono h hc.1, fun bs he D hD hΓ => hc.2 bs he D hD (ScopeIn.anti_incl h hΓ)⟩

theorem N.L.Good.mono {Γ : Scope} {t : N.L} (ht : N.L.Good Γ t) :
    ∀ {Γ' : Scope}, Scope.Incl Γ Γ' → N.L.Good Γ' t := by
  induction ht with
  | zero => intro _ _; exact .zero
  | succ _ ih => intro _ h; exact .succ (ih h)
  | choice hi _ ih => intro _ h; exact .choice (InScope.mono_incl h hi) fun k a hk => ih k a hk (h.cons _)
  | fail => intro _ _; exact .fail
  | hole hi => intro _ h; exact .hole (InScope.mono_incl h hi)
  | guard hc _ ih => intro _ h; exact .guard (hc.mono_incl h) (ih h)
  | cut => intro _ _; exact .cut

theorem Bool.L.Good.mono {Γ : Scope} {t : Bool.L} (ht : Bool.L.Good Γ t) :
    ∀ {Γ' : Scope}, Scope.Incl Γ Γ' → Bool.L.Good Γ' t := by
  induction ht with
  | false => intro _ _; exact .false
  | true => intro _ _; exact .true
  | choice hi _ ih => intro _ h; exact .choice (InScope.mono_incl h hi) fun k a hk => ih k a hk (h.cons _)
  | fail => intro _ _; exact .fail
  | hole hi => intro _ h; exact .hole (InScope.mono_incl h hi)
  | guard hc _ ih => intro _ h; exact .guard (hc.mono_incl h) (ih h)
  | cut => intro _ _; exact .cut

/-! ## Maps only gain decisions -/

namespace DecisionMap

/-- Canonicalising in a smaller map first changes nothing in a well-scoped larger one. -/
theorem canonF_extends {D D' : DecisionMap} (hD' : D'.WellScoped) (hsub : ∀ e ∈ D, e ∈ D') :
    ∀ f x, D'.canon (D.canonF f x) = D'.canon x := by
  intro f
  induction f with
  | zero => intro x; rfl
  | succ f ih =>
    intro x
    show D'.canon (D.canonStep (D.canonF f) x) = D'.canon x
    induction x with
    | prog p =>
      show D'.canon (D.canonLook (D.canonF f) (.prog p)) = _
      unfold canonLook
      split
      · rename_i j hj
        rw [ih j]
        exact (canon_alias hD' (hsub _ (lookup_mem hj))).symm
      · rfl
    | arg t i ihx =>
      show D'.canon (D.canonLook (D.canonF f) (.arg t (D.canonStep (D.canonF f) i))) = _
      have cong : ∀ z, D'.canon z = D'.canon i → D'.canon (.arg t z) = D'.canon (.arg t i) := by
        intro z hz
        rw [canon_arg t z, canon_arg t i, hz]
      unfold canonLook
      split
      · rename_i j hj
        rw [ih j, ← canon_alias hD' (hsub _ (lookup_mem hj))]
        exact cong _ ihx
      · exact cong _ ihx

theorem canon_extends {D D' : DecisionMap} (hD' : D'.WellScoped) (hsub : ∀ e ∈ D, e ∈ D')
    (x : ID) : D'.canon (D.canon x) = D'.canon x := by
  rw [canon_eq (D := D)]; exact canonF_extends hD' hsub _ x

/-- A well-scoped extension of a well-scoped map keeps every decision. -/
theorem decision_extends {D D' : DecisionMap} (hD : D.WellScoped) (hD' : D'.WellScoped)
    (hsub : ∀ e ∈ D, e ∈ D') {p : ID} {k a : Nat} (h : D.decision p = some (.ctor k a)) :
    D'.decision p = some (.ctor k a) := by
  simp only [decision] at h ⊢
  have hm := lookup_mem h
  have hfix : D'.canon (D.canon p) = D.canon p :=
    canon_fix hD' (ScopedIn.mono hsub (hD.keys _ hm))
      (by rw [lookup_of_mem hD'.nodup (hsub _ hm)]; simp)
  rw [← canon_extends hD' hsub p, hfix]
  exact lookup_of_mem hD'.nodup (hsub _ hm)

theorem Reach.extends {D D' : DecisionMap} (hD : D.WellScoped) (hD' : D'.WellScoped)
    (hsub : ∀ e ∈ D, e ∈ D') : ∀ {x : ID}, D.Reach [] x → D'.Reach [] x
  | .prog _, _ => trivial
  | .arg _ _, ⟨hp, h⟩ => by
    refine ⟨Reach.extends hD hD' hsub hp, ?_⟩
    rcases h with ⟨k, a, hd, ht⟩ | ⟨a, hm, _⟩
    · exact .inl ⟨k, a, decision_extends hD hD' hsub hd, ht⟩
    · simp at hm

theorem Extends.sub {D D' : DecisionMap} (h : Extends D' D) : ∀ e ∈ D, e ∈ D' := by
  obtain ⟨E, rfl⟩ := h; exact fun e he => List.mem_append_right _ he

/-- A successful `ctor` binding decides its ID. -/
theorem addBind_ctor_decides {D D₁ : DecisionMap} (hD : D.WellScoped) {i : ID} {k a : Nat}
    (hi : D.Reach [] i) (h : D.addBind (i, .ctor k a) = some D₁) :
    D₁.decision i = some (.ctor k a) := by
  have hD₁ := (step_ctor hD hi).ws D₁ h
  have hci := Reach.scoped_canon hD rfl hi
  simp only [addBind] at h
  split at h
  · rename_i hl
    cases h
    have hsub : ∀ e ∈ D, e ∈ (D.canon i, Decision.ctor k a) :: D :=
      fun e he => List.mem_cons_of_mem _ he
    simp only [decision]
    rw [← canon_extends hD₁ hsub i,
      canon_fix hD₁ (ScopedIn.mono hsub hci) (by simp [lookup, List.lookup])]
    simp [lookup, List.lookup]
  · rename_i k' a' hl
    split at h
    · rename_i hka
      cases h
      obtain ⟨rfl, rfl⟩ := hka
      exact hl
    · cases h
  · cases h

/-- The scope after a binding list: `Γ`, extended by its `ctor` bindings in order. -/
def extendAll (Γ : Scope) (bs : Binds) : Scope := bs.foldl Scope.extend Γ

/-- After well-scoped bindings, the map decides the extended scope. -/
theorem ScopeIn.addBinds : ∀ (bs : Binds) {D D'' : DecisionMap} {Γ : Scope}, D.WellScoped →
    BindsWS' D bs → ScopeIn D Γ → D.addBinds bs = some D'' → ScopeIn D'' (extendAll Γ bs)
  | [], D, D'', Γ, _, _, hΓ, h => by
    simp only [DecisionMap.addBinds, Option.some.injEq] at h; subst h; exact hΓ
  | (i, d) :: bs, D, D'', Γ, hD, ⟨hb, hbs⟩, hΓ, h => by
    simp only [DecisionMap.addBinds] at h
    split at h
    · rename_i D₁ h₁
      have hD₁ := (step_spec hD hb).ws D₁ h₁
      have hsub := Extends.sub (addBind_extends h₁)
      refine ScopeIn.addBinds bs hD₁ (hbs D₁ h₁) ?_ h
      intro p a hm
      cases d with
      | alias j =>
        obtain ⟨k, hk⟩ := hΓ p a hm
        exact ⟨k, decision_extends hD hD₁ hsub hk⟩
      | ctor k' a' =>
        rcases List.mem_cons.mp hm with he | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          exact ⟨k', addBind_ctor_decides hD hb.1 h₁⟩
        · obtain ⟨k, hk⟩ := hΓ p a hm
          exact ⟨k, decision_extends hD hD₁ hsub hk⟩
    · cases h

theorem BindsWS'.snoc : ∀ (bs : Binds) {D : DecisionMap} {b : ID × Decision}, BindsWS' D bs →
    (∀ D'', D.addBinds bs = some D'' → D''.BindOK b) → BindsWS' D (bs ++ [b])
  | [], D, b, _, h => ⟨h D rfl, fun _ _ => trivial⟩
  | b₀ :: bs, D, b, ⟨h₀, hbs⟩, h => by
    refine ⟨h₀, fun D₁ h₁ => BindsWS'.snoc bs (hbs D₁ h₁) fun D'' h'' => h D'' ?_⟩
    simp only [DecisionMap.addBinds, h₁, h'']

end DecisionMap

theorem BindsScoped.snoc : ∀ (bs : Binds) {Γ : Scope} {i : ID} {d : Decision},
    BindsScoped Γ bs → InScope (extendAll Γ bs) i →
    (∀ j, d = .alias j → InScope (extendAll Γ bs) j) → BindsScoped Γ (bs ++ [(i, d)])
  | [], _, _, _, _, hi, hj => ⟨hi, hj, trivial⟩
  | (_, _) :: bs, _, _, _, ⟨h₁, h₂, h₃⟩, hi, hj => ⟨h₁, h₂, BindsScoped.snoc bs h₃ hi hj⟩

theorem extendAll_sub : ∀ (bs : Binds) {Γ Γ' : Scope}, Scope.Incl Γ Γ' →
    Scope.Incl (extendAll Γ bs) (extendAll Γ' bs)
  | [], _, _, h => h
  | b :: bs, _, _, h => extendAll_sub bs (h.extend b)

theorem sub_extendAll : ∀ (bs : Binds) (Γ : Scope), Scope.Incl Γ (extendAll Γ bs)
  | [], Γ => Scope.Incl.refl Γ
  | b :: bs, Γ => ((Scope.Incl.refl Γ).extend_right b).trans (sub_extendAll bs _)

/-! ## Collected bindings (H2)

The unifiers collect bindings newest first and emit `bind bs.reverse`. `BindsOK Γ bs`
says that this guard is `GuardOK` in the scope `Γ`; `post Γ bs` is the scope after the
bindings, in which the next binding's IDs must lie. -/

/-- The guard of the collected bindings `bs` is `GuardOK` in `Γ`. -/
def BindsOK (Γ : Scope) (bs : Binds) : Prop := GuardOK Γ (.bind bs.reverse)

/-- The scope after the collected bindings. -/
def post (Γ : Scope) (bs : Binds) : Scope := extendAll Γ bs.reverse

theorem BindsOK.nil (Γ : Scope) : BindsOK Γ [] :=
  ⟨trivial, fun bs he _ _ _ => by cases he; trivial⟩

theorem BindsOK.mono {Γ Γ' : Scope} (h : Scope.Incl Γ Γ') {bs : Binds} (hb : BindsOK Γ bs) :
    BindsOK Γ' bs := GuardOK.mono_incl h hb

theorem post_mono {Γ Γ' : Scope} (h : Scope.Incl Γ Γ') (bs : Binds) :
    Scope.Incl (post Γ bs) (post Γ' bs) := extendAll_sub _ h

/-- One more binding whose IDs lie in the scope after the earlier ones keeps the guard
good: this is H2's "parent first". -/
theorem BindsOK.cons {Γ : Scope} {bs : Binds} (hb : BindsOK Γ bs) {i : ID} {d : Decision}
    (hi : InScope (post Γ bs) i) (hj : ∀ j, d = .alias j → InScope (post Γ bs) j) :
    BindsOK Γ ((i, d) :: bs) := by
  simp only [BindsOK, List.reverse_cons]
  refine ⟨BindsScoped.snoc _ hb.1 hi hj, fun bs' he D hD hΓ => ?_⟩
  cases he
  have hws := hb.2 _ rfl D hD hΓ
  refine BindsWS'.snoc _ hws fun D'' h'' => ?_
  have hD'' := addBinds_wellScoped hD hws h''
  have hΓ'' := ScopeIn.addBinds _ hD hws hΓ h''
  exact ⟨InScope.reach hΓ'' hi, fun j hd => InScope.reach hΓ'' (hj j hd)⟩

/-- `post` after a `ctor` binding scopes its argument holes. -/
theorem post_cons_ctor (Γ : Scope) (bs : Binds) (i : ID) (k a : Nat) :
    (i, a) ∈ post Γ ((i, .ctor k a) :: bs) := by
  simp only [post, List.reverse_cons, extendAll, List.foldl_append, List.foldl_cons,
    List.foldl_nil, Scope.extend]
  exact List.mem_cons_self

theorem post_cons_sub (Γ : Scope) (bs : Binds) (b : ID × Decision) :
    Scope.Incl (post Γ bs) (post Γ (b :: bs)) := by
  simp only [post, List.reverse_cons, extendAll, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  exact (Scope.Incl.refl _).extend_right b

theorem sub_post (Γ : Scope) (bs : Binds) : Scope.Incl Γ (post Γ bs) := sub_extendAll _ _

/-! ## G1, G2: the unifiers are good (H2) -/

/-- A unification continuation is good: given a good guard of collected bindings in any
larger scope, it returns a good term there. -/
def KOK (Γ : Scope) (k : UnifyK) : Prop :=
  ∀ Γ' bs', Scope.Incl Γ Γ' → BindsOK Γ' bs' → Bool.L.Good Γ' (k bs')

theorem KOK.mono {Γ Γ' : Scope} {k : UnifyK} (hk : KOK Γ k) (h : Scope.Incl Γ Γ') : KOK Γ' k :=
  fun Γ'' bs' h' hb => hk Γ'' bs' (h.trans h') hb

theorem unify.done_good (g : ID) (Γ : Scope) : KOK Γ (unify.done g) := by
  intro Γ' bs' _ hb
  unfold unify.done
  split
  · exact .true
  · exact .guard hb .true

/-- Extending the scope by a choice. -/
theorem Scope.Incl.choice (Γ : Scope) (e : ID × Nat) : Scope.Incl Γ (e :: Γ) :=
  (Scope.Incl.refl Γ).cons_right e

namespace N.L

theorem bindK_good {Γ : Scope} {b : N.L} (hb : N.L.Good Γ b) :
    ∀ {i : ID} {bs : Binds} {k : UnifyK}, BindsOK Γ bs → InScope (post Γ bs) i → KOK Γ k →
      Bool.L.Good Γ (N.L.bindK i b bs k) := by
  induction hb with
  | @zero Γ =>
    intro i bs k hbs hi hk
    exact hk Γ _ (.refl _) (hbs.cons hi (fun _ h => by cases h))
  | @succ Γ x _ ih =>
    intro i bs k hbs hi hk
    exact ih (hbs.cons hi (fun _ h => by cases h))
      ⟨InScope.mono_incl (post_cons_sub _ _ _) hi, 1, post_cons_ctor _ _ _ _ _, Nat.zero_lt_one⟩ hk
  | @choice Γ j ars alts hj _ ih =>
    intro i bs k hbs hi hk
    exact .choice hj fun q a hq => ih q a hq (hbs.mono (.choice _ _))
      (InScope.mono_incl (post_mono (.choice _ _) bs) hi) (hk.mono (.choice _ _))
  | fail => intro _ _ _ _ _ _; exact .fail
  | @hole Γ j hj =>
    intro i bs k hbs hi hk
    simp only [N.L.bindK]
    split
    · exact hk Γ bs (.refl _) hbs
    · exact hk Γ _ (.refl _) (hbs.cons hi fun j' h => by
        cases h; exact InScope.mono_incl (sub_post Γ bs) hj)
  | guard hc _ ih =>
    intro i bs k hbs hi hk
    exact .guard hc (ih hbs hi hk)
  | cut => intro _ _ _ _ _ _; exact .cut

theorem unifyZero_good {Γ : Scope} {b : N.L} (hb : N.L.Good Γ b) :
    ∀ {bs : Binds} {k : UnifyK}, BindsOK Γ bs → KOK Γ k →
      Bool.L.Good Γ (N.L.unifyZero b bs k) := by
  induction hb with
  | @zero Γ => intro bs k hbs hk; exact hk Γ bs (.refl _) hbs
  | succ _ _ => intro _ _ _ _; exact .fail
  | @choice Γ j ars alts hj _ ih =>
    intro bs k hbs hk
    exact .choice hj fun q a hq => ih q a hq (hbs.mono (.choice _ _)) (hk.mono (.choice _ _))
  | fail => intro _ _ _ _; exact .fail
  | @hole Γ j hj =>
    intro bs k hbs hk
    exact hk Γ _ (.refl _) (hbs.cons (InScope.mono_incl (sub_post Γ bs) hj) (fun _ h => by cases h))
  | guard hc _ ih => intro bs k hbs hk; exact .guard hc (ih hbs hk)
  | cut => intro _ _ _ _; exact .cut

theorem unifySucc_good {rec : N.L → Binds → UnifyK → Bool.L} {a : N.L} {Γ : Scope}
    {b : N.L} (hb : N.L.Good Γ b) :
    (∀ Γ' b bs k, Scope.Incl Γ Γ' → N.L.Good Γ' b → BindsOK Γ' bs → KOK Γ' k →
      Bool.L.Good Γ' (rec b bs k)) → N.L.Good Γ a →
    ∀ {bs : Binds} {k : UnifyK}, BindsOK Γ bs → KOK Γ k →
      Bool.L.Good Γ (N.L.unifySucc rec a b bs k) := by
  induction hb with
  | zero => intro _ _ _ _ _ _; exact .fail
  | @succ Γ x hx _ =>
    intro hrec _ bs k hbs hk
    exact hrec Γ x bs k (.refl _) hx hbs hk
  | @choice Γ j ars alts hj _ ih =>
    intro hrec ha bs k hbs hk
    exact .choice hj fun q c hq => ih q c hq
      (fun Γ' b bs k h => hrec Γ' b bs k ((Scope.Incl.choice Γ _).trans h))
      (ha.mono (.choice _ _)) (hbs.mono (.choice _ _)) (hk.mono (.choice _ _))
  | fail => intro _ _ _ _ _ _; exact .fail
  | @hole Γ j hj =>
    intro _ ha bs k hbs hk
    exact bindK_good (.succ ha) hbs (InScope.mono_incl (sub_post Γ bs) hj) hk
  | guard hc _ ih =>
    intro hrec ha bs k hbs hk
    exact .guard hc (ih hrec ha hbs hk)
  | cut => intro _ _ _ _ _ _; exact .cut

theorem unifyK_good {Γ : Scope} {a : N.L} (ha : N.L.Good Γ a) :
    ∀ {Γ' : Scope}, Scope.Incl Γ Γ' → ∀ {b : N.L} {bs : Binds} {k : UnifyK},
      N.L.Good Γ' b → BindsOK Γ' bs → KOK Γ' k → Bool.L.Good Γ' (N.L.unifyK a b bs k) := by
  induction ha with
  | zero => intro _ _ _ _ _ hb hbs hk; exact unifyZero_good hb hbs hk
  | @succ Γ x hx ih =>
    intro Γ' h b bs k hb hbs hk
    exact unifySucc_good hb (fun Γ'' b bs k h' hb' hbs' hk' => ih (h.trans h') hb' hbs' hk')
      (hx.mono h) hbs hk
  | @choice Γ i ars alts hi _ ih =>
    intro Γ' h b bs k hb hbs hk
    exact .choice (InScope.mono_incl h hi) fun q c hq => ih q c hq (h.cons _)
      (hb.mono (.choice _ _)) (hbs.mono (.choice _ _)) (hk.mono (.choice _ _))
  | fail => intro _ _ _ _ _ _ _ _; exact .fail
  | @hole Γ i hi =>
    intro Γ' h b bs k hb hbs hk
    exact bindK_good hb hbs (InScope.mono_incl (Scope.Incl.trans h (sub_post Γ' bs)) hi) hk
  | guard hc _ ih =>
    intro Γ' h b bs k hb hbs hk
    exact .guard (hc.mono_incl h) (ih h hb hbs hk)
  | cut => intro _ _ _ _ _ _ _ _; exact .cut

/-- **G1.** `a =:= b` on `N.L` is good when `a` and `b` are: every guard it emits carries
bindings that are well-scoped along the maps they build, in every well-scoped map that
decides the guard's context (H2). -/
theorem unify_good (s : Supply) {Γ : Scope} {a b : N.L} (ha : N.L.Good Γ a)
    (hb : N.L.Good Γ b) : Bool.L.Good Γ (unify s a b) :=
  unifyK_good ha (.refl _) hb (BindsOK.nil Γ) (unify.done_good _ Γ)

end N.L

namespace Bool.L

theorem bindK_good {Γ : Scope} {b : Bool.L} (hb : Bool.L.Good Γ b) :
    ∀ {i : ID} {bs : Binds} {k : UnifyK}, BindsOK Γ bs → InScope (post Γ bs) i → KOK Γ k →
      Bool.L.Good Γ (Bool.L.bindK i b bs k) := by
  induction hb with
  | @false Γ =>
    intro i bs k hbs hi hk
    exact hk Γ _ (.refl _) (hbs.cons hi (fun _ h => by cases h))
  | @true Γ =>
    intro i bs k hbs hi hk
    exact hk Γ _ (.refl _) (hbs.cons hi (fun _ h => by cases h))
  | @choice Γ j ars alts hj _ ih =>
    intro i bs k hbs hi hk
    exact .choice hj fun q a hq => ih q a hq (hbs.mono (.choice _ _))
      (InScope.mono_incl (post_mono (.choice _ _) bs) hi) (hk.mono (.choice _ _))
  | fail => intro _ _ _ _ _ _; exact .fail
  | @hole Γ j hj =>
    intro i bs k hbs hi hk
    simp only [Bool.L.bindK]
    split
    · exact hk Γ bs (.refl _) hbs
    · exact hk Γ _ (.refl _) (hbs.cons hi fun j' h => by
        cases h; exact InScope.mono_incl (sub_post Γ bs) hj)
  | guard hc _ ih =>
    intro i bs k hbs hi hk
    exact .guard hc (ih hbs hi hk)
  | cut => intro _ _ _ _ _ _; exact .cut

theorem unifyConst_good (c : Nat) {Γ : Scope} {b : Bool.L} (hb : Bool.L.Good Γ b) :
    ∀ {bs : Binds} {k : UnifyK}, BindsOK Γ bs → KOK Γ k →
      Bool.L.Good Γ (Bool.L.unifyConst c b bs k) := by
  induction hb with
  | @false Γ =>
    intro bs k hbs hk
    simp only [Bool.L.unifyConst]
    split
    · exact hk Γ bs (.refl _) hbs
    · exact .fail
  | @true Γ =>
    intro bs k hbs hk
    simp only [Bool.L.unifyConst]
    split
    · exact hk Γ bs (.refl _) hbs
    · exact .fail
  | @choice Γ j ars alts hj _ ih =>
    intro bs k hbs hk
    exact .choice hj fun q a hq => ih q a hq (hbs.mono (.choice _ _)) (hk.mono (.choice _ _))
  | fail => intro _ _ _ _; exact .fail
  | @hole Γ j hj =>
    intro bs k hbs hk
    exact hk Γ _ (.refl _) (hbs.cons (InScope.mono_incl (sub_post Γ bs) hj) (fun _ h => by cases h))
  | guard hc _ ih => intro bs k hbs hk; exact .guard hc (ih hbs hk)
  | cut => intro _ _ _ _; exact .cut

theorem unifyK_good {Γ : Scope} {a : Bool.L} (ha : Bool.L.Good Γ a) :
    ∀ {Γ' : Scope}, Scope.Incl Γ Γ' → ∀ {b : Bool.L} {bs : Binds} {k : UnifyK},
      Bool.L.Good Γ' b → BindsOK Γ' bs → KOK Γ' k →
        Bool.L.Good Γ' (Bool.L.unifyK a b bs k) := by
  induction ha with
  | false => intro _ _ _ _ _ hb hbs hk; exact unifyConst_good 0 hb hbs hk
  | true => intro _ _ _ _ _ hb hbs hk; exact unifyConst_good 1 hb hbs hk
  | @choice Γ i ars alts hi _ ih =>
    intro Γ' h b bs k hb hbs hk
    exact .choice (InScope.mono_incl h hi) fun q c hq => ih q c hq (h.cons _)
      (hb.mono (.choice _ _)) (hbs.mono (.choice _ _)) (hk.mono (.choice _ _))
  | fail => intro _ _ _ _ _ _ _ _; exact .fail
  | @hole Γ i hi =>
    intro Γ' h b bs k hb hbs hk
    exact bindK_good hb hbs (InScope.mono_incl (Scope.Incl.trans h (sub_post Γ' bs)) hi) hk
  | guard hc _ ih =>
    intro Γ' h b bs k hb hbs hk
    exact .guard (hc.mono_incl h) (ih h hb hbs hk)
  | cut => intro _ _ _ _ _ _ _ _; exact .cut

/-- **G2.** `a =:= b` on `Bool.L` is good when `a` and `b` are. -/
theorem unify_good (s : Supply) {Γ : Scope} {a b : Bool.L} (ha : Bool.L.Good Γ a)
    (hb : Bool.L.Good Γ b) : Bool.L.Good Γ (unify s a b) :=
  unifyK_good ha (.refl _) hb (BindsOK.nil Γ) (unify.done_good _ Γ)

end Bool.L

/-! ## P1: the lifted functions are good

For each hand-lifted function at `N.L` and `Bool.L`, at every fuel: good arguments give a
good result (doc/TASK-2d.md, H3). Each body `f.G k` is good when its continuation `k` is
good in every larger scope (narrowing a hole extends the scope by the hole's choice);
the fuel-indexed `f.L` follows by induction on the fuel, since its continuation is
`f.L` at the level below, or `cutK`. -/

/-- A continuation into `N.L` that is good in every scope containing `Γ`. -/
def KGoodN {α : Type} (G : Scope → α → Prop) (Γ : Scope) (k : α → N.L) : Prop :=
  ∀ Γ', Scope.Incl Γ Γ' → ∀ t, G Γ' t → N.L.Good Γ' (k t)

/-- A continuation into `Bool.L` that is good in every scope containing `Γ`. -/
def KGoodB {α : Type} (G : Scope → α → Prop) (Γ : Scope) (k : α → Bool.L) : Prop :=
  ∀ Γ', Scope.Incl Γ Γ' → ∀ t, G Γ' t → Bool.L.Good Γ' (k t)

theorem KGoodN.mono {α : Type} {G : Scope → α → Prop} {Γ Γ' : Scope} {k : α → N.L}
    (hk : KGoodN G Γ k) (h : Scope.Incl Γ Γ') : KGoodN G Γ' k :=
  fun Γ'' h' t ht => hk Γ'' (h.trans h') t ht

theorem KGoodB.mono {α : Type} {G : Scope → α → Prop} {Γ Γ' : Scope} {k : α → Bool.L}
    (hk : KGoodB G Γ k) (h : Scope.Incl Γ Γ') : KGoodB G Γ' k :=
  fun Γ'' h' t ht => hk Γ'' (h.trans h') t ht

theorem cutK_goodN {α : Type} (G : Scope → α → Prop) (Γ : Scope) :
    KGoodN G Γ (cutK : α → N.L) := fun _ _ _ _ => .cut

theorem cutK_goodB {α : Type} (G : Scope → α → Prop) (Γ : Scope) :
    KGoodB G Γ (cutK : α → Bool.L) := fun _ _ _ _ => .cut

/-- Narrowing an `N.L` hole, into `N.L`. -/
theorem N.L.narrow_goodN {Γ : Scope} {i : ID} (hi : InScope Γ i) {k : N.L → N.L}
    (hk : KGoodN N.L.Good Γ k) : N.L.Good Γ (N.L.narrow i k) :=
  N.L.narrow_good hi fun _ x hx => hk _ (.choice _ _) x hx

/-- Narrowing an `N.L` hole, into `Bool.L`. -/
theorem N.L.narrow_goodB {Γ : Scope} {i : ID} (hi : InScope Γ i) {k : N.L → Bool.L}
    (hk : KGoodB N.L.Good Γ k) : Bool.L.Good Γ (N.L.narrow i k) := by
  refine .choice hi fun q a h => ?_
  match q, h with
  | 0, h => cases h; exact hk _ (.choice _ _) _ .zero
  | 1, h =>
    cases h
    exact hk _ (.choice _ _) _
      (.succ (.hole ⟨InScope.cons _ hi, 1, List.mem_cons_self, Nat.zero_lt_one⟩))

/-- Narrowing a `Bool.L` hole, into `Bool.L`. -/
theorem Bool.L.narrow_goodB {Γ : Scope} {i : ID} (hi : InScope Γ i) {k : Bool.L → Bool.L}
    (hk : KGoodB Bool.L.Good Γ k) : Bool.L.Good Γ (Bool.L.narrow i k) :=
  Bool.L.narrow_good hi fun _ x hx => hk _ (.choice _ _) x hx

/-- Narrowing a `Bool.L` hole, into `N.L`. -/
theorem Bool.L.narrow_goodN {Γ : Scope} {i : ID} (hi : InScope Γ i) {k : Bool.L → N.L}
    (hk : KGoodN Bool.L.Good Γ k) : N.L.Good Γ (Bool.L.narrow i k) := by
  refine .choice hi fun q a h => ?_
  match q, h with
  | 0, h => cases h; exact hk _ (.choice _ _) _ .false
  | 1, h => cases h; exact hk _ (.choice _ _) _ .true

/-! ### `not` -/

theorem not.G_good {k : Bool.L → Bool.L} {Γ : Scope} {x : Bool.L} (hx : Bool.L.Good Γ x) :
    KGoodB Bool.L.Good Γ k → Bool.L.Good Γ (not.G k x) := by
  induction hx with
  | false => intro _; exact .true
  | true => intro _; exact .false
  | choice hi _ ih => intro hk; exact .choice hi fun q a hq => ih q a hq (hk.mono (.choice _ _))
  | fail => intro _; exact .fail
  | hole hi => intro hk; exact Bool.L.narrow_goodB hi hk
  | guard hc _ ih => intro hk; exact .guard hc (ih hk)
  | cut => intro _; exact .cut

/-- **P1 for `not`.** -/
theorem not.L_good : ∀ (n : Nat) {Γ : Scope} {x : Bool.L}, Bool.L.Good Γ x →
    Bool.L.Good Γ (not.L n x)
  | 0, Γ, _, hx => not.G_good hx (cutK_goodB _ Γ)
  | n + 1, _, _, hx => not.G_good hx fun _ _ _ ht => not.L_good n ht

/-! ### `add` and `double` -/

theorem add.G_good {y : N.L} {k : N.L → N.L} {Γ : Scope} {x : N.L} (hx : N.L.Good Γ x) :
    N.L.Good Γ y → KGoodN N.L.Good Γ k → N.L.Good Γ (add.G y k x) := by
  induction hx with
  | zero => intro hy _; exact hy
  | succ _ ih => intro hy hk; exact .succ (ih hy hk)
  | choice hi _ ih =>
    intro hy hk
    exact .choice hi fun q a hq => ih q a hq (hy.mono (.choice _ _)) (hk.mono (.choice _ _))
  | fail => intro _ _; exact .fail
  | hole hi => intro _ hk; exact N.L.narrow_goodN hi hk
  | guard hc _ ih => intro hy hk; exact .guard hc (ih hy hk)
  | cut => intro _ _; exact .cut

/-- **P1 for `add`.** -/
theorem add.L_good : ∀ (n : Nat) {Γ : Scope} {x y : N.L}, N.L.Good Γ x → N.L.Good Γ y →
    N.L.Good Γ (add.L n x y)
  | 0, Γ, _, _, hx, hy => add.G_good hx hy (cutK_goodN _ Γ)
  | n + 1, _, _, _, hx, hy =>
    add.G_good hx hy fun _ h _ ht => add.L_good n ht (hy.mono h)

/-- **P1 for `double`.** -/
theorem double.L_good (n : Nat) {Γ : Scope} {x : N.L} (hx : N.L.Good Γ x) :
    N.L.Good Γ (double.L n x) := add.L_good n hx hx

/-! ### `half` -/

theorem half.G_good {k₁ k₂ : N.L → N.L} {Γ : Scope} {x : N.L} (hx : N.L.Good Γ x) :
    KGoodN N.L.Good Γ k₁ → KGoodN N.L.Good Γ k₂ →
      N.L.Good Γ (half.G k₁ k₂ x) ∧ N.L.Good Γ (half₂.G k₁ k₂ x) := by
  induction hx with
  | zero => intro _ _; exact ⟨.zero, .zero⟩
  | succ _ ih =>
    intro h₁ h₂
    have := ih h₁ h₂
    exact ⟨this.2, .succ this.1⟩
  | choice hi _ ih =>
    intro h₁ h₂
    exact ⟨.choice hi fun q a hq => (ih q a hq (h₁.mono (.choice _ _)) (h₂.mono (.choice _ _))).1,
      .choice hi fun q a hq => (ih q a hq (h₁.mono (.choice _ _)) (h₂.mono (.choice _ _))).2⟩
  | fail => intro _ _; exact ⟨.fail, .fail⟩
  | hole hi => intro h₁ h₂; exact ⟨N.L.narrow_goodN hi h₁, N.L.narrow_goodN hi h₂⟩
  | guard hc _ ih =>
    intro h₁ h₂
    exact ⟨.guard hc (ih h₁ h₂).1, .guard hc (ih h₁ h₂).2⟩
  | cut => intro _ _; exact ⟨.cut, .cut⟩

theorem half.L_good' : ∀ (n : Nat) {Γ : Scope} {x : N.L}, N.L.Good Γ x →
    N.L.Good Γ (half.L n x) ∧ N.L.Good Γ (half₂.L n x)
  | 0, Γ, _, hx => half.G_good hx (cutK_goodN _ Γ) (cutK_goodN _ Γ)
  | n + 1, _, _, hx =>
    half.G_good hx (fun _ _ _ ht => (half.L_good' n ht).1) (fun _ _ _ ht => (half.L_good' n ht).2)

/-- **P1 for `half`.** -/
theorem half.L_good (n : Nat) {Γ : Scope} {x : N.L} (hx : N.L.Good Γ x) :
    N.L.Good Γ (half.L n x) := (half.L_good' n hx).1

/-! ### `isZeroSum` -/

theorem isZeroSum.MG_good {k : N.L → Bool.L} {Γ : Scope} {x : N.L} (hx : N.L.Good Γ x) :
    KGoodB N.L.Good Γ k → Bool.L.Good Γ (isZeroSum.MG k x) := by
  induction hx with
  | zero => intro _; exact .true
  | succ _ _ => intro _; exact .false
  | choice hi _ ih => intro hk; exact .choice hi fun q a hq => ih q a hq (hk.mono (.choice _ _))
  | fail => intro _; exact .fail
  | hole hi => intro hk; exact N.L.narrow_goodB hi hk
  | guard hc _ ih => intro hk; exact .guard hc (ih hk)
  | cut => intro _; exact .cut

theorem isZeroSum.M_good : ∀ (n : Nat) {Γ : Scope} {x : N.L}, N.L.Good Γ x →
    Bool.L.Good Γ (isZeroSum.M n x)
  | 0, Γ, _, hx => isZeroSum.MG_good hx (cutK_goodB _ Γ)
  | n + 1, _, _, hx => isZeroSum.MG_good hx fun _ _ _ ht => isZeroSum.M_good n ht

/-- **P1 for `isZeroSum`.** -/
theorem isZeroSum.L_good (n : Nat) {Γ : Scope} {x y : N.L} (hx : N.L.Good Γ x)
    (hy : N.L.Good Γ y) : Bool.L.Good Γ (isZeroSum.L n x y) :=
  isZeroSum.M_good n (add.L_good n hx hy)

/-! ### `ensure`, at `N.L` and at `Bool.L` -/

theorem ensure.G_goodN {x : N.L} {k : Bool.L → N.L} {Γ : Scope} {b : Bool.L}
    (hb : Bool.L.Good Γ b) : N.L.Good Γ x → KGoodN Bool.L.Good Γ k →
      N.L.Good Γ (ensure.G x k b) := by
  induction hb with
  | false => intro _ _; exact .fail
  | true => intro hx _; exact hx
  | choice hi _ ih =>
    intro hx hk
    exact .choice hi fun q a hq => ih q a hq (hx.mono (.choice _ _)) (hk.mono (.choice _ _))
  | fail => intro _ _; exact .fail
  | hole hi => intro _ hk; exact Bool.L.narrow_goodN hi hk
  | guard hc _ ih => intro hx hk; exact .guard hc (ih hx hk)
  | cut => intro _ _; exact .cut

/-- **P1 for `ensure` at `N.L`.** -/
theorem ensure.L_goodN : ∀ (n : Nat) {Γ : Scope} {b : Bool.L} {x : N.L}, Bool.L.Good Γ b →
    N.L.Good Γ x → N.L.Good Γ (ensure.L n b x)
  | 0, Γ, _, _, hb, hx => ensure.G_goodN hb hx (cutK_goodN _ Γ)
  | n + 1, _, _, _, hb, hx =>
    ensure.G_goodN hb hx fun _ h _ ht => ensure.L_goodN n ht (hx.mono h)

theorem ensure.G_goodB {x : Bool.L} {k : Bool.L → Bool.L} {Γ : Scope} {b : Bool.L}
    (hb : Bool.L.Good Γ b) : Bool.L.Good Γ x → KGoodB Bool.L.Good Γ k →
      Bool.L.Good Γ (ensure.G x k b) := by
  induction hb with
  | false => intro _ _; exact .fail
  | true => intro hx _; exact hx
  | choice hi _ ih =>
    intro hx hk
    exact .choice hi fun q a hq => ih q a hq (hx.mono (.choice _ _)) (hk.mono (.choice _ _))
  | fail => intro _ _; exact .fail
  | hole hi => intro _ hk; exact Bool.L.narrow_goodB hi hk
  | guard hc _ ih => intro hx hk; exact .guard hc (ih hx hk)
  | cut => intro _ _; exact .cut

/-- **P1 for `ensure` at `Bool.L`.** -/
theorem ensure.L_goodB : ∀ (n : Nat) {Γ : Scope} {b x : Bool.L}, Bool.L.Good Γ b →
    Bool.L.Good Γ x → Bool.L.Good Γ (ensure.L n b x)
  | 0, Γ, _, _, hb, hx => ensure.G_goodB hb hx (cutK_goodB _ Γ)
  | n + 1, _, _, _, hb, hx =>
    ensure.G_goodB hb hx fun _ h _ ht => ensure.L_goodB n ht (hx.mono h)

/-! ### Primitives -/

theorem coin_goodΓ (Γ : Scope) (s : Supply) : N.L.Good Γ (coin s) := (coin_good s).mono
  (fun _ h => by cases h)

theorem free_goodN (Γ : Scope) (s : Supply) : N.L.Good Γ (free s : N.L) := .hole trivial

theorem free_goodB (Γ : Scope) (s : Supply) : Bool.L.Good Γ (free s : Bool.L) := .hole trivial

theorem ofNat_good (Γ : Scope) : ∀ m, N.L.Good Γ (N.L.ofNat m)
  | 0 => .zero
  | m + 1 => .succ (ofNat_good Γ m)

end KicsLean
