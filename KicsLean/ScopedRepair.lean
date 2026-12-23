import KicsLean.SortedAnswers
theorem CleapLibraryModule.KicsLean.ScopedRepair.runtime : True := trivial

/-!
# Scoped conservation for contexts with products (P1.1, P1.2)

`answers_iff_raw` (`SortedAnswers.lean`) needs `FlatCtx`: its repair sends a product to its
witness, which loses the fields a scoped term reads. This module repairs a product field by
field (`TypeCode.repairT`) and builds the repaired valuation from its roots only
(`repairT`, through `Valuation.ofRoots`), so it is coherent by construction (X2).

The repair cannot keep everything: two IDs of one type code that are equal under `σ` but lie
off the path a scoped term reads may differ after the repair (`Cleap/Tests/ScopedProducts.lean`,
`live_lost`). The lemmas of X3 therefore hold at **live** IDs: those reached from a root through
constructors that fit their type codes (`Live`). A scope whose decisions hold under `σ` and fit the
context (`LiveScope`) has only live IDs in it (`InScope.live`), and that is what a scoped term
reads (X4).

The frozen statements (`repairV`, `Conserves`, `answers_iff_raw`) are untouched.

**X5: why the flat theorem is not the special case.** `answers_iff_raw` asks for `FlatCtx` and
nothing about scope; `answers_iff_raw_scoped` asks for scope and nothing about the context. On a
flat context neither premise implies the other, so neither theorem is an instance of the other.
The repairs differ too: `repairV` repairs every typed ID in place and is coherent only because a
flat context has no field but a successor's, which the repair keeps; `repairT` repairs roots and
reads every argument hole off them, so it is coherent everywhere but agrees with `σ` only at live
IDs. An unscoped term may read a dead ID (`Cleap/Tests/ScopedProducts.lean`, `live_dead`), whose
value `repairT` may change; on a flat context `repairV` keeps a decodable value at every ID, live
or not, which is why the flat theorem needs no scope. Making the flat theorem a corollary would
take a third repair that agrees with `repairV` on flat contexts and with `repairT` at live IDs;
nothing needs it, so it is not built.
-/

namespace KicsLean

/-! ## X2: the product repair -/

/-- Repair a tree at a type code, field by field: numbers and Booleans as `repair` does, a pair
kept with its fields repaired, anything else at a product type code its witness. -/
def TypeCode.repairT : TypeCode → GTerm → GTerm
  | .nat, g => repairNat g
  | .bool, g => repairBool g
  | .prod a b, .app 0 [x, y] => .app 0 [a.repairT x, b.repairT y]
  | .prod a b, _ => (TypeCode.prod a b).witness

theorem TypeCode.repairT_pair (a b : TypeCode) (x y : GTerm) :
    (TypeCode.prod a b).repairT (.app 0 [x, y]) = .app 0 [a.repairT x, b.repairT y] := rfl

/-- A product repair is the witness, or a pair of repaired fields. -/
theorem TypeCode.repairT_prod_cases (a b : TypeCode) (g : GTerm) :
    (TypeCode.prod a b).repairT g = (TypeCode.prod a b).witness ∨
      ∃ x y, g = .app 0 [x, y] ∧ (TypeCode.prod a b).repairT g = .app 0 [a.repairT x, b.repairT y] := by
  match g with
  | .app 0 [x, y] => exact .inr ⟨x, y, rfl, rfl⟩
  | .app 0 [] => exact .inl rfl
  | .app 0 [_] => exact .inl rfl
  | .app 0 (_ :: _ :: _ :: _) => exact .inl rfl
  | .app (_ + 1) _ => exact .inl rfl

/-- **The repair has its type code.** -/
theorem matchesTypeCode_repairT : ∀ (s : TypeCode) (g : GTerm), matchesTypeCode s (s.repairT g) = true
  | .nat, g => matchesTypeCode_repairNat g
  | .bool, g => matchesTypeCode_repairBool g
  | .prod a b, g => by
    rcases TypeCode.repairT_prod_cases a b g with e | ⟨x, y, _, e⟩
    · rw [e]; exact matchesTypeCode_witness _
    · rw [e]
      simp only [matchesTypeCode, Bool.and_eq_true]
      exact ⟨matchesTypeCode_repairT a x, matchesTypeCode_repairT b y⟩

theorem repairNat_of_matches : ∀ {g : GTerm}, matchesTypeCode .nat g = true → repairNat g = g
  | .app 0 [], _ => rfl
  | .app 1 [g], h => by
    show GTerm.app 1 [repairNat g] = _
    rw [repairNat_of_matches (g := g) h]
  | .app 0 (_ :: _), h => by simp [matchesTypeCode] at h
  | .app 1 [], h => by simp [matchesTypeCode] at h
  | .app 1 (_ :: _ :: _), h => by simp [matchesTypeCode] at h
  | .app (_ + 2) _, h => by simp [matchesTypeCode] at h

theorem repairBool_of_matches : ∀ {g : GTerm}, matchesTypeCode .bool g = true → repairBool g = g
  | .app 0 [], _ => rfl
  | .app 1 [], _ => rfl
  | .app 0 (_ :: _), h => by simp [matchesTypeCode] at h
  | .app 1 (_ :: _), h => by simp [matchesTypeCode] at h
  | .app (_ + 2) _, h => by simp [matchesTypeCode] at h

/-- **X3, first part, per term.** The repair fixes a term of its type code. -/
theorem TypeCode.repairT_of_matches : ∀ (s : TypeCode) {g : GTerm}, matchesTypeCode s g = true →
    s.repairT g = g
  | .nat, _, h => repairNat_of_matches h
  | .bool, _, h => repairBool_of_matches h
  | .prod a b, g, h => by
    match g, h with
    | .app 0 [x, y], h =>
      simp only [matchesTypeCode, Bool.and_eq_true] at h
      rw [TypeCode.repairT_pair, TypeCode.repairT_of_matches a h.1, TypeCode.repairT_of_matches b h.2]

/-- **The key lemma.** A constructor of the type code keeps its head under the repair, and each
field is the field's repair at the field's type code. -/
theorem TypeCode.repairT_app {s : TypeCode} {k : Nat} {fs : List TypeCode} (hk : nth s.ctors k = some fs)
    {as : List GTerm} (hlen : fs.length = as.length) :
    ∃ rs, s.repairT (.app k as) = .app k rs ∧ rs.length = as.length ∧
      ∀ t (ht : t < as.length) (hf : t < fs.length), rs[t]? = some (fs[t].repairT as[t]) := by
  cases s with
  | nat =>
    match k, hk with
    | 0, hk =>
      simp [TypeCode.ctors] at hk; subst hk
      match as, hlen with
      | [], _ => exact ⟨[], rfl, rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | 1, hk =>
      simp [TypeCode.ctors] at hk; subst hk
      match as, hlen with
      | [g], _ => exact ⟨[repairNat g], rfl, rfl, fun t ht _ => by match t, ht with | 0, _ => rfl⟩
  | bool =>
    match k, hk with
    | 0, hk =>
      simp [TypeCode.ctors] at hk; subst hk
      match as, hlen with
      | [], _ => exact ⟨[], rfl, rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
    | 1, hk =>
      simp [TypeCode.ctors] at hk; subst hk
      match as, hlen with
      | [], _ => exact ⟨[], rfl, rfl, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  | prod a b =>
    match k, hk with
    | 0, hk =>
      simp [TypeCode.ctors] at hk; subst hk
      match as, hlen with
      | [x, y], _ =>
        exact ⟨[a.repairT x, b.repairT y], rfl, rfl, fun t ht _ => by
          match t, ht with
          | 0, _ => rfl
          | 1, _ => rfl⟩

/-- A legal constructor head survives the repair. -/
theorem TypeCode.repairT_ctorIs {s : TypeCode} {k a : Nat}
    (hok : ∃ fs, nth s.ctors k = some fs ∧ fs.length = a) {g : GTerm} (h : g.ctorIs k a = true) :
    (s.repairT g).ctorIs k a = true := by
  obtain ⟨as, rfl, rfl⟩ := GTerm.ctorIs_iff.mp h
  obtain ⟨fs, hfs, hlen⟩ := hok
  obtain ⟨rs, e, hl, _⟩ := TypeCode.repairT_app hfs hlen
  rw [e]
  exact GTerm.ctorIs_iff.mpr ⟨rs, rfl, hl⟩

/-- The repair at an ID: at its type code where it has one, unchanged elsewhere. -/
def repairAt (S : TypingCtx) (i : ID) (g : GTerm) : GTerm :=
  match typeCodeOf S i with
  | some s => s.repairT g
  | none => g

theorem repairAt_some {S : TypingCtx} {i : ID} {s : TypeCode} (h : typeCodeOf S i = some s) (g : GTerm) :
    repairAt S i g = s.repairT g := by
  unfold repairAt; rw [h]

theorem repairAt_none {S : TypingCtx} {i : ID} (h : typeCodeOf S i = none) (g : GTerm) :
    repairAt S i g = g := by
  unfold repairAt; rw [h]

/-- **The product repair of a valuation**: each root repaired at its type code; every argument
hole read off its repaired root (`Valuation.ofRoots`). -/
def repairT (S : TypingCtx) (σ : Valuation) : Valuation :=
  Valuation.ofRoots fun p => repairAt S (.prog p) (σ (.prog p))

/-- **X2, coherence.** By construction. -/
theorem coherent_repairT (S : TypingCtx) (σ : Valuation) : Coherent (repairT S σ) :=
  Valuation.ofRoots_coherent _

/-- A field of a term of a type code has the field's type code (the default where it has none). -/
theorem matchesTypeCode_child {s0 s : TypeCode} {g : GTerm} (hg : matchesTypeCode s0 g = true) {t : Nat}
    (hs : s0.field t = some s) : matchesTypeCode s (nthD g.args t (.app 0 [])) = true := by
  cases g with
  | app k gs =>
    obtain ⟨fs, hfs, hlen, hargs⟩ := matchesTypeCode_app hg
    by_cases ht : t < gs.length
    · have hf : t < fs.length := hlen ▸ ht
      have e : fs[t] = s := by
        have := TypeCode.field_ctors hfs hf
        rw [hs] at this; exact (Option.some.inj this).symm
      rw [nthD, nth_eq, GTerm.args_app, List.getElem?_eq_getElem ht, Option.getD_some, ← e]
      exact hargs t ht hf
    · rw [nthD, nth_eq, GTerm.args_app, List.getElem?_eq_none (Nat.le_of_not_lt ht), Option.getD_none]
      have hf : ¬ t < fs.length := hlen ▸ ht
      cases s0 with
      | nat => match t, hs with | 0, hs => cases hs; rfl
      | bool => simp [TypeCode.field] at hs
      | prod a b =>
        match k, hfs with
        | 0, hfs =>
          simp [TypeCode.ctors] at hfs; subst hfs
          match t, hs with
          | 0, _ => simp at hf
          | 1, _ => simp at hf

/-- A valuation built from root assignments is well-typed when every data root gets a term of its
type code, for any context (`wellTyped_ofRoots` without `FlatCtx`). -/
theorem wellTyped_ofRootsT {S : TypingCtx} {r : Path → GTerm}
    (hr : ∀ p s, S p = some (.data s) → matchesTypeCode s (r p) = true) :
    WellTypedValuation S (Valuation.ofRoots r) := by
  intro i
  induction i with
  | prog p =>
    intro s h
    have hd : S p = some (.data s) := by
      revert h; simp only [typeCodeOf]; split
      · intro h; cases h; assumption
      · intro h; cases h
    exact hr p s hd
  | arg t i ih =>
    intro s h
    rw [typeCodeOf_arg] at h
    cases hi : typeCodeOf S i with
    | none => rw [hi] at h; cases h
    | some s0 =>
      rw [hi] at h
      exact matchesTypeCode_child (ih s0 hi) h

/-- **X2, well-typedness.** The product repair is well-typed for every context. -/
theorem wellTypedValuation_repairT (S : TypingCtx) (σ : Valuation) : WellTypedValuation S (repairT S σ) := by
  apply wellTyped_ofRootsT
  intro p s h
  have h' : typeCodeOf S (.prog p) = some s := by simp only [typeCodeOf, h]
  rw [repairAt_some h']
  exact matchesTypeCode_repairT s _

/-! ## X3: what the repair keeps, at live IDs -/

/-- `i` is **live** under `σ`: reached from a root through constructors that fit their type codes
in `S`, each step within the arity of its term. -/
def Live (S : TypingCtx) (σ : Valuation) : ID → Prop
  | .prog _ => True
  | .arg t p => Live S σ p ∧ t < (σ p).arity ∧ CtorOK S p (σ p).index (σ p).arity

/-- A scope is **live** under `σ`: every decision in it gives its ID the arity it records, with
a constructor that fits the ID. -/
def LiveScope (S : TypingCtx) (σ : Valuation) (Γ : Scope) : Prop :=
  ∀ i a, (i, a) ∈ Γ → (σ i).arity = a ∧ CtorOK S i (σ i).index a

theorem LiveScope.nil (S : TypingCtx) (σ : Valuation) : LiveScope S σ [] := fun _ _ h => nomatch h

theorem LiveScope.cons {S : TypingCtx} {σ : Valuation} {Γ : Scope} (hΓ : LiveScope S σ Γ) {i : ID} {a : Nat}
    (ha : (σ i).arity = a) (hok : CtorOK S i (σ i).index a) : LiveScope S σ ((i, a) :: Γ) := by
  intro j b hm
  rcases List.mem_cons.mp hm with he | hm
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨ha, hok⟩
  · exact hΓ _ _ hm

/-- **In scope is live.** -/
theorem InScope.live {S : TypingCtx} {σ : Valuation} {Γ : Scope} (hΓ : LiveScope S σ Γ) :
    ∀ {i : ID}, InScope Γ i → Live S σ i
  | .prog _, _ => trivial
  | .arg t p, ⟨hp, a, hm, ht⟩ => by
    obtain ⟨ha, hok⟩ := hΓ _ _ hm
    exact ⟨InScope.live hΓ hp, ha ▸ ht, ha ▸ hok⟩

/-- Coherence, at a known term. -/
theorem coherent_child {σ : Valuation} (hσ : Coherent σ) {p : ID} {k : Nat} {as : List GTerm}
    (e : σ p = .app k as) {t : Nat} (ht : t < as.length) : as[t] = σ (.arg t p) := by
  have h := hσ p t (by rw [e]; exact ht)
  have h2 : (σ p).args[t]? = some (σ (.arg t p)) := by
    rw [List.getElem?_eq_getElem (by rw [e]; exact ht)]; exact congrArg some h
  rw [e, GTerm.args_app, List.getElem?_eq_getElem ht] at h2
  exact Option.some.inj h2

/-- **X3, the repair at a live ID** is the repair of `σ`'s term at the ID's type code. -/
theorem repairT_live {S : TypingCtx} {σ : Valuation} (hσ : Coherent σ) :
    ∀ {i : ID}, Live S σ i → repairT S σ i = repairAt S i (σ i)
  | .prog _, _ => rfl
  | .arg t p, ⟨hp, ht, hok⟩ => by
    have ih := repairT_live hσ hp
    show nthD (repairT S σ p).args t (.app 0 []) = _
    rw [ih]
    unfold CtorOK at hok
    cases hs : typeCodeOf S p with
    | none =>
      rw [hs] at hok
      rw [hok.2] at ht; exact absurd ht (Nat.not_lt_zero _)
    | some s0 =>
      rw [hs] at hok
      obtain ⟨fs, hfs, hlen⟩ := hok
      rw [repairAt_some hs]
      cases e : σ p with
      | app k as =>
        rw [e] at hfs hlen ht
        simp only [GTerm.index_app, GTerm.arity_app] at hfs hlen ht
        have hchild : σ (.arg t p) = as[t] := (coherent_child hσ e ht).symm
        obtain ⟨rs, er, _, hrs⟩ := TypeCode.repairT_app hfs hlen
        have hf : t < fs.length := hlen ▸ ht
        have hc : typeCodeOf S (.arg t p) = some fs[t] := by
          rw [typeCodeOf_arg, hs]; exact TypeCode.field_ctors hfs hf
        rw [er, nthD, nth_eq, GTerm.args_app, hrs t ht hf, Option.getD_some, repairAt_some hc, hchild]

/-- **X3, the repair fixes well-typed valuations** at live IDs. -/
theorem repairT_fix {S : TypingCtx} {σ : Valuation} (hσ : Coherent σ) (hw : WellTypedValuation S σ)
    {i : ID} (hi : Live S σ i) : repairT S σ i = σ i := by
  rw [repairT_live hσ hi]
  cases hs : typeCodeOf S i with
  | none => exact repairAt_none hs _
  | some s => rw [repairAt_some hs]; exact TypeCode.repairT_of_matches s (hw i s hs)

/-- **X3, constructor tests in scope survive the repair.** -/
theorem ctorIs_repairT {S : TypingCtx} {σ : Valuation} (hσ : Coherent σ) {i : ID} (hi : Live S σ i)
    {k a : Nat} (hok : CtorOK S i k a) (h : (σ i).ctorIs k a = true) : (repairT S σ i).ctorIs k a = true := by
  rw [repairT_live hσ hi]
  unfold CtorOK at hok
  cases hs : typeCodeOf S i with
  | none => rw [repairAt_none hs]; exact h
  | some s =>
    rw [hs] at hok
    rw [repairAt_some hs]
    exact TypeCode.repairT_ctorIs hok h

/-- **X3, aliases between live IDs of one type code survive the repair.** -/
theorem alias_repairT {S : TypingCtx} {σ : Valuation} (hσ : Coherent σ) {i j : ID}
    (hi : Live S σ i) (hj : Live S σ j) (hok : AliasOK S i j) (h : σ i = σ j) :
    repairT S σ i = repairT S σ j := by
  obtain ⟨s, hsi, hsj⟩ := hok
  rw [repairT_live hσ hi, repairT_live hσ hj, repairAt_some hsi, repairAt_some hsj, h]

/-! ## X4: scoped conservation -/

/-- A binding list that is scoped, live and typed holds under the repair when it holds. -/
theorem satB_repairT {S : TypingCtx} {σ : Valuation} (hσ : Coherent σ) :
    ∀ {Γ : Scope} {bs : List (ID × Decision)}, LiveScope S σ Γ → BindsScoped Γ bs →
      (∀ b ∈ bs, BindOK S b) → satB σ bs = true → satB (repairT S σ) bs = true
  | _, [], _, _, _, _ => rfl
  | Γ, (i, d) :: bs, hΓ, ⟨hi, hj, hbs⟩, hok, h => by
    have h' : d.holds σ i = true ∧ satB σ bs = true := by
      simpa [satB] using h
    have hok' : ∀ b ∈ bs, BindOK S b := fun b hb => hok b (List.mem_cons_of_mem _ hb)
    have hdi : DecisionOK S i d := hok _ List.mem_cons_self
    simp only [satB, List.all_cons, Bool.and_eq_true]
    cases d with
    | ctor k a =>
      obtain ⟨hk, ha⟩ := holds_ctor h'.1
      have hΓ' : LiveScope S σ (Γ.extend (i, .ctor k a)) :=
        LiveScope.cons hΓ ha (by rw [hk]; exact hdi)
      exact ⟨ctorIs_repairT hσ (hi.live hΓ) hdi h'.1,
        satB_repairT hσ hΓ' hbs hok' h'.2⟩
    | alias j =>
      have e : σ i = σ j := of_decide_eq_true h'.1
      refine ⟨?_, satB_repairT hσ hΓ hbs hok' h'.2⟩
      show decide (repairT S σ i = repairT S σ j) = true
      rw [alias_repairT hσ (hi.live hΓ) ((hj j rfl).live hΓ) hdi e]
      exact decide_eq_true rfl

/-- A typed choice at a live ID chooses the same branch under the repair. -/
theorem choose_repairT {S : TypingCtx} {σ : Valuation} (hσ : Coherent σ) {i : ID} (hi : Live S σ i)
    {ars : List Nat} (hok : ChoiceOK S i ars) {k : Nat} (h : choose σ i ars = some k) :
    choose (repairT S σ) i ars = some k := by
  obtain ⟨hk, ha⟩ := choose_some h
  have hct : (σ i).ctorIs k (σ i).arity = true := by
    rw [← hk]; simp [GTerm.ctorIs]
  have h' := ctorIs_repairT hσ hi (hok _ _ ha) hct
  obtain ⟨as, he, hlen⟩ := GTerm.ctorIs_iff.mp h'
  unfold choose
  rw [he]
  simp only [GTerm.index_app, GTerm.arity_app, hlen]
  rw [ite_eq_left ha]

/-- The scope a taken branch extends to stays live. -/
theorem LiveScope.choose {S : TypingCtx} {σ : Valuation} {Γ : Scope} (hΓ : LiveScope S σ Γ) {i : ID}
    {ars : List Nat} (hok : ChoiceOK S i ars) {k a : Nat} (h : choose σ i ars = some k)
    (ha : nth ars k = some a) : LiveScope S σ ((i, a) :: Γ) := by
  obtain ⟨hk, ha'⟩ := choose_some h
  have e : (σ i).arity = a := Option.some.inj (ha'.symm.trans ha)
  exact hΓ.cons e (by rw [hk]; exact hok _ _ ha)

/-- A scoped typed guard that lets a value through under `σ` lets it through under the repair. -/
theorem gate_repairT {β : Type} {S : TypingCtx} {σ : Valuation} (hσ : Coherent σ) {Γ : Scope}
    (hΓ : LiveScope S σ Γ) {c : Constraint} (hsc : c.Scoped Γ) (hc : ConstraintOK S c)
    {s s' : Sem β} {v : β} (hs : s = .value v → s' = .value v)
    (h : c.gate σ s = .value v) : c.gate (repairT S σ) s' = .value v := by
  cases c with
  | bind bs =>
    simp only [Constraint.gate] at h ⊢
    by_cases hb : (Constraint.bind bs).holds σ = true
    · rw [ite_eq_left hb] at h
      have hb' : (Constraint.bind bs).holds (repairT S σ) = true := satB_repairT hσ hΓ hsc hc hb
      rw [ite_eq_left hb']
      exact hs h
    · rw [ite_eq_right hb] at h; cases h
  | atom _ => cases h

/-- **Scoped conservation for `N.L`.** A typed term, scoped under a live scope, keeps its binding
value under the product repair of a coherent valuation, in every context. -/
theorem N.L.sem_repairT {S : TypingCtx} {σ : Valuation} (hσ : Coherent σ) {Γ : Scope} {t : N.L}
    (hsc : N.L.Scoped Γ t) : LiveScope S σ Γ → N.L.Typed S t → ∀ {v : Nat}, N.L.sem σ t = .value v →
      N.L.sem (repairT S σ) t = .value v := by
  induction hsc with
  | zero => intro _ _ _ h; exact h
  | succ _ ih =>
    intro hΓ ht v h
    cases ht with
    | succ hx =>
    show Sem.map (· + 1) (N.L.sem (repairT S σ) _) = _
    change Sem.map (· + 1) (N.L.sem σ _) = _ at h
    cases hs : N.L.sem σ _ with
    | value u => rw [hs] at h; rw [ih hΓ hx hs]; exact h
    | fail => rw [hs] at h; cases h
    | cut => rw [hs] at h; cases h
  | @choice Γ i ars alts hi _ ih =>
    intro hΓ ht v h
    cases ht with
    | choice hok ha =>
    rw [N.L.sem.eq_3] at h ⊢
    cases hc : choose σ i ars with
    | none => rw [hc] at h; cases h
    | some k =>
      rw [hc] at h
      rw [choose_repairT hσ (hi.live hΓ) hok hc]
      obtain ⟨_, hk⟩ := choose_some hc
      exact ih k _ hk (hΓ.choose hok hc hk) (ha k) h
  | fail => intro _ _ _ h; cases h
  | @hole Γ i hi =>
    intro hΓ ht v h
    cases ht with
    | hole hs =>
    show Sem.ofOption (N.L.decode (repairT S σ i)) = _
    change Sem.ofOption (N.L.decode (σ i)) = _ at h
    cases hd : N.L.decode (σ i) with
    | none => rw [hd] at h; cases h
    | some w =>
      rw [repairT_live hσ (hi.live hΓ), repairAt_some hs]
      show Sem.ofOption (N.L.decode (repairNat (σ i))) = _
      rw [repairNat_of_decode hd, hd]
      rw [hd] at h; exact h
  | guard hc _ ih =>
    intro hΓ ht v h
    cases ht with
    | guard hok hx =>
    change Constraint.gate σ _ (N.L.sem σ _) = _ at h
    exact gate_repairT hσ hΓ hc hok (ih hΓ hx) h
  | cut => intro _ _ _ h; cases h

/-- **Scoped conservation for `Bool.L`.** -/
theorem Bool.L.sem_repairT {S : TypingCtx} {σ : Valuation} (hσ : Coherent σ) {Γ : Scope} {t : Bool.L}
    (hsc : Bool.L.Scoped Γ t) : LiveScope S σ Γ → Bool.L.Typed S t → ∀ {v : Bool},
      Bool.L.sem σ t = .value v → Bool.L.sem (repairT S σ) t = .value v := by
  induction hsc with
  | false => intro _ _ _ h; exact h
  | true => intro _ _ _ h; exact h
  | @choice Γ i ars alts hi _ ih =>
    intro hΓ ht v h
    cases ht with
    | choice hok ha =>
    rw [Bool.L.sem.eq_3] at h ⊢
    cases hc : choose σ i ars with
    | none => rw [hc] at h; cases h
    | some k =>
      rw [hc] at h
      rw [choose_repairT hσ (hi.live hΓ) hok hc]
      obtain ⟨_, hk⟩ := choose_some hc
      exact ih k _ hk (hΓ.choose hok hc hk) (ha k) h
  | fail => intro _ _ _ h; cases h
  | @hole Γ i hi =>
    intro hΓ ht v h
    cases ht with
    | hole hs =>
    show Sem.ofOption (Bool.L.decode (repairT S σ i)) = _
    change Sem.ofOption (Bool.L.decode (σ i)) = _ at h
    cases hd : Bool.L.decode (σ i) with
    | none => rw [hd] at h; cases h
    | some w =>
      rw [repairT_live hσ (hi.live hΓ), repairAt_some hs]
      show Sem.ofOption (Bool.L.decode (repairBool (σ i))) = _
      rw [repairBool_of_decode hd, hd]
      rw [hd] at h; exact h
  | guard hc _ ih =>
    intro hΓ ht v h
    cases ht with
    | guard hok hx =>
    change Constraint.gate σ _ (Bool.L.sem σ _) = _ at h
    exact gate_repairT hσ hΓ hc hok (ih hΓ hx) h
  | cut => intro _ _ _ h; cases h

/-! ## The generic statement -/

/-- **Scoped conservation** for a typed family: a term that is typed and scoped (G10, at the
empty scope) keeps its binding value under the product repair of a coherent valuation, in every
context. -/
class ConservesScoped (α : Type) (β : outParam Type) [NonDet α] [Normalize α] [Semantics α β]
    [TermTyping α β] [Agrees α β] : Prop where
  sem_repairT : ∀ {S : TypingCtx} {σ : Valuation} {t : α} {v : β}, Coherent σ →
    TermTyping.Typed S t → Agrees.Scoped t → Semantics.sem σ t = .value v →
      Semantics.sem (repairT S σ) t = .value v

instance : ConservesScoped N.L Nat :=
  ⟨fun hσ ht hs h => N.L.sem_repairT hσ hs (LiveScope.nil _ _) ht h⟩

instance : ConservesScoped Bool.L Bool :=
  ⟨fun hσ ht hs h => Bool.L.sem_repairT hσ hs (LiveScope.nil _ _) ht h⟩

/-- **`ConservesScoped` by transport**: typedness and scope both read the image. -/
theorem Transport.conservesScoped {α ρ β β' : Type} [NonDet α] [NonDet ρ] [Normalize ρ] [Semantics ρ β']
    [TermTyping ρ β'] [Agrees ρ β'] [ConservesScoped ρ β'] (I : RefIso α ρ) (V : ValIso β β')
    (H : RefHom α ρ I.toRefMaps) :
    @ConservesScoped α β _ (Transport.normalize I.toRefMaps) (Transport.semantics I.toRefMaps V.fwd)
      (Transport.termTyping I V H) (Transport.agrees I V) :=
  @ConservesScoped.mk α β _ (Transport.normalize I.toRefMaps) (Transport.semantics I.toRefMaps V.fwd)
    (Transport.termTyping I V H) (Transport.agrees I V) (fun {S σ t v} hσ ht hs h => by
      show (Semantics.sem (repairT S σ) (I.toRef t)).map V.fwd = .value v
      have h' : (Semantics.sem σ (I.toRef t)).map V.fwd = .value v := h
      cases e : Semantics.sem σ (I.toRef t) with
      | value w =>
        rw [e] at h'
        rw [ConservesScoped.sem_repairT (α := ρ) hσ (show TermTyping.Typed S (I.toRef t) from ht)
          (show Agrees.Scoped (I.toRef t) from hs) e]
        exact h'
      | _ => rw [e] at h'; cases h')

section Generic

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [TermTyping α β] [Agrees α β]
  [ConservesScoped α β]

/-- The premise of scoped conservation, as one bundle (S5 is stated only). -/
structure TypedScoped (S : TypingCtx) (t : α) : Prop where
  typed : TermTyping.Typed S t
  inScope : Agrees.Scoped t

/-- **X4, per fuel.** A coherent success of a typed, scoped run has a coherent well-typed success
for the same value at the same fuel, in every context. -/
theorem wellTyped_success_scoped {S : TypingCtx} {t : α} (ht : TypedScoped (β := β) S t)
    {σ : Valuation} (hσ : Coherent σ) {v : β} (h : Semantics.sem σ t = .value v) :
    ∃ σ', Coherent σ' ∧ WellTypedValuation S σ' ∧ Semantics.sem σ' t = .value v :=
  ⟨repairT S σ, coherent_repairT S σ, wellTypedValuation_repairT S σ,
    ConservesScoped.sem_repairT hσ ht.typed ht.inScope h⟩

/-- **X4.** For a program typed and scoped at every fuel, the well-typed and the raw binding
relations agree, with no condition on the context. -/
theorem answers_iff_raw_scoped {S : TypingCtx} {P : Program α}
    (hT : ∀ n, TypedScoped (β := β) S (P n Supply.root)) (v : β) :
    answers S P v ↔ answersRaw P v := by
  constructor
  · exact answers.raw
  · rintro ⟨n, σ, hσ, h⟩
    obtain ⟨σ', hc, hs, h'⟩ := wellTyped_success_scoped (hT n) hσ h
    exact ⟨n, σ', hc, hs, h'⟩

end Generic

/-! ## Axiom pins -/

/-- info: 'KicsLean.TypeCode.repairT_of_matches' depends on axioms: [propext] -/
#guard_msgs in #print axioms TypeCode.repairT_of_matches
/-- info: 'KicsLean.matchesTypeCode_repairT' depends on axioms: [propext] -/
#guard_msgs in #print axioms matchesTypeCode_repairT
/-- info: 'KicsLean.TypeCode.repairT_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms TypeCode.repairT_app
/-- info: 'KicsLean.coherent_repairT' depends on axioms: [propext] -/
#guard_msgs in #print axioms coherent_repairT
/-- info: 'KicsLean.wellTypedValuation_repairT' depends on axioms: [propext] -/
#guard_msgs in #print axioms wellTypedValuation_repairT
/-- info: 'KicsLean.InScope.live' does not depend on any axioms -/
#guard_msgs in #print axioms InScope.live
/-- info: 'KicsLean.repairT_live' depends on axioms: [propext] -/
#guard_msgs in #print axioms repairT_live
/-- info: 'KicsLean.repairT_fix' depends on axioms: [propext] -/
#guard_msgs in #print axioms repairT_fix
/-- info: 'KicsLean.ctorIs_repairT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ctorIs_repairT
/-- info: 'KicsLean.alias_repairT' depends on axioms: [propext] -/
#guard_msgs in #print axioms alias_repairT
/-- info: 'KicsLean.satB_repairT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms satB_repairT
/-- info: 'KicsLean.choose_repairT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms choose_repairT
/-- info: 'KicsLean.gate_repairT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gate_repairT
/-- info: 'KicsLean.N.L.sem_repairT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms N.L.sem_repairT
/-- info: 'KicsLean.Bool.L.sem_repairT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bool.L.sem_repairT
/-- info: 'KicsLean.Transport.conservesScoped' depends on axioms: [propext] -/
#guard_msgs in #print axioms Transport.conservesScoped
/-- info: 'KicsLean.wellTyped_success_scoped' depends on axioms: [propext] -/
#guard_msgs in #print axioms wellTyped_success_scoped
/-- info: 'KicsLean.answers_iff_raw_scoped' depends on axioms: [propext] -/
#guard_msgs in #print axioms answers_iff_raw_scoped

end KicsLean
