import KicsLean.StoreBuilt
import KicsLean.AltBound
import KicsLean.Legal
theorem CleapLibraryModule.KicsLean.Derive.runtime : True := trivial

/-!
# From semantic success to a finite joint derivation (step S4, Q1: E8, E9)

doc/TASK-S4.md, decision T8, with Fable's design after the brief (recorded in REPORT-S4). A good,
typed term whose joint meaning under `σ` is a value has a finite joint derivation under the same
`σ`, **given two premises on the atoms the σ-path posts**:

* **key consistency** (`KeyCons σ t`): a key is posted with one payload on the σ-path. Goodness and
  typing don't give it (the brief's clash example, K9);
* **root references** (`RootRefs S σ t`): every posted atom refers only to roots of number type.
  Goodness and typing say nothing about an atom's references (`Constraint.Scoped Γ (.atom _)` is
  `True`), and an atom on a Boolean root, on a field, or on a field behind an alias evaluates to a
  value under `semA` and is refused by the search. This premise was not in the brief: E8 and E9 are
  false without it (Fable; escalated to Tim; REPORT-S4).

The path ends by a counting measure: every child of a step adds an entry to the map or the log,
the log stays inside the finite list of posts of the σ-path, and the map's keys stay among the
defined positions, under `σ`, of the finitely many roots the term can name or its posted atoms refer
to (`univRoots`, step S9). No fact of a search is used (T9).

* `RootsIn R D`: every key and alias target of `D` has its root in `R`; kept by `canon` and by
  `addBinds` on bindings rooted in `R` (`ID.root`, `RootsIn`, `canon_root` are in
  `KicsLean.Prepare` since step S9).
* **The universe (step S9, X5).** `univRoots σ t`: the term's roots and the roots of every reference
  of every atom posted on the σ-path. A post may open the parents of its references
  (`preparePost`), so the map gains keys at representatives of their ancestors; the invariant
  `DInv.roots` and the size bound are over this universe, and `RefsLegal` is stated through
  `preparePost`.
* `posF σ f i`: the positions below `i` to depth `f` that `σ` defines; every key of a well-scoped
  map that `σ` satisfies is among them (`map_length_le`).
* `DemandBound`: the per-type laws (`posts`, `roots`), with the `N.L` instance and transport.
* **E8** (`no_refusal`), **E9** (`derivation_of_semA`).
-/

namespace KicsLean

open DecisionMap

/-- What `addBinds` and its helpers do to a map: extend it at the front, keeping the roots. -/
def GrowsIn (R : List Path) (D D' : DecisionMap) : Prop := RootsIn R D' ∧ ∃ l, D' = l ++ D

theorem GrowsIn.refl {R : List Path} {D : DecisionMap} (h : RootsIn R D) : GrowsIn R D D :=
  ⟨h, [], rfl⟩

theorem GrowsIn.trans {R : List Path} {D₁ D₂ D₃ : DecisionMap} (h₁ : GrowsIn R D₁ D₂)
    (h₂ : GrowsIn R D₂ D₃) : GrowsIn R D₁ D₃ := by
  obtain ⟨_, l₁, rfl⟩ := h₁
  obtain ⟨h, l₂, rfl⟩ := h₂
  exact ⟨h, l₂ ++ l₁, by rw [List.append_assoc]⟩

theorem aliasArgs_grows {R : List Path} {rec : DecisionMap → ID → ID → Option DecisionMap}
    (hrec : ∀ D i j D', RootsIn R D → i.root ∈ R → j.root ∈ R → rec D i j = some D' →
      GrowsIn R D D') {ci cj : ID} (hi : ci.root ∈ R) (hj : cj.root ∈ R) :
    ∀ (ts : List Nat) (D D' : DecisionMap), RootsIn R D → aliasArgs rec ci cj ts D = some D' →
      GrowsIn R D D'
  | [], D, D', hD, h => by simp only [aliasArgs] at h; cases h; exact GrowsIn.refl hD
  | t :: ts, D, D', hD, h => by
    simp only [aliasArgs] at h
    split at h
    · rename_i D₁ h₁
      have g₁ := hrec D _ _ D₁ hD (by simpa using hi) (by simpa using hj) h₁
      exact g₁.trans (aliasArgs_grows hrec hi hj ts D₁ D' g₁.1 h)
    · cases h

theorem addAliasF_grows {R : List Path} : ∀ (f : Nat) (D : DecisionMap) (i j : ID) (D' : DecisionMap),
    RootsIn R D → i.root ∈ R → j.root ∈ R → addAliasF f D i j = some D' → GrowsIn R D D'
  | 0, _, _, _, _, _, _, _, h => by simp [addAliasF] at h
  | f + 1, D, i, j, D', hD, hi, hj, h => by
    have hci := canon_root hD hi
    have hcj := canon_root hD hj
    simp only [addAliasF] at h
    split at h
    · cases h; exact GrowsIn.refl hD
    · split at h
      · split at h
        · cases h
        · cases h
          exact ⟨hD.cons hci (fun j' hj' => by cases hj'; exact hcj), [_], rfl⟩
      · split at h
        · cases h
        · cases h
          exact ⟨hD.cons hcj (fun j' hj' => by cases hj'; exact hci), [_], rfl⟩
      · split at h
        · exact aliasArgs_grows (fun D i j D' hD hi hj h => addAliasF_grows f D i j D' hD hi hj h)
            hci hcj _ D D' hD h
        · cases h
      · cases h

/-- Bindings rooted in `R`: each ID and each alias target. -/
def BindsRootsIn (R : List Path) (bs : Binds) : Prop :=
  ∀ e ∈ bs, e.1.root ∈ R ∧ ∀ j, e.2 = .alias j → j.root ∈ R

theorem addBind_grows {R : List Path} {D D' : DecisionMap} {e : ID × Decision}
    (hD : RootsIn R D) (he : e.1.root ∈ R ∧ ∀ j, e.2 = .alias j → j.root ∈ R)
    (h : D.addBind e = some D') : GrowsIn R D D' := by
  obtain ⟨i, d⟩ := e
  cases d with
  | ctor k a =>
    simp only [addBind] at h
    split at h
    · cases h; exact ⟨hD.cons (canon_root hD he.1) (fun _ h => by cases h), [_], rfl⟩
    · split at h
      · cases h; exact GrowsIn.refl hD
      · cases h
    · cases h
  | alias j =>
    simp only [addBind] at h
    exact addAliasF_grows _ D i j D' hD he.1 (he.2 j rfl) h

theorem addBinds_grows {R : List Path} : ∀ {D D' : DecisionMap} {bs : Binds},
    RootsIn R D → BindsRootsIn R bs → D.addBinds bs = some D' → GrowsIn R D D'
  | D, D', [], hD, _, h => by simp only [addBinds] at h; cases h; exact GrowsIn.refl hD
  | D, D', e :: bs, hD, hbs, h => by
    simp only [addBinds] at h
    split at h
    · rename_i D₁ h₁
      have g₁ := addBind_grows hD (hbs e List.mem_cons_self) h₁
      exact g₁.trans (addBinds_grows g₁.1 (fun e' he' => hbs e' (List.mem_cons_of_mem _ he')) h)
    · cases h

/-! ## The defined positions below a root -/

/-- The positions below `i`, to depth `f`, that `σ` defines. -/
def posF (σ : Valuation) : Nat → ID → List ID
  | 0, i => [i]
  | f + 1, i => i :: (List.range (σ i).arity).flatMap fun t => posF σ f (.arg t i)

theorem self_mem_posF (σ : Valuation) : ∀ (f : Nat) (i : ID), i ∈ posF σ f i
  | 0, _ => List.mem_singleton_self _
  | _ + 1, _ => List.mem_cons_self

theorem mem_range_of_lt {t n : Nat} (h : t < n) : t ∈ List.range n := List.mem_range.mpr h

theorem mem_posF_succ (σ : Valuation) (f : Nat) (i j : ID) :
    j ∈ posF σ (f + 1) i ↔ j = i ∨ ∃ t, t < (σ i).arity ∧ j ∈ posF σ f (.arg t i) := by
  rw [posF]
  simp only [List.mem_cons, List.mem_flatMap, List.mem_range]

theorem posF_succ_sub (σ : Valuation) : ∀ (f : Nat) (i j : ID), j ∈ posF σ f i →
    j ∈ posF σ (f + 1) i
  | 0, i, j, h => by
    simp only [posF, List.mem_singleton] at h; subst h; exact self_mem_posF σ _ _
  | f + 1, i, j, h => by
    rw [mem_posF_succ] at h ⊢
    rcases h with h | ⟨t, ht, hj⟩
    · exact .inl h
    · exact .inr ⟨t, ht, posF_succ_sub σ f _ j hj⟩

theorem posF_mono (σ : Valuation) {f f' : Nat} (hf : f ≤ f') {i j : ID} (h : j ∈ posF σ f i) :
    j ∈ posF σ f' i := by
  induction hf with
  | refl => exact h
  | step _ ih => exact posF_succ_sub σ _ _ _ ih

theorem posF_arg (σ : Valuation) : ∀ (f : Nat) (i j : ID) (t : Nat), j ∈ posF σ f i →
    t < (σ j).arity → .arg t j ∈ posF σ (f + 1) i
  | 0, i, j, t, h, ht => by
    simp only [posF, List.mem_singleton] at h; subst h
    rw [mem_posF_succ]
    exact .inr ⟨t, ht, self_mem_posF σ 0 _⟩
  | f + 1, i, j, t, h, ht => by
    rw [mem_posF_succ] at h
    rw [mem_posF_succ]
    rcases h with rfl | ⟨s, hs, hj⟩
    · exact .inr ⟨t, ht, self_mem_posF σ _ _⟩
    · exact .inr ⟨s, hs, posF_arg σ f _ j t hj ht⟩

/-- The depth of an ID below its root. -/
def ID.rootDepth : ID → Nat
  | .prog _ => 0
  | .arg _ i => i.rootDepth + 1

theorem mem_posF_of_defined (σ : Valuation) : ∀ (i : ID), Defined σ i →
    i ∈ posF σ i.rootDepth (.prog i.root)
  | .prog _, _ => self_mem_posF σ 0 _
  | .arg t i, ⟨hi, ht⟩ => posF_arg σ _ _ i t (mem_posF_of_defined σ i hi) ht

theorem sizeOf_lt_of_getElem? : ∀ (g x : GTerm) (t : Nat), g.args[t]? = some x →
    sizeOf x < sizeOf g
  | .app k args, x, t, h => by
    have hm : x ∈ args := List.mem_of_getElem? h
    have h1 : sizeOf x < sizeOf args := List.sizeOf_lt_of_mem hm
    simp only [GTerm.app.sizeOf_spec]
    omega

/-- Under a coherent valuation a defined ID is no deeper than the size of its root's term. -/
theorem depth_lt (σ : Valuation) (hc : Coherent σ) : ∀ (i : ID), Defined σ i →
    i.rootDepth + sizeOf (σ i) ≤ sizeOf (σ (.prog i.root))
  | .prog _, _ => by simp [ID.rootDepth, ID.root]
  | .arg t i, ⟨hi, ht⟩ => by
    have ih := depth_lt σ hc i hi
    have he := hc i t ht
    have hlt : sizeOf (σ (.arg t i)) < sizeOf (σ i) :=
      sizeOf_lt_of_getElem? _ _ t (by rw [← he]; exact List.getElem?_eq_getElem ht)
    simp only [ID.rootDepth, ID.root]
    omega

/-- The universe of keys: the defined positions below each root of `R`, to the depth `F r`. -/
def univ (σ : Valuation) (F : Path → Nat) (R : List Path) : List ID :=
  R.flatMap fun r => posF σ (F r) (.prog r)

theorem mem_univ (σ : Valuation) (hc : Coherent σ) {R : List Path} {i : ID} (hi : Defined σ i)
    (hr : i.root ∈ R) : i ∈ univ σ (fun r => sizeOf (σ (.prog r))) R := by
  simp only [univ, List.mem_flatMap]
  refine ⟨i.root, hr, posF_mono σ ?_ (mem_posF_of_defined σ i hi)⟩
  have := depth_lt σ hc i hi
  omega

theorem map_length_le {σ : Valuation} (hc : Coherent σ) {R : List Path} {D : DecisionMap}
    (hD : D.WellScoped) (hs : σ ⊨ D) (hR : RootsIn R D) :
    D.length ≤ (univ σ (fun r => sizeOf (σ (.prog r))) R).length := by
  have := nodup_length_le (univ σ (fun r => sizeOf (σ (.prog r))) R) hD.nodup (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact mem_univ σ hc (ScopedIn.defined hs (hD.keys e he)) (hR e he).1)
  simpa using this


/-! ## The demands of an `N.L` term -/

/-- The roots of the bindings of a list. -/
def bindsRoots (bs : Binds) : List Path :=
  bs.flatMap fun e => e.1.root :: match e.2 with
    | .alias j => [j.root]
    | .ctor _ _ => []

theorem bindsRoots_in {R : List Path} {bs : Binds} (h : ∀ p ∈ bindsRoots bs, p ∈ R) :
    BindsRootsIn R bs := fun e he => by
  refine ⟨h _ (List.mem_flatMap.mpr ⟨e, he, List.mem_cons_self⟩), fun j hj => ?_⟩
  exact h _ (List.mem_flatMap.mpr ⟨e, he, by rw [hj]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)

theorem checkConstraint_missing_spec {D D' : DecisionMap} {bs : Binds} {j : ID}
    (h : checkConstraint D (.bind bs) = .missing j D') :
    D.addBinds bs = some D' ∧ D'.length ≠ D.length := by
  simp only [checkConstraint] at h
  split at h
  · cases h
  · rename_i D₂ hadd
    split at h
    · cases h
    · rename_i hne
      split at h
      · cases h; exact ⟨hadd, hne⟩
      · cases h

namespace N.L

/-- The roots a term can name in a choice or a binding, over every alternative. -/
def roots : N.L → List Path
  | .zero => []
  | .succ x => roots x
  | .choice i ars alts => i.root :: (List.range ars.length).flatMap fun k => roots (alts k)
  | .fail => []
  | .hole _ => []
  | .guard _ (.bind bs) x => bindsRoots bs ++ roots x
  | .guard _ (.atom _) x => roots x
  | .cut => []

/-- The atoms posted along the σ-path: at a choice the alternative `σ` takes, past an atom only if
it is true. -/
def posts (σ : Valuation) : N.L → List (ID × LinAtom)
  | .succ x => posts σ x
  | .choice i ars alts => match choose σ i ars with
    | some k => posts σ (alts k)
    | none => []
  | .guard _ (.bind _) x => posts σ x
  | .guard g (.atom a) x => (g, a) :: (if a.truth σ then posts σ x else [])
  | _ => []

theorem map_eq_post {f : N.L → N.L} {q : BProbe N.L} {g : ID} {a : LinAtom}
    (h : q.map f = .post g a ∨ q.map f = .clash g a) : q = .post g a ∨ q = .clash g a := by
  cases q <;> simp_all [BProbe.map]

theorem map_eq_post' {γ δ : Type} {f : γ → δ} {q : BProbe γ} {g : ID} {a : LinAtom}
    (h : q.map f = .post g a ∨ q.map f = .clash g a) : q = .post g a ∨ q = .clash g a := by
  cases q <;> simp_all [BProbe.map]

/-- **Posts are on the σ-path**: a post or a clash at a holding branch names an atom of `posts`. -/
theorem posts_mem {σ : Valuation} {b : Branch} (hm : Models σ b.map) (hA : b.log.AllTrue σ)
    {Γ : Scope} {t : N.L} (ht : N.L.Scoped Γ t) : ScopeSat σ Γ → ∀ {g : ID} {a : LinAtom},
    (N.L.bprobe b t = .post g a ∨ N.L.bprobe b t = .clash g a) → (g, a) ∈ posts σ t := by
  induction ht with
  | zero => intro _ _ _ h; simp [N.L.bprobe] at h
  | succ _ ih => intro hΓ _ _ h; exact ih hΓ (map_eq_post h)
  | @choice Γ i ars alts hi _ ih =>
    intro hΓ g a h
    have hdi := hi.defined hΓ
    simp only [N.L.bprobe] at h
    split at h
    · simp at h
    · rename_i d hl
      split at h
      · rename_i k hp
        obtain ⟨hch, a', hars, har⟩ := choose_of_pick hm hdi hl hp
        simp only [posts, hch]
        refine ih k a' hars ?_ h
        intro j c hjc
        rcases List.mem_cons.mp hjc with he | hjc
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact har
        · exact hΓ _ _ hjc
      · simp at h
  | fail => intro _ _ _ h; simp [N.L.bprobe] at h
  | hole _ =>
    intro _ g a h
    simp only [N.L.bprobe] at h
    exact absurd h (by cases N.L.resolve _ _ _ <;> simp [BProbe.lift])
  | @guard Γ g' c x _ _ ih =>
    intro hΓ g a h
    cases c with
    | bind bs =>
      simp only [N.L.bprobe] at h
      split at h
      · exact ih hΓ h
      all_goals simp at h
    | atom a₀ =>
      simp only [N.L.bprobe] at h
      split at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h; exact List.mem_cons_self
      · rename_i a' hl
        split at h
        · rename_i he
          subst he
          have htr : a'.truth σ = true := hA (g', a') (AtomLog.mem_of_lookup hl)
          simp only [posts, htr, ite_true]
          exact List.mem_cons_of_mem _ (ih hΓ h)
        · simp at h; obtain ⟨rfl, rfl⟩ := h; exact List.mem_cons_self
  | cut => intro _ _ _ h; simp [N.L.bprobe] at h

/-- A `need` names a choice whose canonical ID has its root among the term's. -/
theorem need_root {b : Branch} {R : List Path} (hR : RootsIn R b.map) :
    ∀ {t : N.L}, (∀ p ∈ roots t, p ∈ R) → ∀ {c : ID} {ars : List Nat},
      N.L.bprobe b t = .need c ars → c.root ∈ R := by
  intro t
  induction t with
  | zero => intro _ _ _ h; simp [N.L.bprobe] at h
  | succ x ih => intro hs _ _ h; exact ih hs (BProbe.map_eq_need h)
  | choice i ars alts ih =>
    intro hs c ars' h
    simp only [N.L.bprobe] at h
    split at h
    · cases h; exact canon_root hR (hs _ List.mem_cons_self)
    · split at h
      · rename_i d hl k hp
        exact ih k (fun p hp' => hs p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨k, mem_range_of_lt (Decision.pick_lt hp), hp'⟩))) h
      · cases h
  | fail => intro _ _ _ h; simp [N.L.bprobe] at h
  | hole i =>
    intro _ _ _ h
    simp only [N.L.bprobe] at h
    exact absurd (BProbe.lift_eq_need h) (N.L.resolve_ne_need _ _)
  | guard g c x ih =>
    intro hs c' ars h
    cases c with
    | bind bs =>
      simp only [N.L.bprobe] at h
      split at h
      · exact ih (fun p hp => hs p (List.mem_append_right _ hp)) h
      all_goals cases h
    | atom a =>
      simp only [N.L.bprobe] at h
      split at h
      · cases h
      · split at h
        · exact ih hs h
        · cases h
  | cut => intro _ _ _ h; simp [N.L.bprobe] at h

/-- An `assume` extends the map strictly, by bindings rooted among the term's. -/
theorem assume_spec {b : Branch} {R : List Path} (hR : RootsIn R b.map) :
    ∀ {t : N.L}, (∀ p ∈ roots t, p ∈ R) → ∀ {j : ID} {D' : DecisionMap},
      N.L.bprobe b t = .assume j D' → RootsIn R D' ∧ b.map.length < D'.length := by
  intro t
  induction t with
  | zero => intro _ _ _ h; simp [N.L.bprobe] at h
  | succ x ih =>
    intro hs j D' h
    simp only [N.L.bprobe] at h
    exact ih hs (Transport.BProbe.map_eq_assume h)
  | choice i ars alts ih =>
    intro hs j D' h
    simp only [N.L.bprobe] at h
    split at h
    · cases h
    · split at h
      · rename_i d hl k hp
        exact ih k (fun p hp' => hs p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨k, mem_range_of_lt (Decision.pick_lt hp), hp'⟩))) h
      · cases h
  | fail => intro _ _ _ h; simp [N.L.bprobe] at h
  | hole i =>
    intro _ _ _ h
    simp only [N.L.bprobe] at h
    cases hr : N.L.resolve b.map (b.map.length + 1) i <;> rw [hr] at h <;> simp [BProbe.lift] at h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd hr (N.L.resolve_ne_assume _ _)
  | guard g c x ih =>
    intro hs j D' h
    cases c with
    | bind bs =>
      have hbs : BindsRootsIn R bs :=
        bindsRoots_in fun p hp => hs p (List.mem_append_left _ hp)
      cases hc : checkConstraint b.map (.bind bs) with
      | ok =>
        simp only [N.L.bprobe, hc] at h
        exact ih (fun p hp => hs p (List.mem_append_right _ hp)) h
      | bad => simp [N.L.bprobe, hc] at h
      | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
      | missing j' D₁ =>
        simp only [N.L.bprobe, hc] at h
        cases h
        obtain ⟨hadd, hne⟩ := checkConstraint_missing_spec hc
        obtain ⟨hr, l, hl⟩ := addBinds_grows hR hbs hadd
        refine ⟨hr, ?_⟩
        have hlen : D'.length = l.length + b.map.length := by rw [hl, List.length_append]
        omega
    | atom a =>
      simp only [N.L.bprobe] at h
      split at h
      · cases h
      · split at h
        · exact ih hs h
        · cases h
  | cut => intro _ _ _ h; simp [N.L.bprobe] at h

end N.L


/-! ## The laws, generically -/

/-- **The demands of a term** (Fable's design for T8): the atoms posted along the σ-path, and the
roots a term can name in a choice or a binding, with the three facts the derivation needs. -/
class DemandBound (α : Type) {β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β] [TermTyping α β] [BranchTerm α β] where
  posts : Valuation → α → List (ID × LinAtom)
  roots : α → List Path
  /-- **Posts on the σ-path, at every scope** (step P12.2, N3: the former mixin
  `DemandBound.Scoped` of step P10.1, folded in). A term good at a scope `Γ` that the valuation
  satisfies (`ScopeSat σ Γ`: every choice of `Γ` is decided by `σ` as `Γ` says) posts, at a holding
  branch, only atoms of `posts σ t`. A field below a choice of a pair is good only at a non-empty
  scope, so the scope is part of the law; the closed form is `DemandBound.posts_mem_nil`. -/
  posts_mem : ∀ {S : TypingCtx} {Γ : Scope} {σ : Valuation} {b : Branch} {t : α} {g : ID}
    {a : LinAtom}, Simulates.Good Γ t → ScopeSat σ Γ → b.Valid S → b.Holds S σ →
    (BranchProbe.bprobe b t = .post g a ∨ BranchProbe.bprobe b t = .clash g a) → (g, a) ∈ posts σ t
  need_root : ∀ {b : Branch} {R : List Path} {t : α} {c : ID} {ars : List Nat},
    RootsIn R b.map → (∀ p ∈ roots t, p ∈ R) → BranchProbe.bprobe b t = .need c ars → c.root ∈ R
  assume_spec : ∀ {b : Branch} {R : List Path} {t : α} {j : ID} {D' : DecisionMap},
    RootsIn R b.map → (∀ p ∈ roots t, p ∈ R) → BranchProbe.bprobe b t = .assume j D' →
    RootsIn R D' ∧ b.map.length < D'.length

instance : DemandBound N.L where
  posts := N.L.posts
  roots := N.L.roots
  posts_mem hG hΓ hV hH h :=
    N.L.posts_mem (hV.ws.models hH.coherent hH.sat) hH.atoms (N.L.Good.scoped hG) hΓ h
  need_root hR hs h := N.L.need_root hR hs h
  assume_spec hR hs h := N.L.assume_spec hR hs h

/-- **The closed form** of `DemandBound.posts_mem`: a term good at the empty scope (which every
valuation satisfies). -/
theorem DemandBound.posts_mem_nil {α β : Type} [NonDet α] [Normalize α] [Semantics α β]
    [Simulates α β] [TermTyping α β] [BranchTerm α β] [DemandBound α (β := β)] {S : TypingCtx}
    {σ : Valuation} {b : Branch} {t : α} {g : ID} {a : LinAtom} (hG : Simulates.Good [] t)
    (hV : b.Valid S) (hH : b.Holds S σ)
    (h : BranchProbe.bprobe b t = .post g a ∨ BranchProbe.bprobe b t = .clash g a) :
    (g, a) ∈ DemandBound.posts (β := β) σ t :=
  DemandBound.posts_mem hG (fun _ _ h => nomatch h) hV hH h

/-- The posts of a Boolean term on the σ-path (as `N.L.posts`). -/
def Bool.L.posts (σ : Valuation) : Bool.L → List (ID × LinAtom)
  | .choice i ars alts => match choose σ i ars with
    | some k => posts σ (alts k)
    | none => []
  | .guard _ (.bind _) x => posts σ x
  | .guard g (.atom a) x => (g, a) :: (if a.truth σ then posts σ x else [])
  | _ => []

namespace Bool.L

/-- The roots a Boolean term can name in a choice or a binding, over every alternative. -/
def roots : Bool.L → List Path
  | .false => []
  | .true => []
  | .choice i ars alts => i.root :: (List.range ars.length).flatMap fun k => roots (alts k)
  | .fail => []
  | .hole _ => []
  | .guard _ (.bind bs) x => bindsRoots bs ++ roots x
  | .guard _ (.atom _) x => roots x
  | .cut => []

/-- **Posts are on the σ-path** (as `N.L.posts_mem`). -/
theorem posts_mem {σ : Valuation} {b : Branch} (hm : Models σ b.map) (hA : b.log.AllTrue σ)
    {Γ : Scope} {t : Bool.L} (ht : Bool.L.Scoped Γ t) : ScopeSat σ Γ → ∀ {g : ID} {a : LinAtom},
    (Bool.L.bprobe b t = .post g a ∨ Bool.L.bprobe b t = .clash g a) →
      (g, a) ∈ Bool.L.posts σ t := by
  induction ht with
  | false => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | true => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | @choice Γ i ars alts hi _ ih =>
    intro hΓ g a h
    have hdi := hi.defined hΓ
    simp only [Bool.L.bprobe] at h
    split at h
    · simp at h
    · rename_i d hl
      split at h
      · rename_i k hp
        obtain ⟨hch, a', hars, har⟩ := choose_of_pick hm hdi hl hp
        simp only [Bool.L.posts, hch]
        refine ih k a' hars ?_ h
        intro j c hjc
        rcases List.mem_cons.mp hjc with he | hjc
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact har
        · exact hΓ _ _ hjc
      · simp at h
  | fail => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | hole _ =>
    intro _ g a h
    simp only [Bool.L.bprobe] at h
    exact absurd h (by cases Bool.L.resolve _ _ <;> simp [BProbe.lift])
  | @guard Γ g' c x _ _ ih =>
    intro hΓ g a h
    cases c with
    | bind bs =>
      simp only [Bool.L.bprobe] at h
      split at h
      · exact ih hΓ h
      all_goals simp at h
    | atom a₀ =>
      simp only [Bool.L.bprobe] at h
      split at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h; exact List.mem_cons_self
      · rename_i a' hl
        split at h
        · rename_i he
          subst he
          have htr : a'.truth σ = Bool.true := hA (g', a') (AtomLog.mem_of_lookup hl)
          simp only [Bool.L.posts, htr, ite_true]
          exact List.mem_cons_of_mem _ (ih hΓ h)
        · simp at h; obtain ⟨rfl, rfl⟩ := h; exact List.mem_cons_self
  | cut => intro _ _ _ h; simp [Bool.L.bprobe] at h

/-- A `need` names a choice whose canonical ID has its root among the term's. -/
theorem need_root {b : Branch} {R : List Path} (hR : RootsIn R b.map) :
    ∀ {t : Bool.L}, (∀ p ∈ roots t, p ∈ R) → ∀ {c : ID} {ars : List Nat},
      Bool.L.bprobe b t = .need c ars → c.root ∈ R := by
  intro t
  induction t with
  | false => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | true => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | choice i ars alts ih =>
    intro hs c ars' h
    simp only [Bool.L.bprobe] at h
    split at h
    · cases h; exact canon_root hR (hs _ List.mem_cons_self)
    · split at h
      · rename_i d hl k hp
        exact ih k (fun p hp' => hs p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨k, mem_range_of_lt (Decision.pick_lt hp), hp'⟩))) h
      · cases h
  | fail => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | hole i =>
    intro _ _ _ h
    simp only [Bool.L.bprobe] at h
    exact absurd (BProbe.lift_eq_need h) (Bool.L.resolve_ne_need _)
  | guard g c x ih =>
    intro hs c' ars h
    cases c with
    | bind bs =>
      simp only [Bool.L.bprobe] at h
      split at h
      · exact ih (fun p hp => hs p (List.mem_append_right _ hp)) h
      all_goals cases h
    | atom a =>
      simp only [Bool.L.bprobe] at h
      split at h
      · cases h
      · split at h
        · exact ih hs h
        · cases h
  | cut => intro _ _ _ h; simp [Bool.L.bprobe] at h

/-- An `assume` extends the map strictly, by bindings rooted among the term's. -/
theorem assume_spec {b : Branch} {R : List Path} (hR : RootsIn R b.map) :
    ∀ {t : Bool.L}, (∀ p ∈ roots t, p ∈ R) → ∀ {j : ID} {D' : DecisionMap},
      Bool.L.bprobe b t = .assume j D' → RootsIn R D' ∧ b.map.length < D'.length := by
  intro t
  induction t with
  | false => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | true => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | choice i ars alts ih =>
    intro hs j D' h
    simp only [Bool.L.bprobe] at h
    split at h
    · cases h
    · split at h
      · rename_i d hl k hp
        exact ih k (fun p hp' => hs p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨k, mem_range_of_lt (Decision.pick_lt hp), hp'⟩))) h
      · cases h
  | fail => intro _ _ _ h; simp [Bool.L.bprobe] at h
  | hole i =>
    intro _ _ _ h
    simp only [Bool.L.bprobe] at h
    cases hr : Bool.L.resolve b.map i <;> rw [hr] at h <;> simp [BProbe.lift] at h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd hr (Bool.L.resolve_ne_assume _)
  | guard g c x ih =>
    intro hs j D' h
    cases c with
    | bind bs =>
      have hbs : BindsRootsIn R bs :=
        bindsRoots_in fun p hp => hs p (List.mem_append_left _ hp)
      cases hc : checkConstraint b.map (.bind bs) with
      | ok =>
        simp only [Bool.L.bprobe, hc] at h
        exact ih (fun p hp => hs p (List.mem_append_right _ hp)) h
      | bad => simp [Bool.L.bprobe, hc] at h
      | atom => exact absurd hc (checkConstraint_bind_ne_atom _ _)
      | missing j' D₁ =>
        simp only [Bool.L.bprobe, hc] at h
        cases h
        obtain ⟨hadd, hne⟩ := checkConstraint_missing_spec hc
        obtain ⟨hr, l, hl⟩ := addBinds_grows hR hbs hadd
        refine ⟨hr, ?_⟩
        have hlen : D'.length = l.length + b.map.length := by rw [hl, List.length_append]
        omega
    | atom a =>
      simp only [Bool.L.bprobe] at h
      split at h
      · cases h
      · split at h
        · exact ih hs h
        · cases h
  | cut => intro _ _ _ h; simp [Bool.L.bprobe] at h

end Bool.L

/-- **The Boolean reference's demand bound** (step S5.3, C5). -/
instance : DemandBound Bool.L where
  posts := Bool.L.posts
  roots := Bool.L.roots
  posts_mem hG hΓ hV hH h :=
    Bool.L.posts_mem (hV.ws.models hH.coherent hH.sat) hH.atoms (Bool.L.Good.scoped hG) hΓ h
  need_root hR hs h := Bool.L.need_root hR hs h
  assume_spec hR hs h := Bool.L.assume_spec hR hs h

/-- **Transport** to a lifted type whose branch probe is the reference's, mapped, and whose goodness
at every scope is the reference's. -/
@[instance_reducible] def DemandBound.ofRef {α ρ β β' : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
    [TermTyping α β] [BranchTerm α β] [NonDet ρ] [Normalize ρ] [Semantics ρ β']
    [Simulates ρ β'] [TermTyping ρ β'] [BranchTerm ρ β'] [DemandBound ρ (β := β')]
    (toRef : α → ρ) (ofRef : ρ → α)
    (hb : ∀ (b : Branch) (t : α), BranchProbe.bprobe b t = (BranchProbe.bprobe b (toRef t)).map ofRef)
    (hG : ∀ {Γ : Scope} {t : α}, Simulates.Good Γ t → Simulates.Good Γ (toRef t)) :
    DemandBound α (β := β) where
  posts σ t := DemandBound.posts (β := β') σ (toRef t)
  roots t := DemandBound.roots (β := β') (toRef t)
  posts_mem hg hΓ hV hH h := by
    rw [hb] at h
    exact DemandBound.posts_mem (β := β') (hG hg) hΓ hV hH (N.L.map_eq_post' h)
  need_root hR hs h := by
    rw [hb] at h
    exact DemandBound.need_root (β := β') hR hs (BProbe.map_eq_need h)
  assume_spec hR hs h := by
    rw [hb] at h
    exact DemandBound.assume_spec (β := β') hR hs (Transport.BProbe.map_eq_assume h)

/-- An atom refers only to roots of number type. -/
def LinAtom.rootOK (S : TypingCtx) (a : LinAtom) : Bool :=
  a.refs.all fun x => match x with
    | .prog _ => typeCodeOf S x == some .nat
    | .arg _ _ => false

theorem LinAtom.rootOK_refsOK {S : TypingCtx} {a : LinAtom} (h : a.rootOK S = true)
    (D : DecisionMap) : a.refsOK S D = true := by
  simp only [LinAtom.rootOK, List.all_eq_true] at h
  simp only [LinAtom.refsOK, List.all_eq_true]
  intro x hx
  have := h x hx
  cases x with
  | prog p => simpa [DecisionMap.reachB] using this
  | arg _ _ => simp at this

section Derive

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] [DemandBound α (β := β)]

/-- **Key consistency** on the σ-path (T8): a key is posted with one payload. -/
def KeyCons (σ : Valuation) (t : α) : Prop :=
  ∀ g a a', (g, a) ∈ DemandBound.posts (β := β) σ t → (g, a') ∈ DemandBound.posts (β := β) σ t →
    a = a'

/-- **Root references** (Fable's premise, beyond the brief): every atom posted on the σ-path
refers only to roots of number type. -/
def RootRefs (S : TypingCtx) (σ : Valuation) (t : α) : Prop :=
  ∀ e ∈ DemandBound.posts (β := β) σ t, e.2.rootOK S = true

/-- **X5. The universe of roots** of the derivation (step S9): the roots a term can name in a
choice or a binding, and the root of every reference of every atom posted on the σ-path. An opening
at a post adds a key at the representative of an ancestor of a reference (`preparePost`), whose
root is the reference's (`canon_root` keeps the representatives inside). The list is fixed by `σ`
and `t` before the induction; `DemandBound.posts_mem` gives membership. `DemandBound.roots` keeps
its meaning, the roots a term names (X6). -/
def univRoots (σ : Valuation) (t : α) : List Path :=
  DemandBound.roots (β := β) t ++
    (DemandBound.posts (β := β) σ t).flatMap fun e => e.2.refs.map ID.root

theorem roots_sub_univRoots {σ : Valuation} {t : α} :
    ∀ p ∈ DemandBound.roots (β := β) t, p ∈ univRoots (β := β) σ t :=
  fun _ h => List.mem_append_left _ h

theorem refs_sub_univRoots {σ : Valuation} {t : α} {e : ID × LinAtom}
    (he : e ∈ DemandBound.posts (β := β) σ t) : ∀ x ∈ e.2.refs, x.root ∈ univRoots (β := β) σ t :=
  fun _ hx => List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, List.mem_map_of_mem hx⟩)

variable (S : TypingCtx) (t : α) (σ : Valuation)

/-- The invariant along the derivation. Step S5.1 also carried `noAlias` (a term that never asks
for an assumption has a map without aliases), which legality needed for admission; since step S7
admission is reachability, monotone under every extension of the map, aliases included
(`LinAtom.refsOK_extends`), and the field is gone (X5). -/
structure DInv (b : Branch) : Prop where
  valid : b.Valid S
  holds : b.Holds S σ
  log : ∀ e ∈ b.log, e ∈ DemandBound.posts (β := β) σ t
  /-- The map's keys and alias targets are rooted in the universe of X5 (step S9: the roots of the
  posted atoms' references too, for the openings of a post). -/
  roots : RootsIn (univRoots (β := β) σ t) b.map

/-- **A2, legality at the posting branch** (step S5), **stated through `preparePost`** (step S9,
Z5): every post reached by the probe at a branch that keeps the derivation's invariant is prepared
there, not refused. `RootRefs` implies it (`RootRefs.legal`); so does `refsOK` at the branch
(`RefsLegal.of_refsOK`); unlike both, a number field of an unopened pair is legal (S9). -/
def RefsLegal : Prop :=
  ∀ b : Branch, DInv (β := β) S t σ b → ∀ g a,
    (BranchProbe.bprobe b t = .post g a ∨ BranchProbe.bprobe b t = .clash g a) →
      (preparePost S b.map a).isRefused = false

variable {S t σ}

/-- **E8. No refusal** at a holding branch whose log is on the σ-path, for a good, key-consistent
term with root references. -/
theorem no_refusal (hG : Simulates.Good [] t) (hK : KeyCons (β := β) σ t) (hR : RootRefs (β := β) S σ t)
    {b : Branch} (hV : b.Valid S) (hH : b.Holds S σ)
    (hL : ∀ e ∈ b.log, e ∈ DemandBound.posts (β := β) σ t) :
    refusedP S b (BranchProbe.bprobe b t) = false := by
  rcases BranchTerm.bprobe_cases b t with ⟨g, a, h, _⟩ | ⟨g, a, a', h, hl, hne⟩ | h
  · have hm := DemandBound.posts_mem_nil (β := β) hG hV hH (.inl h)
    simp [h, refusedP, preparePost_of_refsOK (LinAtom.rootOK_refsOK (hR _ hm) b.map),
      Prep.isRefused]
  · have hm := DemandBound.posts_mem_nil (β := β) hG hV hH (.inr h)
    have hm' := hL _ (AtomLog.mem_of_lookup hl)
    exact absurd (hK g a' a hm' hm) hne
  · rw [h]; cases Normalize.probe b.map (BranchTerm.erase t) <;> rfl

/-- **C1, E8 with legality** (step S5): no refusal at a branch that keeps the invariant, for a
good, key-consistent term whose posts are legal where they are posted. -/
theorem no_refusal_legal (hG : Simulates.Good [] t) (hK : KeyCons (β := β) σ t)
    (hR : RefsLegal (β := β) S t σ) {b : Branch} (hI : DInv (β := β) S t σ b) :
    refusedP S b (BranchProbe.bprobe b t) = false := by
  rcases BranchTerm.bprobe_cases b t with ⟨g, a, h, _⟩ | ⟨g, a, a', h, hl, hne⟩ | h
  · simp [h, refusedP, hR b hI g a (.inl h)]
  · have hm := DemandBound.posts_mem_nil (β := β) hG hI.valid hI.holds (.inr h)
    have hm' := hI.log _ (AtomLog.mem_of_lookup hl)
    exact absurd (hK g a' a hm' hm) hne
  · rw [h]; cases Normalize.probe b.map (BranchTerm.erase t) <;> rfl

/-- Legality from today's admission at every posting branch: an admitted atom is prepared with no
opening (X8). -/
theorem RefsLegal.of_refsOK
    (h : ∀ b : Branch, DInv (β := β) S t σ b → ∀ g a,
      (BranchProbe.bprobe b t = .post g a ∨ BranchProbe.bprobe b t = .clash g a) →
        LinAtom.refsOK S b.map a = true) : RefsLegal (β := β) S t σ :=
  fun b hI g a hp => by rw [preparePost_of_refsOK (h b hI g a hp)]; rfl

/-- Root references are legal at every branch (S4's premise is a special case of A2). -/
theorem RootRefs.legal (hG : Simulates.Good [] t) (hR : RootRefs (β := β) S σ t) :
    RefsLegal (β := β) S t σ := RefsLegal.of_refsOK fun b hI _ _ h =>
  LinAtom.rootOK_refsOK (hR _ (DemandBound.posts_mem_nil (β := β) hG hI.valid hI.holds h)) b.map

/-- **C2, the bridge** (steps S5.1, S7): a term legal in the empty scope has legal references at
every branch that keeps the derivation's invariant: the empty scope is decided by any map, and
admission through representatives needs no alias-free premise (X5, X6: binding guards are legal).
Since step S10 the class concludes that the post is prepared (`LegalProbe`, X3), at a valid branch
(`DInv.valid`), so an atom may refer to a number field of an unopened pair (X1). -/
theorem LegalS.refsLegal [LegalShape α] [LegalProbe α (β := β)] (hL : LegalS S [] t) :
    RefsLegal (β := β) S t σ := fun _ hI _ _ h => by
  obtain ⟨D', hD', -⟩ := LegalProbe.probe (β := β) hL hI.valid (fun _ _ hm => nomatch hm) h
  rw [hD']; rfl

/-- info: 'KicsLean.LegalS.refsLegal' does not depend on any axioms -/
#guard_msgs in #print axioms LegalS.refsLegal

theorem mem_branchMaps' {i : ID} {D : DecisionMap} : ∀ {k : Nat} {ars : List Nat} {D' : DecisionMap},
    D' ∈ branchMaps i D k ars → ∃ k' a, D' = (i, .ctor k' a) :: D
  | _, [], _, h => by simp [branchMaps] at h
  | k, a :: ars, D', h => by
    simp only [branchMaps, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨k, a, rfl⟩
    · exact mem_branchMaps' h

/-- One step: a value, or a child that keeps the invariant and grows the map or the log. -/
theorem dstep (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t) (hK : KeyCons (β := β) σ t)
    (hR : RefsLegal (β := β) S t σ) {v : β} (hv : BranchTerm.semA σ t = .value v) {b : Branch}
    (hI : DInv (β := β) S t σ b) :
    (∃ a, BranchProbe.bprobe b t = .value a) ∨
      ∃ b' ∈ bchildren S b (BranchProbe.bprobe b t), DInv (β := β) S t σ b' ∧
        b.map.length + b.log.length < b'.map.length + b'.log.length := by
  rcases covers_step hG ht hv b ⟨hI.valid, hI.holds⟩ with h | ⟨b', hb', hV', hH'⟩ | h
  · exact .inl h
  · refine .inr ⟨b', hb', ?_⟩
    have hR0 : ∀ p ∈ DemandBound.roots (β := β) t, p ∈ univRoots (β := β) σ t :=
      roots_sub_univRoots
    cases hp : BranchProbe.bprobe b t with
    | need c ars =>
      rw [hp] at hb'
      simp only [bchildren, List.mem_map] at hb'
      obtain ⟨D, hD, rfl⟩ := hb'
      obtain ⟨k, a, rfl⟩ := mem_branchMaps' hD
      have hc := DemandBound.need_root (β := β) hI.roots hR0 hp
      refine ⟨⟨hV', hH', hI.log, hI.roots.cons hc (fun _ h => by cases h)⟩, ?_⟩
      simp
    | assume j D' =>
      rw [hp] at hb'
      simp only [bchildren, List.mem_singleton] at hb'
      subst hb'
      obtain ⟨hr, hlt⟩ := DemandBound.assume_spec (β := β) hI.roots hR0 hp
      exact ⟨⟨hV', hH', hI.log, hr⟩, by simp only; omega⟩
    | post g a =>
      rw [hp] at hb'
      simp only [bchildren] at hb'
      split at hb'
      · rename_i D' hprep
        simp only [List.mem_singleton] at hb'
        subst hb'
        have hm := DemandBound.posts_mem_nil (β := β) hG hI.valid hI.holds (.inl hp)
        -- the openings: the map extends at the front, inside the universe (X5); no fact that a
        -- post leaves the map unchanged is used
        have hV0 : Branch.Valid S ⟨b.map, []⟩ :=
          ⟨hI.valid.ws, hI.valid.compat, (fun _ h => nomatch h), List.nodup_nil⟩
        obtain ⟨-, -, ⟨l, hl⟩, -, hroots⟩ :=
          preparePost_spec (b := ⟨b.map, []⟩) (g := g) hV0 rfl hprep
        refine ⟨⟨hV', hH', fun e he => ?_, hroots _ hI.roots (refs_sub_univRoots hm)⟩, ?_⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact hm
          · exact hI.log e he
        · -- X7: the fresh log entry gives the strict growth, with or without an opening
          simp only [hl, List.length_append, List.length_cons]
          omega
      · cases hb'
    | value _ => rw [hp] at hb'; cases hb'
    | fail => rw [hp] at hb'; cases hb'
    | cut => rw [hp] at hb'; cases hb'
    | clash _ _ => rw [hp] at hb'; cases hb'
  · rw [no_refusal_legal hG hK hR hI] at h; cases h

theorem nodup_of_map_nodup {γ δ : Type} (f : γ → δ) : ∀ {l : List γ}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    refine List.nodup_cons.mpr ⟨fun hx => h.1 ⟨x, hx, rfl⟩, nodup_of_map_nodup f h.2⟩

/-- The size of a branch under the invariant is bounded by a number fixed by `σ` and `t`. -/
theorem size_le (hc : Coherent σ) {b : Branch} (hI : DInv (β := β) S t σ b) :
    b.map.length + b.log.length ≤
      (univ σ (fun r => sizeOf (σ (.prog r))) (univRoots (β := β) σ t)).length +
        (DemandBound.posts (β := β) σ t).length := by
  have h1 := map_length_le hc hI.valid.ws hI.holds.sat hI.roots
  have h2 := nodup_length_le (DemandBound.posts (β := β) σ t)
    (nodup_of_map_nodup Prod.fst hI.valid.keys) hI.log
  omega

theorem derive_aux (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t) (hK : KeyCons (β := β) σ t)
    (hR : RefsLegal (β := β) S t σ) (hc : Coherent σ) {v : β} (hv : BranchTerm.semA σ t = .value v) :
    ∀ (n : Nat) (b : Branch), DInv (β := β) S t σ b →
      (univ σ (fun r => sizeOf (σ (.prog r))) (univRoots (β := β) σ t)).length +
        (DemandBound.posts (β := β) σ t).length ≤ b.map.length + b.log.length + n →
      ∃ d b' a, JPath S t σ b d b' ∧ BranchProbe.bprobe b' t = .value a
  := by
  intro n
  induction n with
  | zero =>
    intro b hI hn
    rcases dstep hG ht hK hR hv hI with ⟨a, ha⟩ | ⟨b', _, hI', hlt⟩
    · exact ⟨0, b, a, .nil hI.valid hI.holds, ha⟩
    · exact absurd (Nat.lt_of_lt_of_le hlt (Nat.le_trans (size_le hc hI') hn)) (Nat.lt_irrefl _)
  | succ n ih =>
    intro b hI hn
    rcases dstep hG ht hK hR hv hI with ⟨a, ha⟩ | ⟨b', hb', hI', hlt⟩
    · exact ⟨0, b, a, .nil hI.valid hI.holds, ha⟩
    · have hn' : _ ≤ b'.map.length + b'.log.length + n := Nat.le_trans hn (by
        rw [← Nat.add_assoc, Nat.add_right_comm]
        exact Nat.add_le_add_right hlt n)
      obtain ⟨d, b'', a, hp, ha⟩ := ih b' hI' hn'
      exact ⟨d + 1, b'', a, .step hI.valid hI.holds hb' hp, ha⟩

/-- **C1, E9 with legality** (step S5): as `derivation_of_semA`, with the reference premise
weakened to legality at the posting branch (A2). -/
theorem derivation_of_semA_legal (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t)
    (hK : KeyCons (β := β) σ t) (hR : RefsLegal (β := β) S t σ) (hc : Coherent σ)
    (hw : WellTypedValuation S σ) {v : β} (hv : BranchTerm.semA σ t = .value v) :
    ∃ d b a, JDerivation S t σ d b a ∧ Instance σ a v := by
  have hI0 : DInv (β := β) S t σ Branch.root :=
    ⟨Branch.valid_root S, ⟨hc, hw, (fun _ h => nomatch h), AtomLog.true_nil σ⟩,
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  obtain ⟨d, b, a, hp, ha⟩ := derive_aux hG ht hK hR hc hv _ Branch.root hI0
    (Nat.le_add_left _ _)
  exact ⟨d, b, a, ⟨hp, ha⟩, branch_instance hG (hp.valid_end) ha hp.holds_end hv⟩

/-- **E9. Derivation from success** (T8, with Fable's root-reference premise): a good, typed term
whose joint meaning under a coherent, well-typed `σ` is `v`, key-consistent and with root
references on its σ-path, has a finite joint derivation under `σ` whose value has `v` as an
instance. The valuation and the path come from the source side: no search is used (T9). -/
theorem derivation_of_semA (hG : Simulates.Good [] t) (ht : TermTyping.Typed S t)
    (hK : KeyCons (β := β) σ t) (hR : RootRefs (β := β) S σ t) (hc : Coherent σ)
    (hw : WellTypedValuation S σ) {v : β} (hv : BranchTerm.semA σ t = .value v) :
    ∃ d b a, JDerivation S t σ d b a ∧ Instance σ a v :=
  derivation_of_semA_legal hG ht hK (RootRefs.legal hG hR) hc hw hv

end Derive

/-! ## The syntactic form of the two premises

Every atom guard of a reference term, at every alternative (`N.L.guards`). The σ-path posts a
sub-list of it, so a term whose guards reuse a key only with one payload (`KeysOK`), and whose
guards refer only to number roots, meets both premises at every valuation. Both are decidable
on a concrete term. -/

/-- Every atom guard of a term, at every alternative. -/
def N.L.guards : N.L → List (ID × LinAtom)
  | .succ x => guards x
  | .choice _ ars alts => (List.range ars.length).flatMap fun k => guards (alts k)
  | .guard _ (.bind _) x => guards x
  | .guard g (.atom a) x => (g, a) :: guards x
  | _ => []

theorem N.L.posts_sub_guards (σ : Valuation) : ∀ (t : N.L) {e : ID × LinAtom},
    e ∈ N.L.posts σ t → e ∈ N.L.guards t
  | .zero, _, h => nomatch h
  | .succ x, _, h => N.L.posts_sub_guards σ x h
  | .choice i ars alts, e, h => by
    simp only [N.L.posts] at h
    cases hk : choose σ i ars with
    | none => rw [hk] at h; exact nomatch h
    | some k =>
      rw [hk] at h
      have hlt := lt_length_of_nth ars k _ (choose_some hk).2
      simp only [N.L.guards, List.mem_flatMap]
      exact ⟨k, List.mem_range.2 hlt, N.L.posts_sub_guards σ (alts k) h⟩
  | .fail, _, h => nomatch h
  | .hole _, _, h => nomatch h
  | .guard _ (.bind _) x, _, h => N.L.posts_sub_guards σ x h
  | .guard g (.atom a) x, e, h => by
    simp only [N.L.posts] at h
    simp only [N.L.guards]
    cases h with
    | head => exact List.mem_cons_self
    | tail _ h =>
      split at h
      · exact List.mem_cons_of_mem _ (N.L.posts_sub_guards σ x h)
      · exact nomatch h
  | .cut, _, h => nomatch h

/-- A list of guards reuses a key only with one payload. -/
def KeysOK (l : List (ID × LinAtom)) : Bool :=
  l.all fun e => l.all fun e' => !(e.1 == e'.1) || e.2 == e'.2

theorem KeysOK.eq {l : List (ID × LinAtom)} (h : KeysOK l = true) {g : ID} {a a' : LinAtom}
    (ha : (g, a) ∈ l) (ha' : (g, a') ∈ l) : a = a' := by
  simp only [KeysOK, List.all_eq_true] at h
  have := h _ ha _ ha'
  simpa using this

theorem N.L.keyCons_of_guards {σ : Valuation} {t : N.L} (h : KeysOK (N.L.guards t) = true) :
    KeyCons (β := Nat) σ t :=
  fun _ _ _ ha ha' => KeysOK.eq h (N.L.posts_sub_guards σ t ha) (N.L.posts_sub_guards σ t ha')

theorem N.L.rootRefs_of_guards {S : TypingCtx} {σ : Valuation} {t : N.L}
    (h : (N.L.guards t).all (fun e => e.2.rootOK S) = true) : RootRefs (β := Nat) S σ t :=
  fun _ he => List.all_eq_true.1 h _ (N.L.posts_sub_guards σ t he)

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.map_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms map_length_le
/-- info: 'KicsLean.addBinds_grows' depends on axioms: [propext] -/
#guard_msgs in #print axioms addBinds_grows
/-- info: 'KicsLean.no_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_refusal
/-- info: 'KicsLean.derivation_of_semA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms derivation_of_semA
/-- info: 'KicsLean.derivation_of_semA_legal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms derivation_of_semA_legal
/-- info: 'KicsLean.N.L.keyCons_of_guards' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms N.L.keyCons_of_guards
/-- info: 'KicsLean.N.L.rootRefs_of_guards' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms N.L.rootRefs_of_guards

end KicsLean
