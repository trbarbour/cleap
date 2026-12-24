import Cleap.Bridge.REP10Branch
import KicsLean.Goodness

/-!
# Cleap.Bridge.REP10Exact: no coarser relation than `SameBranch` will do (step REP10)

`Cleap.Bridge.REP10Branch` proves that a step keeps `SameBranch`. This module proves the converse: if two branches, with
well-scoped maps and logs without repeated keys, are told apart by **no** good closed `N.L` term through the kind of its
probe alone, then they are related (`sameBranch_iff`). The probing terms are of two forms, `guard g (bind bs) zero` and
`guard g (atom a) zero`. So agreement on refusals is exactly equality of the maps' models (`sameModels_iff`), whatever the
log says, even when it excludes every model.
-/

namespace Cleap.REP10

open KicsLean KicsLean.DecisionMap
open Cleap.Tests.REP4Map (SameModels Both)

/-! ## Bindings that describe a valuation -/

/-- Bindings, newest first, that fix the constructors of `x` and of every ID on its path to what `σ` gives them. -/
def describe (σ : Valuation) : ID → Binds → Binds
  | .prog p, bs => (.prog p, .ctor (σ (.prog p)).index (σ (.prog p)).arity) :: bs
  | .arg t x, bs => (.arg t x, .ctor (σ (.arg t x)).index (σ (.arg t x)).arity) :: describe σ x bs

theorem sat_none (σ : Valuation) : σ ⊨ [] := fun _ m => absurd m List.not_mem_nil

/-- An argument is smaller than its term. -/
theorem size_arg : ∀ (g : GTerm) {t : Nat} (h : t < g.arity), sizeOf g.args[t] < sizeOf g
  | .app k as, t, h => by
    have := List.sizeOf_lt_of_mem (List.getElem_mem (l := as) (n := t) h)
    simp only [GTerm.args_app, GTerm.app.sizeOf_spec]
    omega

/-- They are well-scoped wherever `σ` defines `x`, and leave `x` in scope with its arity. -/
theorem describe_ok {σ : Valuation} {bs : Binds} (h : BindsOK [] bs) : ∀ {x : ID}, Defined σ x →
    BindsOK [] (describe σ x bs) ∧ InScope (post [] (describe σ x bs)) x ∧ (x, (σ x).arity) ∈ post [] (describe σ x bs)
  | .prog _, _ => ⟨h.cons (d := .ctor _ _) trivial (fun _ e => nomatch e), trivial, post_cons_ctor _ _ _ _ _⟩
  | .arg _ _, ⟨d, ht⟩ =>
    have ⟨ok, i, m⟩ := describe_ok h d
    have i : InScope _ (.arg _ _) := ⟨i, _, m, ht⟩
    ⟨ok.cons (d := .ctor _ _) i (fun _ e => nomatch e), i.mono_incl (post_cons_sub _ _ _), post_cons_ctor _ _ _ _ _⟩

/-- `σ` satisfies its own description. -/
theorem describe_self {σ : Valuation} {bs : Binds} (h : σ ⊨ bs) : ∀ x, σ ⊨ describe σ x bs
  | .prog _ => DecisionMap.sat_cons.mpr ⟨holds_ctor_of rfl rfl, h⟩
  | .arg _ x => DecisionMap.sat_cons.mpr ⟨holds_ctor_of rfl rfl, describe_self h x⟩

/-- Whatever satisfies the description of `x` satisfies the older bindings, and gives `x` the constructor that `σ` does. -/
theorem describe_head {σ τ : Valuation} {bs : Binds} : ∀ (x : ID), (τ ⊨ describe σ x bs) →
    (τ ⊨ bs) ∧ (τ x).index = (σ x).index ∧ (τ x).arity = (σ x).arity
  | .prog _, h => ⟨(DecisionMap.sat_cons.mp h).2, holds_ctor (DecisionMap.sat_cons.mp h).1⟩
  | .arg _ x, h => ⟨(describe_head x (DecisionMap.sat_cons.mp h).2).1, holds_ctor (DecisionMap.sat_cons.mp h).1⟩

/-! ## Maps that refuse the same bindings -/

/-- Everything `D` accepts, `E` accepts, for bindings that a good closed term may assert. -/
def Accepts (D E : DecisionMap) : Prop :=
  ∀ bs, BindsOK [] bs → (D.addBinds bs.reverse).isSome = true → (E.addBinds bs.reverse).isSome = true

theorem sat_reverse {σ : Valuation} {bs : Binds} : (σ ⊨ bs.reverse) ↔ (σ ⊨ bs) :=
  ⟨fun h e m => h e (List.mem_reverse.mpr m), fun h e m => h e (List.mem_reverse.mp m)⟩

section

variable {D E : DecisionMap}

/-- Bindings that some model of `D` satisfies, some model of `E` satisfies. -/
theorem Accepts.model (hD : D.WellScoped) (hE : E.WellScoped) (h : Accepts D E) {σ : Valuation} (c : Coherent σ)
    (s : σ ⊨ D) {bs : Binds} (ok : BindsOK [] bs) (b : σ ⊨ bs) : ∃ τ, Coherent τ ∧ (τ ⊨ E) ∧ (τ ⊨ bs) := by
  have x := (addBinds_some_iff hD (ok.2 _ rfl D hD fun _ _ m => nomatch m)).mpr ⟨σ, c, s, sat_reverse.mpr b⟩
  have y := h bs ok (Option.isSome_iff_exists.mpr x)
  obtain ⟨τ, c', s', b'⟩ :=
    (addBinds_some_iff hE (ok.2 _ rfl E hE fun _ _ m => nomatch m)).mp (Option.isSome_iff_exists.mp y)
  exact ⟨τ, c', s', sat_reverse.mp b'⟩

/-- **Then every model of `D` is a model of `E`.** A model that fails an entry of `E` can be described, along the paths of the
entry, by finitely many constructor bindings; `D` accepts these and `E` doesn't. -/
theorem Accepts.models (hD : D.WellScoped) (hE : E.WellScoped) (h : Accepts D E) {σ : Valuation} (c : Coherent σ)
    (s : σ ⊨ D) : σ ⊨ E := by
  have defined : ∀ {x : ID}, E.ScopedIn x → Defined σ x := by
    intro x
    induction x with
    | prog _ => exact fun _ => trivial
    | arg t p ih =>
      rintro ⟨hp, k, a, m, ht⟩
      have d := ih hp
      obtain ⟨τ, _, s', b⟩ := h.model hD hE c s (describe_ok (.nil []) d).1 (describe_self (sat_none σ) p)
      have x := (describe_head p b).2.2
      have y := (holds_ctor (s' _ m)).2
      simp only at y
      exact ⟨d, by omega⟩
  -- Equality in every model of `E`, given some bindings that `σ` satisfies, is equality in `σ`: by the size of the term.
  have equal : ∀ (n : Nat) (x y : ID) (bs : Binds), sizeOf (σ x) ≤ n → BindsOK [] bs → (σ ⊨ bs) → Defined σ x → Defined σ y →
      (∀ τ, Coherent τ → (τ ⊨ E) → (τ ⊨ bs) → τ x = τ y) → σ x = σ y := by
    intro n
    induction n with
    | zero =>
      intro x _ _ l
      cases e : σ x with
      | app k as => rw [e] at l; simp at l
    | succ n ih =>
      intro x y bs l ok b dx dy eq
      have ox := describe_ok ok dx
      have oy := describe_ok ox.1 dy
      have self := describe_self (describe_self b x) y
      obtain ⟨τ, c', s', b'⟩ := h.model hD hE c s oy.1 self
      have hy := describe_head y b'
      have hx := describe_head x hy.1
      have q := eq τ c' s' hx.1
      have i : (σ x).index = (σ y).index := by rw [← hx.2.1, ← hy.2.1, q]
      have a : (σ x).arity = (σ y).arity := by rw [← hx.2.2, ← hy.2.2, q]
      refine c.eq_of_args i a fun t ht => ih _ _ _ ?_ oy.1 self ⟨dx, ht⟩ ⟨dy, a ▸ ht⟩ fun υ c'' s'' b'' => ?_
      · have := c x t ht
        have small := size_arg (σ x) ht
        rw [← this]; omega
      · have jy := describe_head y b''
        have jx := describe_head x jy.1
        have p := c''.getElem? (i := x) (t := t) (by rw [jx.2.2]; exact ht)
        rw [eq υ c'' s'' jx.1, c''.getElem? (i := y) (t := t) (by rw [jy.2.2, ← a]; exact ht)] at p
        exact (Option.some.inj p).symm
  rintro ⟨i, d⟩ m
  have di := defined (hE.keys _ m)
  cases d with
  | ctor k a =>
    obtain ⟨τ, _, s', b⟩ := h.model hD hE c s (describe_ok (.nil []) di).1 (describe_self (sat_none σ) i)
    have x := (describe_head i b).2
    have y := holds_ctor (s' _ m)
    exact holds_ctor_of (x.1.symm.trans y.1) (x.2.symm.trans y.2)
  | alias j =>
    exact Decision.holds_alias_iff.mpr <| equal _ i j [] (Nat.le_refl _) (.nil []) (sat_none σ) di
      (defined (hE.targets _ _ m)) fun _ _ s' _ => Decision.holds_alias_iff.mp (s' _ m)

/-- **Agreement on refusals is equality of the models.** -/
theorem sameModels_iff (hD : D.WellScoped) (hE : E.WellScoped) :
    SameModels D E ↔ ∀ bs, BindsOK [] bs → (D.addBinds bs.reverse).isSome = (E.addBinds bs.reverse).isSome := by
  constructor
  · intro h bs ok
    have := h.addBinds (ok.2 _ rfl D hD fun _ _ m => nomatch m) (ok.2 _ rfl E hE fun _ _ m => nomatch m)
    revert this
    cases D.addBinds bs.reverse <;> cases E.addBinds bs.reverse <;> intro this
    · rfl
    · exact this.elim
    · exact this.elim
    · rfl
  · intro h
    exact ⟨hD, hE, fun σ c => ⟨Accepts.models hD hE (fun bs ok x => h bs ok ▸ x) c,
      Accepts.models hE hD (fun bs ok x => (h bs ok).symm ▸ x) c⟩⟩

end

/-! ## Branches that no term tells apart -/

/-- The kind of a probe: all that is left when names, maps, atoms and values are forgotten. -/
inductive Kind where
  | value | fail | cut | need | assume | post | clash
  deriving DecidableEq, Repr

def kind {α : Type} : BProbe α → Kind
  | .value _ => .value
  | .fail => .fail
  | .cut => .cut
  | .need _ _ => .need
  | .assume _ _ => .assume
  | .post _ _ => .post
  | .clash _ _ => .clash

theorem SameProbe.kind {D E : DecisionMap} {p q : BProbe N.L} (h : SameProbe D E p q) : kind p = kind q := by
  cases h <;> rfl

/-- A guard's bindings fail exactly when the map refuses them. -/
theorem kind_bind (b : Branch) (g : ID) (bs : Binds) :
    kind (N.L.bprobe b (.guard g (.bind bs) .zero)) = .fail ↔ (b.map.addBinds bs).isSome = false := by
  simp only [N.L.bprobe, checkConstraint]
  cases b.map.addBinds bs with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some D =>
    refine iff_of_false (fun h => ?_) (fun h => nomatch h)
    revert h
    by_cases l : D.length = b.map.length
    · simp only [l, ite_true]; exact fun h => nomatch h
    · simp only [l, ite_false]
      cases D <;> exact fun h => nomatch h

/-- An atom under a key: posted if the key is new, passed if it is logged with this atom, a clash otherwise. -/
theorem kind_atom (b : Branch) (g : ID) (a : LinAtom) : kind (N.L.bprobe b (.guard g (.atom a) .zero)) =
    match b.log.lookup g with
    | none => .post
    | some a' => if a' = a then .value else .clash := by
  simp only [N.L.bprobe]
  cases b.log.lookup g with
  | none => rfl
  | some a' => by_cases e : a' = a <;> simp only [e, ite_true, ite_false] <;> rfl

/-- **`SameBranch` is the coarsest relation that one probe can't refute.** Two branches are related exactly when every good
closed `N.L` term gives them probes of one kind. -/
theorem sameBranch_iff {b c : Branch} (hb : b.map.WellScoped) (hc : c.map.WellScoped) (nb : (b.log.map Prod.fst).Nodup)
    (nc : (c.log.map Prod.fst).Nodup) :
    SameBranch b c ↔ ∀ t, N.L.Good [] t → kind (N.L.bprobe b t) = kind (N.L.bprobe c t) := by
  constructor
  · exact fun h t ht => (probe_same h ht (fun _ _ m => nomatch m) (fun _ _ m => nomatch m)).kind
  · intro h
    refine ⟨(sameModels_iff hb hc).mpr fun bs ok => ?_, nb, nc, fun g => ?_⟩
    · have := h (.guard (.prog []) (.bind bs.reverse) .zero) (.guard ok .zero)
      have x := kind_bind b (.prog []) bs.reverse
      have y := kind_bind c (.prog []) bs.reverse
      rw [this] at x
      have z := x.symm.trans y
      revert z
      cases (b.map.addBinds bs.reverse).isSome <;> cases (c.map.addBinds bs.reverse).isSome <;> simp
    · have atom : ∀ a, _ := fun a => h (.guard g (.atom a) .zero) (.guard ⟨trivial, fun _ e => nomatch e⟩ .zero)
      simp only [kind_atom] at atom
      cases x : b.log.lookup g with
      | none =>
        have := atom ⟨[], 0, .eq⟩
        rw [x] at this
        cases y : c.log.lookup g with
        | none => rfl
        | some a => rw [y] at this; simp only at this; split at this <;> cases this
      | some a =>
        have := atom a
        simp only [x, ite_true] at this
        cases y : c.log.lookup g with
        | none => rw [y] at this; cases this
        | some a' =>
          rw [y] at this
          simp only at this
          split at this
          · rename_i e; rw [e]
          · cases this

end Cleap.REP10
