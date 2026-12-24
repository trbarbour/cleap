import Cleap.Bridge.REP2Alike
import Cleap.Bridge.REP5Basis
library_module bridge

/-!
# Cleap.Bridge.REP11See: what a client sees of a generated query (step REP11)

doc/TASK-LEAN-AFTER-476.md, REP11; doc/DESIGN.md D24, D33, Q22. Step REP5 compares two **source** programs by their
outcomes at every list of alternatives. This module defines the same observation of a **generated** program, from its
own probe and without a source:

* `see o P t ks []` answers the requests of `t` with the alternatives `ks`. It ends with a value, the decisions in the
  order in which they were made and the alternatives left, or with the request that `ks` has no alternative for.
  `P` says what is seen of an identity. With `id` it is the identity, and with a map of places it is the place.
* `Follows.see_run`: if `t` follows `e`, and `P` has the places of `e`, that is the outcome of `run e ks`. So waiting
  places and unused alternatives survive.
* **`sees_iff_agree`**: two generated programs are seen the same if and only if their sources agree.

An identity says nothing of a place: `target_unlabel` shows that the translation doesn't read the labels. So `P` is an
input, and `Origins P e` is what it has to satisfy.
-/

namespace Cleap.Trace.See

open KicsLean
open Cleap.Trace.Obs

/-! ## The observation -/

/-- **What is seen of a generated query** on a list of alternatives. An identity is seen through a function into `β`. -/
inductive Seen (β : Type) (a : Ty) : Type where
  /-- The value, if it can be read; the decisions, oldest first; the alternatives left. -/
  | ok (v : Option (Val a)) (log : List (β × Bool)) (rest : List Bool)
  /-- A request, with no alternative left. -/
  | need (i : β)
  /-- A failure, a cut, or a request that isn't a choice. -/
  | stuck

/-- A decision, seen. -/
def viewBy {β : Type} (P : ID → β) (d : ID × Decision) : β × Bool := (P d.1, altOf d.2)

/-- The decisions of a map, oldest first. -/
def logBy {β : Type} (P : ID → β) (D : DecisionMap) : List (β × Bool) := (D.map (viewBy P)).reverse

section See

variable {α β : Type} [Normalize α] {a : Ty}

/-- **Answer the requests of `t` with the alternatives of a list**, from a map on. Only `t`'s own probe is used. -/
def see (o : Outputs α a) (P : ID → β) (t : α) : List Bool → DecisionMap → Seen β a
  | [], D => match Normalize.probe D t with
    | .value x => .ok (o.read x) (logBy P D) []
    | .need i _ => .need (P i)
    | _ => .stuck
  | k :: ks, D => match Normalize.probe D t with
    | .value x => .ok (o.read x) (logBy P D) (k :: ks)
    | .need i _ => see o P t ks ((i, dec k) :: D)
    | _ => .stuck

/-- **Two generated queries are seen the same**: at every list of alternatives, each through its own view of
identities. -/
def SeesSame {α' : Type} [Normalize α'] (o : Outputs α a) (P : ID → β) (t : α) (o' : Outputs α' a) (P' : ID → β)
    (t' : α') : Prop := ∀ ks, see o P t ks [] = see o' P' t' ks []

theorem see_value {o : Outputs α a} {P : ID → β} {t : α} {D : DecisionMap} {x : α}
    (h : Normalize.probe D t = .value x) (ks : List Bool) : see o P t ks D = .ok (o.read x) (logBy P D) ks := by
  cases ks <;> simp only [see, h]

theorem see_nil {o : Outputs α a} {P : ID → β} {t : α} {D : DecisionMap} {i : ID} {ars : List Nat}
    (h : Normalize.probe D t = .need i ars) : see o P t [] D = .need (P i) := by simp only [see, h]

theorem see_cons {o : Outputs α a} {P : ID → β} {t : α} {D : DecisionMap} {i : ID} {ars : List Nat}
    (h : Normalize.probe D t = .need i ars) (k : Bool) (ks : List Bool) :
    see o P t (k :: ks) D = see o P t ks ((i, dec k) :: D) := by simp only [see, h]

end See

/-! ## The observation of a source, in the same form -/

/-- An outcome of REP5, as something seen. Nothing is lost (`seen_inj`). -/
def seen {a : Ty} : Out (Val a) → Seen (Option Nat) a
  | .ok v l r => .ok (some v) (l.map eventView) r
  | .need i => .need (some i)
  | .stuck => .stuck

theorem seen_inj {a : Ty} : ∀ {x y : Out (Val a)}, seen x = seen y → x = y
  | .ok _ _ _, .ok _ _ _, h => by
    obtain ⟨hv, hl, hr⟩ := Seen.ok.inj h
    rw [Option.some.inj hv, log_inj hl, hr]
  | .need _, .need _, h => by rw [Option.some.inj (Seen.need.inj h)]
  | .stuck, .stuck, _ => rfl
  | .ok _ _ _, .need _, h => nomatch h
  | .ok _ _ _, .stuck, h => nomatch h
  | .need _, .ok _ _ _, h => nomatch h
  | .need _, .stuck, h => nomatch h
  | .stuck, .ok _ _ _, h => nomatch h
  | .stuck, .need _, h => nomatch h

/-- A reading of C6, seen. -/
def seenWalk {β : Type} {a : Ty} (P : ID → β) : Walk (Val a) → Seen β a
  | .ok v D ks => .ok (some v) (logBy P D) ks
  | .need i => .need (P i)
  | .bad => .stuck

/-- **`P` has the places of `e`**: where the source names a place, `P` names the same one. Elsewhere it is free. -/
def Origins {a : Ty} (P : ID → Option Nat) (e : Tm [] a) : Prop := ∀ i site, placeOf e i = some site → P i = some site

theorem origins_placeOf {a : Ty} (e : Tm [] a) : Origins (placeOf e) e := fun _ _ h => h

/-- To give origins, look at the numbers that `e` gives, outermost first. The others have no place. -/
theorem origins_of {a : Ty} {P : ID → Option Nat} {e : Tm [] a}
    (h : ∀ k rest site, k < e.sites → e.place .nil 0 k rest = some site →
      P (.prog (k :: rest).reverse) = some site) : Origins P e
  | .arg _ _, _, hi => nomatch hi
  | .prog p, site, hi => by
    unfold placeOf at hi
    dsimp only at hi
    generalize hq : p.reverse = q at hi
    rw [show p = q.reverse from hq ▸ p.reverse_reverse.symm]
    match q, hi with
    | k :: rest, hi =>
      rcases Nat.lt_or_ge k e.sites with hk | hk
      · exact h k rest site hk hi
      · exact nomatch (Tm.place_outside e .nil (n := 0) rest (.inr (by omega))).symm.trans hi

/-- All decisions of a run have a place, so any map with the origins reads them alike. -/
theorem Origins.log {Q P : ID → Option Nat} (h : ∀ i site, Q i = some site → P i = some site) :
    ∀ {l : List Event} {D : DecisionMap}, l.map eventView = D.map (decisionView Q) →
      l.map eventView = D.map (decisionView P)
  | [], [], _ => rfl
  | _ :: _, [], hl => nomatch hl
  | [], _ :: _, hl => nomatch hl
  | e :: l, d :: D, hl => by
    obtain ⟨h₁, h₂⟩ := List.cons.inj hl
    obtain ⟨hs, ha⟩ := Prod.mk.inj h₁
    rw [List.map_cons, List.map_cons, Origins.log h h₂]
    exact congrArg (· :: _) (Prod.ext (h _ _ hs.symm).symm ha)

/-- **A run and the reading of its translation are seen the same**, through any map that has the origins. -/
theorem seen_run {a : Ty} {P : ID → Option Nat} (e : Tm [] a) (hP : Origins P e) (lvl : Nat) (ks : List Bool) :
    seen (outcome (run e ks)) = seenWalk P (whole a (target e lvl) [] ks) := by
  have h := run_log e lvl ks
  cases hr : run e ks <;> cases hw : whole a (target e lvl) [] ks <;> rw [hr, hw] at h <;>
    first | exact h.elim | skip
  · obtain ⟨rfl, rfl, hl⟩ := h
    show Seen.ok _ _ _ = Seen.ok _ _ _
    rw [List.map_reverse, Origins.log hP hl]
    rfl
  · exact congrArg Seen.need (hP _ _ h).symm

/-! ## A program that follows a term is seen as the term -/

section Follows

variable {α β : Type} [Normalize α] {a : Ty} {o : Outputs α a} {t : α} {e : Tm [] a} {lvl : Nat}

theorem Follows.probe_cases (h : Follows o t e lvl) {d : Nat} {D : DecisionMap} (hD : D ∈ levels t d) :
    (∃ v x, Normalize.probe D t = .value x ∧ o.read x = some v ∧
      ∀ ks, whole a (target e lvl) D ks = .ok v D ks) ∨
    (∃ i, Normalize.probe D t = .need i [0, 0] ∧ whole a (target e lvl) D [] = .need i ∧
      ∀ k ks, whole a (target e lvl) D (k :: ks) = whole a (target e lvl) ((i, dec k) :: D) ks) := by
  have hD' : D ∈ levels (target e lvl) d := StepsWith.levels h d ▸ hD
  obtain ⟨hT, hw⟩ := levels_whole (target_not_bad e lvl) d hD'
  have hp := h d D hD
  rcases whole_tells hT.noAlias (target e lvl) with hb | ⟨v, hv, hk⟩ | ⟨i, hi, _, h₀, h₁⟩
  · exact (target_not_bad e lvl _ ((hw []).trans (hb []))).elim
  · obtain ⟨x, hx, w, hxw, hvw⟩ := hp.to_value hv
    refine .inl ⟨v, x, hx, ?_, hk D (Ext.refl D)⟩
    have := congrArg GroundRead.read hvw
    rw [read_emb, read_emb] at this
    rw [hxw, o.read_lit, Option.some.inj this]
  · rw [hi] at hp
    generalize Normalize.probe D t = p at hp
    cases hp
    exact .inr ⟨i, rfl, h₀, h₁⟩

/-- The two choices of a request, as nodes of the search. -/
theorem mem_child {i : ID} {d : Nat} {D : DecisionMap} (hD : D ∈ levels t d)
    (hp : Normalize.probe D t = .need i [0, 0]) (k : Bool) : (i, dec k) :: D ∈ levels t (d + 1) := by
  refine List.mem_flatMap.mpr ⟨D, hD, ?_⟩
  unfold kids
  rw [hp]
  cases k
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- From any map that the search reaches, the generated program is read as the translation of its term. -/
theorem Follows.see_whole (h : Follows o t e lvl) (P : ID → β) : ∀ (ks : List Bool) {d : Nat} {D : DecisionMap},
    D ∈ levels t d → see o P t ks D = seenWalk P (whole a (target e lvl) D ks)
  | ks, d, D, hD => by
    rcases Follows.probe_cases h hD with ⟨v, x, hx, hr, hw⟩ | ⟨i, hi, h₀, h₁⟩
    · rw [see_value hx, hw, hr]; rfl
    · cases ks with
      | nil => rw [see_nil hi, h₀]; rfl
      | cons k ks => rw [see_cons hi, h₁]; exact Follows.see_whole h P ks (mem_child hD hi k)

/-- **What a client sees of a generated program is the outcome of its source**, at every list of alternatives: the
value, each event with its place, what is left of the list, and the place at which it waits. -/
theorem Follows.see_run (h : Follows o t e lvl) {P : ID → Option Nat} (hP : Origins P e) (ks : List Bool) :
    see o P t ks [] = seen (outcome (run e ks)) :=
  (Follows.see_whole h P ks (d := 0) List.mem_cons_self).trans (seen_run e hP lvl ks).symm

/-- **Transfer, for one query and in both directions.** Four premises: each program follows its own term, at a level of
its own, and each view of identities has the places of that term. The two programs may have different types. -/
theorem sees_iff_agree {α' : Type} [Normalize α'] {o' : Outputs α' a} {t' : α'} {e' : Tm [] a} {lvl' : Nat}
    {P P' : ID → Option Nat} (h : Follows o t e lvl) (h' : Follows o' t' e' lvl') (hP : Origins P e)
    (hP' : Origins P' e') : SeesSame o P t o' P' t' ↔ Agree e e' :=
  forall_congr' fun ks => by
    rw [Follows.see_run h hP, Follows.see_run h' hP']
    exact ⟨seen_inj, congrArg seen⟩

end Follows

/-! ## Labels are not in the generated program -/

/-- The term with every label replaced by `0`. -/
def unlabel : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, .lit b => .lit b
  | _, _, .choice _ e₀ e₁ => .choice 0 (unlabel e₀) (unlabel e₁)
  | _, _, .ite c e₀ e₁ => .ite (unlabel c) (unlabel e₀) (unlabel e₁)
  | _, _, .pair e₁ e₂ => .pair (unlabel e₁) (unlabel e₂)
  | _, _, .fst e => .fst (unlabel e)
  | _, _, .snd e => .snd (unlabel e)
  | _, _, .var x => .var x
  | _, _, .call x => .call x
  | _, _, .letS e e' => .letS (unlabel e) (unlabel e')
  | _, _, .letN e e' => .letN (unlabel e) (unlabel e')

theorem unlabel_sites : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a), (unlabel e).sites = e.sites
  | _, _, .lit _ => rfl
  | _, _, .choice _ e₀ e₁ => by simp only [unlabel, Tm.sites, unlabel_sites e₀, unlabel_sites e₁]
  | _, _, .ite c e₀ e₁ => by simp only [unlabel, Tm.sites, unlabel_sites c, unlabel_sites e₀, unlabel_sites e₁]
  | _, _, .pair e₁ e₂ => by simp only [unlabel, Tm.sites, unlabel_sites e₁, unlabel_sites e₂]
  | _, _, .fst e => unlabel_sites e
  | _, _, .snd e => unlabel_sites e
  | _, _, .var _ => rfl
  | _, _, .call _ => rfl
  | _, _, .letS e e' => by simp only [unlabel, Tm.sites, unlabel_sites e, unlabel_sites e']
  | _, _, .letN _ e' => unlabel_sites e'

/-- **The translation doesn't read the labels**, in any runtime. -/
theorem tr_unlabel (C : Runtime) (lvl : Nat) : ∀ {Γ : Ctx} {a : Ty} (e : Tm Γ a) (τ : Row C.Name Γ) (s : Supply)
    (n : Nat), tr C lvl (unlabel e) τ s n = tr C lvl e τ s n
  | _, _, .lit _, _, _, _ => rfl
  | _, _, .choice _ e₀ e₁, τ, s, n => by
    simp only [unlabel, tr, unlabel_sites, tr_unlabel C lvl e₀, tr_unlabel C lvl e₁]
  | _, _, .ite c e₀ e₁, τ, s, n => by
    simp only [unlabel, tr, unlabel_sites, tr_unlabel C lvl c, tr_unlabel C lvl e₀, tr_unlabel C lvl e₁]
  | _, _, .pair e₁ e₂, τ, s, n => by simp only [unlabel, tr, unlabel_sites, tr_unlabel C lvl e₁, tr_unlabel C lvl e₂]
  | _, _, .fst e, τ, s, n => by simp only [unlabel, tr, tr_unlabel C lvl e]
  | _, _, .snd e, τ, s, n => by simp only [unlabel, tr, tr_unlabel C lvl e]
  | _, _, .var _, _, _, _ => rfl
  | _, _, .call _, _, _, _ => rfl
  | _, _, .letS e e', τ, s, n => by simp only [unlabel, tr, unlabel_sites, tr_unlabel C lvl e, tr_unlabel C lvl e']
  | _, _, .letN e e', τ, s, n => by simp only [unlabel, tr, tr_unlabel C lvl e, tr_unlabel C lvl e']

theorem target_unlabel {a : Ty} (e : Tm [] a) (lvl : Nat) : target (unlabel e) lvl = target e lvl :=
  tr_unlabel kics lvl e .nil Supply.root 0

/-- **A generated program follows a term whatever its labels are.** So no proof of `Follows` can fix a place. -/
theorem follows_labels {α : Type} [Normalize α] {a : Ty} {o : Outputs α a} {t : α} {e e' : Tm [] a} {lvl : Nat}
    (he : unlabel e = unlabel e') : Follows o t e lvl ↔ Follows o t e' lvl := by
  unfold Follows
  rw [← target_unlabel e, he, target_unlabel e']

end Cleap.Trace.See
