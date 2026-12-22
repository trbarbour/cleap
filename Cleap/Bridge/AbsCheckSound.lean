import Cleap.Bridge.AbsCheck

/-!
# Cleap.Bridge.AbsCheckSound: the checker is sound

A part of the library of absence rules; `Cleap.Bridge.AbsCases` describes the whole and imports every
part (split in step I14.2, with names and statements unchanged).

`checkX_sound`, the one theorem that a search relies on (K5).
-/

open KicsLean (Valuation)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Complement
open Cleap.Source (Ctx Ty Tm Env Val Derives Total linVal Var Rel)
open Cleap.Bridge.Graph (iface mem_iface_prog numGraph)
open Cleap.Bridge.PVal (gval)
open Cleap.Bridge.NEG4Absence (AbsRule AbsName AbsRuleN fstVal le_fstVal atomFalse atomFalse_spec
  atomFalse_of envAt srcSpec)
open Cleap.Bridge.NEG3Complement (Lin)
open Cleap.Bridge.NEG4Atom (Refusal)
open Cleap.Bridge.AbsRules (Excl Atom leadAtoms leadAtoms_holds Cert Root AbsRuleA AdmA split
  split_none split_some boundRelS boundRelS_holds srcLin srcLin_truth fail_excl choice_excl
  guardBody_excl letFree_excl caseZero_excl caseSucc_excl pairFst_excl pairSnd_excl guardHead?
  jointEmpty bounds)

namespace Cleap.Bridge.AbsCases

/-! ## Soundness of the checker of a given certificate (K5) -/

/-- **Closure under the structural rules** of a predicate on certificates and terms: what the
structural checker below needs of the property it establishes. -/
structure Closed {Δ : Ctx} (R : ∀ {b : Ty}, CertX → Tm Δ b → Prop) : Prop where
  fail : ∀ {b : Ty}, R .fail (.failed : Tm Δ b)
  choice : ∀ {b : Ty} {c₁ c₂ : CertX} {e₁ e₂ : Tm Δ b}, R c₁ e₁ → R c₂ e₂ →
    R (.choice c₁ c₂) (.choice e₁ e₂)
  guardBody : ∀ {b : Ty} {c : CertX} {g : Tm Δ .bit} {e : Tm Δ b}, R c e → R (.guardBody c) (.guard g e)
  pairFst : ∀ {b b' : Ty} {c : CertX} {e₁ : Tm Δ b} {e₂ : Tm Δ b'}, R c e₁ → R (.pairFst c) (.pair e₁ e₂)
  pairSnd : ∀ {b b' : Ty} {c : CertX} {e₁ : Tm Δ b} {e₂ : Tm Δ b'}, R c e₂ → R (.pairSnd c) (.pair e₁ e₂)

theorem checkG_sound {Δ : Ctx} {R : ∀ {b : Ty}, CertX → Tm Δ b → Prop} (hR : Closed R)
    {leaf : CertX → (b : Ty) → Tm Δ b → Bool}
    (hleaf : ∀ {c : CertX} {b : Ty} {e : Tm Δ b}, leaf c b e = true → R c e) :
    ∀ {c : CertX} {a : Ty} {e : Tm Δ a}, checkG leaf c e = true → R c e := by
  intro c
  induction c with
  | fail =>
    intro a e h
    cases e with
    | failed => exact hR.fail
    | _ => exact hleaf h
  | choice l r ihl ihr =>
    intro a e h
    cases e with
    | choice e₁ e₂ =>
      have h' := Bool.and_eq_true_iff.mp h
      exact hR.choice (ihl h'.1) (ihr h'.2)
    | _ => exact hleaf h
  | guardBody c ih =>
    intro a e h
    cases e with
    | guard g e => exact hR.guardBody (ih h)
    | _ => exact hleaf h
  | pairFst c ih =>
    intro a e h
    cases e with
    | pair e₁ e₂ => exact hR.pairFst (ih h)
    | _ => exact hleaf h
  | pairSnd c ih =>
    intro a e h
    cases e with
    | pair e₁ e₂ => exact hR.pairSnd (ih h)
    | _ => exact hleaf h
  | _ => intro a e h; exact hleaf h

theorem closed_indep {Δ : Ctx} : Closed (Δ := Δ) (fun c e => ∀ ρ, AbsRuleX c ρ e) where
  fail := fun _ => .fail
  choice := fun h₁ h₂ ρ => .choice (h₁ ρ) (h₂ ρ)
  guardBody := fun h ρ => .guardBody (h ρ)
  pairFst := fun h ρ => .pairFst (h ρ)
  pairSnd := fun h ρ => .pairSnd (h ρ)

theorem checkIndep_sound {Δ : Ctx} {a : Ty} {c : CertX} {e : Tm Δ a} (h : checkIndep c e = true) :
    ∀ ρ, AbsRuleX c ρ e :=
  checkG_sound (R := fun c e => ∀ ρ, AbsRuleX c ρ e) (leaf := fun _ _ _ => false) closed_indep
    (fun hl => by cases hl) h

theorem closed_all {Γ : Ctx} (ρ : Env Γ) :
    Closed (Δ := .nat :: Γ) (fun c e => ∀ u, AbsRuleX c (.cons u ρ) e) where
  fail := fun _ => .fail
  choice := fun h₁ h₂ u => .choice (h₁ u) (h₂ u)
  guardBody := fun h u => .guardBody (h u)
  pairFst := fun h u => .pairFst (h u)
  pairSnd := fun h u => .pairSnd (h u)

theorem checkAll_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {c : CertX} {e : Tm (.nat :: Γ) a}
    (h : checkAll ρ c e = true) : ∀ u, AbsRuleX c (.cons u ρ) e := by
  refine checkG_sound (R := fun c e => ∀ u, AbsRuleX c (.cons u ρ) e) (closed_all ρ) ?_ h
  intro c b e hl
  unfold leafAll at hl
  split at hl
  · exact fun u => .guardJoint (guardJoint_premise (jointEmptyB_sound hl u))
  · cases hl

theorem closed_succ {Γ : Ctx} (ρ : Env Γ) :
    Closed (Δ := .nat :: Γ) (fun c e => ∀ w, AbsRuleX c (.cons (.succ w) ρ) e) where
  fail := fun _ => .fail
  choice := fun h₁ h₂ u => .choice (h₁ u) (h₂ u)
  guardBody := fun h u => .guardBody (h u)
  pairFst := fun h u => .pairFst (h u)
  pairSnd := fun h u => .pairSnd (h u)

theorem checkSucc_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {c : CertX} {e : Tm (.nat :: Γ) a}
    (h : checkSucc ρ c e = true) : ∀ w, AbsRuleX c (.cons (.succ w) ρ) e := by
  refine checkG_sound (R := fun c e => ∀ w, AbsRuleX c (.cons (.succ w) ρ) e) (closed_succ ρ) ?_ h
  intro c b e hl
  unfold leafSucc at hl
  split at hl
  · exact fun w => .caseSucc rfl (checkIndep_sound hl _)
  · exact fun w => .guardJoint (guardJoint_premise (jointEmptyB_sound hl _))
  · cases hl

theorem projFalse_sound' {Γ : Ctx} {a : Ty} {ρ : Env Γ} {g : Tm Γ a} (h : projFalse ρ g = true) :
    ∃ (ha : a = .bit) (Δ : Ctx) (ch : Proj Γ Δ) (rel : Rel) (ts : List (Int × Var Δ .nat)) (k : Int),
      ha ▸ g = ch.tm (.atom rel ts k) ∧
        ∀ s, linVal (ch.env ρ) ts = some s → rel.test (s + k) = false := by
  induction g with
  | atom rel ts k => exact ⟨rfl, _, .nil, _, _, _, rfl, atomFalse_spec h⟩
  | let_ e₁ g _ ih =>
    cases e₁ with
    | fst p =>
      cases p with
      | var x =>
        obtain ⟨ha, hr⟩ := ih h
        cases ha
        obtain ⟨Δ, ch, rel, ts, k, he, hf⟩ := hr
        exact ⟨rfl, Δ, .fst x ch, rel, ts, k, congrArg _ he, hf⟩
      | _ => cases h
    | snd p =>
      cases p with
      | var x =>
        obtain ⟨ha, hr⟩ := ih h
        cases ha
        obtain ⟨Δ, ch, rel, ts, k, he, hf⟩ := hr
        exact ⟨rfl, Δ, .snd x ch, rel, ts, k, congrArg _ he, hf⟩
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem projFalse_sound {Γ : Ctx} {ρ : Env Γ} {g : Tm Γ .bit} (h : projFalse ρ g = true) :
    ∃ (Δ : Ctx) (ch : Proj Γ Δ) (rel : Rel) (ts : List (Int × Var Δ .nat)) (k : Int),
      g = ch.tm (.atom rel ts k) ∧ ∀ s, linVal (ch.env ρ) ts = some s → rel.test (s + k) = false :=
  let ⟨_, Δ, ch, rel, ts, k, he, hf⟩ := projFalse_sound' h
  ⟨Δ, ch, rel, ts, k, he, hf⟩

theorem anyFalse_sound {Γ : Ctx} {ρ : Env Γ} :
    ∀ {cs : List (Atom Γ)}, anyFalse ρ cs = true → (∀ c ∈ cs, c.Holds ρ) → False
  | [], h, _ => by cases h
  | c :: cs, h, hall => by
    have h' : (!c.holds? ρ || anyFalse ρ cs) = true := h
    cases hc : c.holds? ρ with
    | false =>
      rw [Atom.holds?_iff.mpr (hall c (.head _))] at hc; cases hc
    | true =>
      rw [hc] at h'
      exact anyFalse_sound h' (fun d hd => hall d (.tail _ hd))

theorem anyFalse_complete {Γ : Ctx} {ρ : Env Γ} :
    ∀ {cs : List (Atom Γ)}, anyFalse ρ cs = false → ∀ c ∈ cs, c.Holds ρ
  | [], _, _, hm => nomatch hm
  | c :: cs, h, d, hd => by
    have h' : (!c.holds? ρ || anyFalse ρ cs) = false := h
    cases hc : c.holds? ρ with
    | false => rw [hc] at h'; cases h'
    | true =>
      rw [hc] at h'
      cases hd with
      | head => exact Atom.holds?_iff.mp hc
      | tail _ hd => exact anyFalse_complete h' d hd

theorem checkLet_sound {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {c : CertX} {body : Tm (b :: Γ) a}
    (h : checkLet ρ c body = true) : ∀ u, AbsRuleX c (.cons u ρ) body := by
  unfold checkLet at h
  split at h
  · exact checkAll_sound h
  · exact fun u => checkIndep_sound h _

/-- **The checker is sound** (B2): the relation holds at an accepted certificate. -/
theorem checkX_sound : ∀ {c : CertX} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a},
    checkX c ρ e = true → AbsRuleX c ρ e := by
  intro c
  induction c with
  | guardAtom =>
    intro Γ a ρ e h
    cases e with
    | guard g e =>
      cases g with
      | atom rel ts k => exact .guardAtom (atomFalse_spec h)
      | _ => cases h
    | _ => cases h
  | guardProjAtom =>
    intro Γ a ρ e h
    cases e with
    | guard g e =>
      cases g with
      | let_ e₁ g =>
        cases e₁ with
        | fst p =>
          cases p with
          | var x =>
            cases g with
            | atom rel ts k => exact .guardProjAtom (atomFalse_spec h)
            | _ => cases h
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | guardProj =>
    intro Γ a ρ e h
    cases e with
    | guard g e =>
      obtain ⟨Δ, ch, rel, ts, k, rfl, hf⟩ := projFalse_sound h
      exact .guardProj ch hf
    | _ => cases h
  | fail =>
    intro Γ a ρ e h
    cases e with
    | failed => exact .fail
    | _ => cases h
  | choice l r ihl ihr =>
    intro Γ a ρ e h
    cases e with
    | choice e₁ e₂ =>
      have h' := Bool.and_eq_true_iff.mp h
      exact .choice (ihl h'.1) (ihr h'.2)
    | _ => cases h
  | guardJoint =>
    intro Γ a ρ e h
    exact .guardJoint (anyFalse_sound h)
  | guardBody c ih =>
    intro Γ a ρ e h
    cases e with
    | guard g e => exact .guardBody (ih h)
    | _ => cases h
  | letFree c ih =>
    intro Γ a ρ e h
    cases e with
    | let_ e₁ body =>
      cases e₁ with
      | free => exact .letFree (checkLet_sound h)
      | _ => cases h
    | _ => cases h
  | letCases cz cs ihz ihs =>
    intro Γ a ρ e h
    cases e with
    | @let_ _ b _ e₁ body =>
      cases b <;> cases e₁ <;> first
        | cases h; done
        | exact .letCases (ihz (Bool.and_eq_true_iff.mp h).1) (checkSucc_sound (Bool.and_eq_true_iff.mp h).2)
    | _ => cases h
  | caseZero c ih =>
    intro Γ a ρ e h
    cases e with
    | caseNat s z f =>
      cases s with
      | var x =>
        change (match ρ.get x with | .nzero => checkX c ρ z | _ => false) = true at h
        cases hx : ρ.get x with
        | nzero => rw [hx] at h; exact .caseZero hx (ih h)
        | _ => rw [hx] at h; cases h
      | _ => cases h
    | _ => cases h
  | caseSucc c ih =>
    intro Γ a ρ e h
    cases e with
    | caseNat s z f =>
      cases s with
      | var x =>
        change (match ρ.get x with | .succ u => checkX c (.cons u ρ) f | _ => false) = true at h
        cases hx : ρ.get x with
        | succ u => rw [hx] at h; exact .caseSucc hx (ih h)
        | _ => rw [hx] at h; cases h
      | _ => cases h
    | _ => cases h
  | pairFst c ih =>
    intro Γ a ρ e h
    cases e with
    | pair e₁ e₂ => exact .pairFst (ih h)
    | _ => cases h
  | pairSnd c ih =>
    intro Γ a ρ e h
    cases e with
    | pair e₁ e₂ => exact .pairSnd (ih h)
    | _ => cases h
  | freeN n ls =>
    intro Γ a ρ e h
    rw [checkX_freeN] at h
    split at h
    · rename_i body hp
      exact .freeN hp h
    · cases h
  | parity n i d =>
    intro Γ a ρ e h
    rw [checkX_parity] at h
    split at h
    · rename_i body hp
      exact .parity hp h
    · cases h

end Cleap.Bridge.AbsCases
