import Cleap.Bridge.AbsPropose

/-!
# Cleap.Bridge.AbsDirected: the search directed by the enabled roots

A part of the library of absence rules; `Cleap.Bridge.AbsCases` describes the whole and imports every
part (split in step I14.2, with names and statements unchanged).

A certificate whose root is the one asked for (`findAtX`, A4.1, A4.2), and the same search on a shared summary (`findAtXS`).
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

/-! ## A4.1, A4.2: the search directed by the enabled roots, value-free (step A4, T1, T2, T8)

The checker of the extended library asks each enabled root in table order for a certificate whose
root is that root (`findAtX`): it never takes one tree and filters its root. The subproofs come from
the fixed library (`absCertP?`, any root), so a disabled root may appear below the top, where the
printed explanation names it. The search reads no value: admissibility in the extended library
doesn't (every scheme has scope *no result*), so the value-facing search is this one (T3).

**Exactness is local** (T8, `exactRootX`; since step A5 per input, `exactKindX` and `exactAtX`). For the roots whose certificate is fixed by the root
(`guardAtom`, `guardProjAtom`, `guardProj`, `fail`, `guardJoint`) and for `letFree`, whose subtree is
decided exactly by the proposers of a certificate at every value (`uniP_complete`,
`indepP_complete`), an empty result proves that no certificate with that root is admissible. For the
structural roots the subproof comes from a search that isn't exact, and for `freeN` and `parity` the
candidates are a heuristic's: an empty result there is "no certificate found". -/

/-- The leaf of a check at every value with the joint test `jt` (`leafAll` at `jt := jointEmptyB ρ`). -/
def leafJ {Δ : Ctx} (jt : (b : Ty) → Tm Δ b → Bool) : CertX → (b : Ty) → Tm Δ b → Bool
  | .guardJoint, b, e => jt b e
  | _, _, _ => false

/-- A term that isn't a guard has no leading atoms. -/
theorem leadAtoms_eq_nil {Γ : Ctx} {a : Ty} {e : Tm Γ a} (h : ∀ g e', e ≠ .guard g e') :
    leadAtoms e = [] := by
  cases e with
  | guard g e' => exact absurd rfl (h g e')
  | _ => rfl

/-- The bounds procedure finds no contradiction without leading atoms. -/
theorem jointEmptyB_of_nil {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm (.nat :: Γ) a}
    (h : leadAtoms e = []) : jointEmptyB ρ e = false := by
  unfold jointEmptyB
  rw [h]
  rfl

/-- **`uniG` proposes only certificates that check** at every value of the innermost binding. -/
theorem uniG_sound {Δ : Ctx} {jt : (b : Ty) → Tm Δ b → Bool} :
    ∀ {a : Ty} {e : Tm Δ a} {c : CertX}, uniG jt e = some c → checkG (leafJ jt) c e = true := by
  intro a e
  induction e with
  | failed => intro c h; cases h; rfl
  | choice e₁ e₂ ih₁ ih₂ =>
    intro c h
    unfold uniG at h
    split at h
    · rename_i c₁ c₂ h₁ h₂
      cases h
      show (checkG (leafJ jt) c₁ e₁ && checkG (leafJ jt) c₂ e₂) = true
      rw [ih₁ h₁, ih₂ h₂]; rfl
    · cases h
  | guard g e ihg ih =>
    intro c h
    unfold uniG at h
    split at h
    · rename_i hj; cases h; exact hj
    · obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih hc'
  | pair e₁ e₂ ih₁ ih₂ =>
    intro c h
    unfold uniG at h
    split at h
    · rename_i c' hc'; cases h; exact ih₁ hc'
    · obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ih₂ hc'
  | _ => intro c h; cases h

/-- **`uniG` is complete**: where it proposes nothing, no certificate checks at every value. -/
theorem uniG_complete {Δ : Ctx} {jt : (b : Ty) → Tm Δ b → Bool}
    (hjt : ∀ {b : Ty} {e : Tm Δ b}, (∀ g e', e ≠ .guard g e') → jt b e = false) :
    ∀ {a : Ty} {e : Tm Δ a}, uniG jt e = none → ∀ c, checkG (leafJ jt) c e = false := by
  intro a e
  induction e with
  | failed => intro h; cases h
  | choice e₁ e₂ ih₁ ih₂ =>
    intro h c
    have hn : jt _ (.choice e₁ e₂) = false := hjt (fun _ _ h => by cases h)
    cases c with
    | choice l r =>
      show (checkG (leafJ jt) l e₁ && checkG (leafJ jt) r e₂) = false
      unfold uniG at h
      cases h₁ : uniG jt e₁ with
      | none => rw [ih₁ hjt h₁ l]; rfl
      | some c₁ =>
        cases h₂ : uniG jt e₂ with
        | none => rw [ih₂ hjt h₂ r, Bool.and_false]
        | some c₂ => rw [h₁, h₂] at h; cases h
    | guardJoint => exact hn
    | _ => rfl
  | guard g e ihg ih =>
    intro h c
    unfold uniG at h
    split at h
    · cases h
    · rename_i hj
      have hn : uniG jt e = none := Option.map_eq_none_iff.mp h
      cases c with
      | guardBody c => exact ih hjt hn c
      | guardJoint => exact Bool.eq_false_iff.mpr hj
      | _ => rfl
  | pair e₁ e₂ ih₁ ih₂ =>
    intro h c
    have hn : jt _ (.pair e₁ e₂) = false := hjt (fun _ _ h => by cases h)
    unfold uniG at h
    split at h
    · cases h
    · rename_i h₁
      have h₂ : uniG jt e₂ = none := Option.map_eq_none_iff.mp h
      cases c with
      | pairFst c => exact ih₁ hjt h₁ c
      | pairSnd c => exact ih₂ hjt h₂ c
      | guardJoint => exact hn
      | _ => rfl
  | _ =>
    intro _ c
    cases c with
    | guardJoint => exact hjt (fun _ _ h => by cases h)
    | _ => rfl

/-- `leafAll` is the leaf at every value with the bounds procedure. -/
theorem checkAll_eq {Γ : Ctx} {a : Ty} (ρ : Env Γ) (c : CertX) (e : Tm (.nat :: Γ) a) :
    checkAll ρ c e = checkG (leafJ fun _ e => jointEmptyB ρ e) c e := by
  unfold checkAll
  congr 1
  funext c b e
  cases c <;> rfl

/-- **The proposal of a certificate at every value is sound** (L5's premise). -/
theorem uniP_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm (.nat :: Γ) a} {c : CertX}
    (h : uniP ρ e = some c) : checkAll ρ c e = true := by
  rw [checkAll_eq]; exact uniG_sound h

/-- **… and complete**: where it proposes nothing, no certificate is valid by L5's check. -/
theorem uniP_complete {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm (.nat :: Γ) a}
    (h : uniP ρ e = none) (c : CertX) : checkAll ρ c e = false := by
  rw [checkAll_eq]
  exact uniG_complete (fun hg => jointEmptyB_of_nil (leadAtoms_eq_nil hg)) h c

/-- `indepP` is `uniG` with a joint test that never passes. -/
theorem indepP_eq {Δ : Ctx} : ∀ {a : Ty} (e : Tm Δ a), indepP e = uniG (fun _ _ => false) e := by
  intro a e
  induction e with
  | failed => rfl
  | choice e₁ e₂ ih₁ ih₂ => unfold indepP uniG; rw [ih₁, ih₂]
  | guard g e _ ih => unfold indepP uniG; rw [ih]; rfl
  | pair e₁ e₂ ih₁ ih₂ => unfold indepP uniG; rw [ih₁, ih₂]
  | _ => rfl

theorem checkIndep_eq {Δ : Ctx} {a : Ty} (c : CertX) (e : Tm Δ a) :
    checkIndep c e = checkG (leafJ fun _ _ => false) c e := by
  unfold checkIndep
  congr 1
  funext c b e
  cases c <;> rfl

theorem indepP_sound {Δ : Ctx} {a : Ty} {e : Tm Δ a} {c : CertX} (h : indepP e = some c) :
    checkIndep c e = true := by
  rw [checkIndep_eq]; rw [indepP_eq] at h; exact uniG_sound h

theorem indepP_complete {Δ : Ctx} {a : Ty} {e : Tm Δ a} (h : indepP e = none) (c : CertX) :
    checkIndep c e = false := by
  rw [checkIndep_eq]; rw [indepP_eq] at h; exact uniG_complete (fun _ => rfl) h c

/-- L5's subtree proposed for a binder of any type, as `checkLet` checks it: by the bounds
procedure at every value for a number, else valid at every environment. -/
def letFreeP {Γ : Ctx} {a b : Ty} (ρ : Env Γ) (body : Tm (b :: Γ) a) : Option CertX :=
  match b, body with
  | .nat, body => uniP ρ body
  | _, body => indepP body

theorem letFreeP_sound {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {body : Tm (b :: Γ) a} {c : CertX}
    (h : letFreeP ρ body = some c) : checkLet ρ c body = true := by
  cases b with
  | nat => exact uniP_sound h
  | _ => exact indepP_sound h

theorem letFreeP_complete {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {body : Tm (b :: Γ) a}
    (h : letFreeP ρ body = none) (c : CertX) : checkLet ρ c body = false := by
  cases b with
  | nat => exact uniP_complete h c
  | _ => exact indepP_complete h c

/-- **A proposal function** (untrusted): a certificate for a term at an environment, or nothing. The
search for subproofs of the candidates (`candsAtW`) is parametrised by it: `propose P` (no summary)
or `proposeS P` (one leading-atom summary per proposal call, step A5 Z6). -/
abbrev PropFn : Type := {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Option CertX

/-- A proposal, returned only if the checker accepts it (`absCertP?` for any proposal function). -/
def checkedBy {Γ : Ctx} {a : Ty} (prop : PropFn) (ρ : Env Γ) (e : Tm Γ a) : Option CertX :=
  match prop ρ e with
  | some c => if checkX c ρ e then some c else none
  | none => none

/-- **The candidates for a root** (T1): certificates whose root is `r`, the subproofs from the fixed
library (`checkedBy prop`: a proposal function, checked; any root). A chain of private numbers is tried at every
length, the whole chain first; the linear multipliers and the divisor are proposed as by
`chainP`. -/
def candsAtW {Γ : Ctx} {a : Ty} (prop : PropFn) (P : Proposer) (r : RootX) (ρ : Env Γ) (e : Tm Γ a) :
    List CertX :=
  match r with
  | .guardAtom => [.guardAtom]
  | .guardProjAtom => [.guardProjAtom]
  | .guardProj => [.guardProj]
  | .fail => [.fail]
  | .guardJoint => [.guardJoint]
  | .choice => match e with
    | .choice e₁ e₂ => match checkedBy prop ρ e₁, checkedBy prop ρ e₂ with
      | some c₁, some c₂ => [.choice c₁ c₂]
      | _, _ => []
    | _ => []
  | .guardBody => match e with
    | .guard _ e' => (checkedBy prop ρ e').toList.map .guardBody
    | _ => []
  | .letFree => match e with
    | .let_ .free body => (letFreeP ρ body).toList.map .letFree
    | _ => []
  | .letCases => match e with
    | .let_ (a := .nat) .free body => match prop (.cons .nzero ρ) body, succP ρ body with
      | some cz, some cs => [.letCases cz cs]
      | _, _ => []
    | _ => []
  | .caseZero => match e with
    | .caseNat (.var x) z _ => match ρ.get x with
      | .nzero => (checkedBy prop ρ z).toList.map .caseZero
      | _ => []
    | _ => []
  | .caseSucc => match e with
    | .caseNat (.var x) _ f => match ρ.get x with
      | .succ u => (checkedBy prop (.cons u ρ) f).toList.map .caseSucc
      | _ => []
    | _ => []
  | .pairFst => match e with
    | .pair e₁ _ => (checkedBy prop ρ e₁).toList.map .pairFst
    | _ => []
  | .pairSnd => match e with
    | .pair _ e₂ => (checkedBy prop ρ e₂).toList.map .pairSnd
    | _ => []
  | .freeN => (List.range (chainLen e + 1)).reverse.filterMap fun n =>
      match peel n e with
      | some body => (findRefutN P n ρ (leadAtoms body)).map (.freeN n)
      | none => none
  | .parity => (List.range (chainLen e + 1)).reverse.filterMap fun n =>
      match peel n e with
      | some body => (findParity n ρ (leadAtoms body)).map fun (i, d) => .parity n i d
      | none => none


/-- **The candidates for a root** with `propose P` for the subproofs (no summary): the reference
search of steps A3 and A4. -/
def candsAt {Γ : Ctx} {a : Ty} (P : Proposer) (r : RootX) (ρ : Env Γ) (e : Tm Γ a) : List CertX :=
  candsAtW (fun ρ e => propose P ρ e) P r ρ e

/-- **The search for one root** (T1, T2): the supplied certificates with that root, then the
candidates; the first with that root that the checker accepts. Value-free. -/
def findAtX {Γ : Ctx} {a : Ty} (P : Proposer) (hints : List CertX) (r : RootX) (ρ : Env Γ)
    (e : Tm Γ a) : Option CertX :=
  (hints ++ candsAt P r ρ e).find? fun c => c.root == r && checkX c ρ e

/-- **B1, soundness**: the certificate has the requested root and checks. -/
theorem findAtX_sound {Γ : Ctx} {a : Ty} {P : Proposer} {hints : List CertX} {r : RootX}
    {ρ : Env Γ} {e : Tm Γ a} {c : CertX} (h : findAtX P hints r ρ e = some c) :
    c.root = r ∧ checkX c ρ e = true := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact hp

/-- **The roots where the search is exact** (T8). -/
def exactRootX : RootX → Bool
  | .guardAtom | .guardProjAtom | .guardProj | .fail | .guardJoint | .letFree => true
  | _ => false

/-- A certificate with a root whose certificate is fixed by the root is that certificate. -/
theorem eq_of_root_nullary {Γ : Ctx} {a : Ty} {P : Proposer} {ρ : Env Γ} {e : Tm Γ a} {c : CertX}
    {r : RootX} (hc : c.root = r)
    (hr : r = .guardAtom ∨ r = .guardProjAtom ∨ r = .guardProj ∨ r = .fail ∨ r = .guardJoint) :
    c ∈ candsAt (Γ := Γ) (a := a) P r ρ e := by
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> cases c <;> cases hc <;> exact .head _

/-- **B1, exactness within the stated fragment** (T8): at a root where the search is exact, an empty
result means that no certificate with that root checks. -/
theorem findAtX_exact {Γ : Ctx} {a : Ty} {P : Proposer} {hints : List CertX} {r : RootX}
    {ρ : Env Γ} {e : Tm Γ a} (hx : exactRootX r = true) (h : findAtX P hints r ρ e = none)
    (c : CertX) (hc : c.root = r) : checkX c ρ e = false := by
  have hno := List.find?_eq_none.mp h
  have hcand : ∀ c', c' ∈ candsAt P r ρ e → c'.root = r → checkX c' ρ e = false := by
    intro c' hm hr'
    have := hno c' (List.mem_append_right _ hm)
    simp only [Bool.and_eq_true, beq_iff_eq, not_and] at this
    exact Bool.eq_false_iff.mpr (this hr')
  cases r with
  | guardAtom => exact hcand c (eq_of_root_nullary hc (.inl rfl)) hc
  | guardProjAtom => exact hcand c (eq_of_root_nullary hc (.inr (.inl rfl))) hc
  | guardProj => exact hcand c (eq_of_root_nullary hc (.inr (.inr (.inl rfl)))) hc
  | fail => exact hcand c (eq_of_root_nullary hc (.inr (.inr (.inr (.inl rfl))))) hc
  | guardJoint => exact hcand c (eq_of_root_nullary hc (.inr (.inr (.inr (.inr rfl))))) hc
  | letFree =>
    cases c with
    | letFree c' =>
      cases e with
      | let_ e₁ body =>
        cases e₁ with
        | free =>
          show checkLet ρ c' body = false
          cases hl : letFreeP ρ body with
          | none => exact letFreeP_complete hl c'
          | some c₁ =>
            have hm : CertX.letFree c₁ ∈ candsAt P .letFree ρ (.let_ .free body) := by
              show CertX.letFree c₁ ∈ (letFreeP ρ body).toList.map CertX.letFree
              rw [hl]; exact .head _
            have h1 := hcand _ hm rfl
            have h2 : checkLet ρ c₁ body = true := letFreeP_sound hl
            have h3 : checkX (.letFree c₁) ρ (.let_ .free body) = checkLet ρ c₁ body := rfl
            rw [h3, h2] at h1; cases h1
        | _ => rfl
      | _ => rfl
    | _ => cases hc
  | _ => cases hx

/-- The proposal function of one call: with the leading-atom summary (`share`) or without. -/
def proposeWith (share : Bool) (P : Proposer) : PropFn :=
  fun ρ e => if share then proposeS P ρ none e else propose P ρ e

theorem proposeWith_eq (share : Bool) (P : Proposer) {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) :
    proposeWith share P ρ e = propose P ρ e := by
  cases share
  · rfl
  · exact proposeS_eq e ρ none .none

/-- **The search for one root, with sharing on or off** (Z6): `findAtX` with `proposeWith share`
for the subproofs; the check of each candidate is `checkX`, which reads no summary. -/
def findAtXS {Γ : Ctx} {a : Ty} (share : Bool) (P : Proposer) (hints : List CertX) (r : RootX)
    (ρ : Env Γ) (e : Tm Γ a) : Option CertX :=
  (hints ++ candsAtW (proposeWith share P) P r ρ e).find? fun c => c.root == r && checkX c ρ e

/-- **Z6: the reply doesn't depend on sharing**: with sharing on or off the search returns what
`findAtX` returns. -/
theorem findAtXS_eq {Γ : Ctx} {a : Ty} (share : Bool) (P : Proposer) (hints : List CertX) (r : RootX)
    (ρ : Env Γ) (e : Tm Γ a) : findAtXS share P hints r ρ e = findAtX P hints r ρ e := by
  have hp : @proposeWith share P = fun {Γ} {a} (ρ : Env Γ) (e : Tm Γ a) => propose P ρ e := by
    funext Γ a ρ e; exact proposeWith_eq share P ρ e
  unfold findAtXS findAtX candsAt
  rw [hp]

end Cleap.Bridge.AbsCases
