import Cleap.Bridge.AbsRules
library_module bridge

/-!
# Cleap.Bridge.AbsSearch: admissible certificates, and a search that knows its roots (step R2.1, R2.2)

doc/TASK-R2.md B1–B6, B14, C1, C2, C4; Fable's ruling 1 on R2 (`/mnt/project-files/r2/fable-ruling.md`,
items 1, 2, 7).

Step A1's checker `absCert?` returns one certificate, chosen by the head of the term; a table that
filters that one answer by its root misses a valid certificate with another root (the pair of two
failures: the checker returns `pairFst`, and `pairSnd` is valid too; T1). This module searches **by
root**.

* **Admissible certificates** (`AdmA`, B3): the fixed library the search decides. It differs from
  `AbsRuleA` at one rule only: `letFree`'s universal premise is replaced by the checked procedure
  `jointEmpty` with the subproof `guardJoint` (number binder only). `AdmA → AbsRuleA`
  (`AdmA.toAbsRuleA`); for a certificate without `letFree` the two coincide (`AbsRuleA.toAdmA`). A
  table's evidence is an admissible certificate with an enabled root.
* **The search for one certificate** (`admCert?`), complete for `AdmA` (`admCert?_complete`): it
  reuses one certificate per subterm, and never enumerates combinations of subproofs (B6). Its
  counting twin `admCertN` reports how many subterms it visits (T2).
* **The search at a root** (`rootCert?`): dispatches on the term's head for the named root, and calls
  `admCert?` on the immediate subterms (B3: subproofs come from the whole library). Exact per root
  (`rootCert?_iff`, C2).
* **One summary per chain** (step R4.5, S10): `admCertS` and `rootCertS?` find the first false
  leading atom in one pass and inspect nothing more below it; they return what `admCert?` and
  `rootCert?` return (`admCertS_eq`, `rootCertS?_eq`, A4 of step R4). They served step A1's library
  (`libAVChecker`, `libRootChecker`, retired in step A5); the command's search is step A4's
  (`AbsCases.findAtX`).
* **The table search** (`searchT`, B5, C1): the roots of the table in order, the first that has a
  certificate. An empty result excludes every enabled root. **All names** (`listT`, B4, C2): every
  enabled root that has a certificate, with one checked tree each.
* **NEG4's leaves** (B14, C4): `AbsRuleN n ρ e ↔ AbsRuleA (AbsName.leaf n) ρ e ↔ AdmA …`.
-/

open Cleap.Source (Ctx Ty Tm Env Val Derives Total linVal Var Rel)
open Cleap.Bridge.NEG4Absence (AbsRule AbsName AbsRuleN fstVal atomFalse atomFalse_spec atomFalse_of)

namespace Cleap.Bridge.AbsRules

/-! ## The leading atoms, decided -/

/-- Whether an atom holds at `ρ`. -/
def Atom.holds? {Γ : Ctx} (ρ : Env Γ) (c : Atom Γ) : Bool :=
  match linVal ρ c.ts with
  | some s => c.rel.test (s + c.k)
  | none => false

theorem Atom.holds?_iff {Γ : Ctx} {ρ : Env Γ} {c : Atom Γ} : c.holds? ρ = true ↔ c.Holds ρ := by
  unfold Atom.holds? Atom.Holds Atom.tm
  rw [Derives.atom_one_iff]
  cases h : linVal ρ c.ts with
  | none => exact ⟨(fun e => nomatch e), (fun ⟨_, e, _⟩ => nomatch e)⟩
  | some s => exact ⟨fun e => ⟨s, rfl, e⟩, fun ⟨_, e, t⟩ => by cases e; exact t⟩

/-- Whether some leading atom is false at `ρ`: the premise of `guardJoint`, decided. -/
def jointFalse {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Bool :=
  (leadAtoms e).any fun c => !c.holds? ρ

theorem jointFalse_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} :
    jointFalse ρ e = true ↔ ((∀ c ∈ leadAtoms e, c.Holds ρ) → False) := by
  constructor
  · intro h hall
    obtain ⟨c, hm, hc⟩ := List.any_eq_true.mp h
    rw [Atom.holds?_iff.mpr (hall c hm)] at hc
    cases hc
  · intro h
    cases hj : jointFalse ρ e with
    | true => rfl
    | false =>
      exfalso; apply h
      intro c hm
      apply Atom.holds?_iff.mp
      cases hc : c.holds? ρ with
      | true => rfl
      | false =>
        have : jointFalse ρ e = true := List.any_eq_true.mpr ⟨c, hm, by rw [hc]; rfl⟩
        rw [hj] at this; cases this

/-- A term with a false leading atom is a guard. -/
theorem jointFalse_guard {Γ : Ctx} {a : Ty} {ρ : Env Γ} :
    ∀ {e : Tm Γ a}, jointFalse ρ e = true → ∃ (g : Tm Γ .bit) (e' : Tm Γ a), e = .guard g e' := by
  intro e h
  cases e with
  | guard g e' => exact ⟨g, e', rfl⟩
  | _ => simp [jointFalse, leadAtoms] at h

/-! ## Admissible certificates (B3) -/

/-- **The admissible certificates**: the fixed library the search decides. As `AbsRuleA`, except
that `letFree` is checked by `jointEmpty` (number binder, subproof `guardJoint`). -/
inductive AdmA : {Γ : Ctx} → {a : Ty} → Cert → Env Γ → Tm Γ a → Prop where
  | guardAtom {Γ : Ctx} {a : Ty} {ρ : Env Γ} {rel : Rel} {ts : List (Int × Var Γ .nat)} {k : Int}
      {e : Tm Γ a} :
      (∀ s, linVal ρ ts = some s → rel.test (s + k) = false) →
      AdmA .guardAtom ρ (.guard (.atom rel ts k) e)
  | guardProjAtom {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} {rel : Rel} {x : Var Γ (.pair b c)}
      {ts : List (Int × Var (b :: Γ) .nat)} {k : Int} {e : Tm Γ a} :
      (∀ s, linVal (.cons (fstVal (ρ.get x)) ρ) ts = some s → rel.test (s + k) = false) →
      AdmA .guardProjAtom ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e)
  | fail {Γ : Ctx} {a : Ty} {ρ : Env Γ} : AdmA .fail ρ (.failed : Tm Γ a)
  | choice {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {c₁ c₂ : Cert} :
      AdmA c₁ ρ e₁ → AdmA c₂ ρ e₂ → AdmA (.choice c₁ c₂) ρ (.choice e₁ e₂)
  | guardJoint {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} :
      ((∀ c ∈ leadAtoms e, c.Holds ρ) → False) → AdmA .guardJoint ρ e
  | guardBody {Γ : Ctx} {a : Ty} {ρ : Env Γ} {g : Tm Γ .bit} {e : Tm Γ a} {c : Cert} :
      AdmA c ρ e → AdmA (.guardBody c) ρ (.guard g e)
  /-- `letFree`, checked: the bounds of the body's leading atoms on `y` meet empty. -/
  | letFree {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a} :
      jointEmpty ρ body = true → AdmA (.letFree .guardJoint) ρ (.let_ .free body)
  | caseZero {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ .nat} {z : Tm Γ a} {f : Tm (.nat :: Γ) a}
      {c : Cert} :
      ρ.get x = .nzero → AdmA c ρ z → AdmA (.caseZero c) ρ (.caseNat (.var x) z f)
  | caseSucc {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ .nat} {z : Tm Γ a} {f : Tm (.nat :: Γ) a}
      {u : Val .nat} {c : Cert} :
      ρ.get x = .succ u → AdmA c (.cons u ρ) f → AdmA (.caseSucc c) ρ (.caseNat (.var x) z f)
  | pairFst {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {c : Cert} :
      AdmA c ρ e₁ → AdmA (.pairFst c) ρ (.pair e₁ e₂)
  | pairSnd {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {c : Cert} :
      AdmA c ρ e₂ → AdmA (.pairSnd c) ρ (.pair e₁ e₂)

/-- **An admissible certificate is valid.** -/
theorem AdmA.toAbsRuleA {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a}
    (h : AdmA c ρ e) : AbsRuleA c ρ e := by
  induction h with
  | guardAtom hf => exact .guardAtom hf
  | guardProjAtom hf => exact .guardProjAtom hf
  | fail => exact .fail
  | choice _ _ ih₁ ih₂ => exact .choice ih₁ ih₂
  | guardJoint h => exact .guardJoint h
  | guardBody _ ih => exact .guardBody ih
  | letFree hj => exact .letFree (jointEmpty_sound hj)
  | caseZero hx _ ih => exact .caseZero hx ih
  | caseSucc hx _ ih => exact .caseSucc hx ih
  | pairFst _ ih => exact .pairFst ih
  | pairSnd _ ih => exact .pairSnd ih

/-- An admissible certificate excludes every total value. -/
theorem AdmA.excl {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a} (h : AdmA c ρ e) :
    Excl ρ e :=
  h.toAbsRuleA.excl

/-- Whether a certificate uses `letFree` nowhere. -/
def Cert.noLetFree : Cert → Bool
  | .choice l r => l.noLetFree && r.noLetFree
  | .guardBody c | .caseZero c | .caseSucc c | .pairFst c | .pairSnd c => c.noLetFree
  | .letFree _ => false
  | _ => true

/-- **Where admissible and valid coincide**: a certificate without `letFree`. -/
theorem AbsRuleA.toAdmA {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a}
    (h : AbsRuleA c ρ e) (hc : c.noLetFree = true) : AdmA c ρ e := by
  induction h with
  | guardAtom hf => exact .guardAtom hf
  | guardProjAtom hf => exact .guardProjAtom hf
  | fail => exact .fail
  | choice _ _ ih₁ ih₂ =>
    simp only [Cert.noLetFree, Bool.and_eq_true] at hc
    exact .choice (ih₁ hc.1) (ih₂ hc.2)
  | guardJoint h => exact .guardJoint h
  | guardBody _ ih => exact .guardBody (ih hc)
  | letFree _ _ => cases hc
  | caseZero hx _ ih => exact .caseZero hx (ih hc)
  | caseSucc hx _ ih => exact .caseSucc hx (ih hc)
  | pairFst _ ih => exact .pairFst (ih hc)
  | pairSnd _ ih => exact .pairSnd (ih hc)

/-! ## The search for one admissible certificate (B6) -/

/-- **The search**: one admissible certificate, by the term's head; one certificate per subterm. -/
def admCert? {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Option Cert
  | .failed => some .fail
  | .choice e₁ e₂ => match admCert? ρ e₁, admCert? ρ e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard g e => match guardHead? ρ g with
    | some c => some c
    | none => if jointFalse ρ (.guard g e) then some .guardJoint else (admCert? ρ e).map .guardBody
  | .let_ .free body => absCert?.letFree? ρ body
  | .caseNat (.var x) z f => match ρ.get x with
    | .nzero => (admCert? ρ z).map .caseZero
    | .succ u => (admCert? (.cons u ρ) f).map .caseSucc
    | _ => none
  | .pair e₁ e₂ => match admCert? ρ e₁ with
    | some c => some (.pairFst c)
    | none => (admCert? ρ e₂).map .pairSnd
  | _ => none

theorem guardHead?_admA {Γ : Ctx} {a : Ty} {ρ : Env Γ} {g : Tm Γ .bit} {c : Cert} (e : Tm Γ a)
    (h : guardHead? ρ g = some c) : AdmA c ρ (.guard g e) := by
  unfold guardHead? at h
  split at h
  · split at h
    · cases h; exact .guardAtom (atomFalse_spec (by assumption))
    · cases h
  · split at h
    · cases h; exact .guardProjAtom (atomFalse_spec (by assumption))
    · cases h
  · cases h

theorem letFree?_admA {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {body : Tm (b :: Γ) a} {c : Cert}
    (h : absCert?.letFree? ρ body = some c) : AdmA c ρ (.let_ .free body) := by
  unfold absCert?.letFree? at h
  split at h
  · split at h
    · rename_i hj; cases h; exact .letFree hj
    · cases h
  · cases h

/-- **The search is sound**: what it returns is admissible. -/
theorem admCert?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : Cert}
    (h : admCert? ρ e = some c) : AdmA c ρ e := by
  induction e generalizing c with
  | failed => cases h; exact .fail
  | choice e₁ e₂ ih₁ ih₂ =>
    simp only [admCert?] at h
    split at h
    · rename_i c₁ c₂ h₁ h₂; cases h; exact .choice (ih₁ h₁) (ih₂ h₂)
    · cases h
  | guard g e _ ih =>
    simp only [admCert?] at h
    split at h
    · rename_i c' hg; cases h; exact guardHead?_admA e hg
    · split at h
      · rename_i hj; cases h; exact .guardJoint (jointFalse_iff.mp hj)
      · cases hc : admCert? ρ e with
        | none => rw [hc] at h; cases h
        | some c' => rw [hc] at h; cases h; exact .guardBody (ih hc)
  | let_ e₁ body _ _ =>
    cases e₁ with
    | free => exact letFree?_admA h
    | _ => cases h
  | caseNat s z f _ ihz ihf =>
    cases s with
    | var x =>
      simp only [admCert?] at h
      split at h
      · rename_i hx
        cases hc : admCert? ρ z with
        | none => rw [hc] at h; cases h
        | some c' => rw [hc] at h; cases h; exact .caseZero hx (ihz hc)
      · rename_i u hx
        cases hc : admCert? (.cons u ρ) f with
        | none => rw [hc] at h; cases h
        | some c' => rw [hc] at h; cases h; exact .caseSucc hx (ihf hc)
      · cases h
    | _ => cases h
  | pair e₁ e₂ ih₁ ih₂ =>
    simp only [admCert?] at h
    split at h
    · rename_i c' h₁; cases h; exact .pairFst (ih₁ h₁)
    · cases hc : admCert? ρ e₂ with
      | none => rw [hc] at h; cases h
      | some c' => rw [hc] at h; cases h; exact .pairSnd (ih₂ hc)
  | _ => cases h

/-- On a guard, the search returns something where some leading atom is false. -/
theorem admCert?_guard_of_jointFalse {Γ : Ctx} {a : Ty} {ρ : Env Γ} {g : Tm Γ .bit} {e : Tm Γ a}
    (hj : jointFalse ρ (.guard g e) = true) : (admCert? ρ (.guard g e)).isSome = true := by
  simp only [admCert?]
  split
  · rfl
  · rw [if_pos hj]; rfl

/-- **The search is complete for the admissible certificates** (B6): where one exists, it returns
one (perhaps another). -/
theorem admCert?_complete {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a}
    (h : AdmA c ρ e) : (admCert? ρ e).isSome = true := by
  induction h with
  | guardAtom hf => simp only [admCert?, guardHead?, atomFalse_of hf, if_true]; rfl
  | guardProjAtom hf => simp only [admCert?, guardHead?, atomFalse_of hf, if_true]; rfl
  | fail => rfl
  | choice _ _ ih₁ ih₂ =>
    simp only [admCert?]
    obtain ⟨c₁, h₁⟩ := Option.isSome_iff_exists.mp ih₁
    obtain ⟨c₂, h₂⟩ := Option.isSome_iff_exists.mp ih₂
    rw [h₁, h₂]; rfl
  | guardJoint h =>
    obtain ⟨g, e', rfl⟩ := jointFalse_guard (jointFalse_iff.mpr h)
    exact admCert?_guard_of_jointFalse (jointFalse_iff.mpr h)
  | @guardBody _ _ ρ g e _ _ ih =>
    simp only [admCert?]
    split
    · rfl
    · split
      · rfl
      · obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp ih
        rw [hc]; rfl
  | letFree hj => simp only [admCert?, absCert?.letFree?, hj, if_true]; rfl
  | caseZero hx _ ih =>
    simp only [admCert?, hx]
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp ih
    rw [hc]; rfl
  | caseSucc hx _ ih =>
    simp only [admCert?, hx]
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp ih
    rw [hc]; rfl
  | pairFst _ ih =>
    simp only [admCert?]
    obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp ih
    rw [hc]; rfl
  | @pairSnd _ _ _ ρ e₁ _ _ _ ih =>
    simp only [admCert?]
    split
    · rfl
    · obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp ih
      rw [hc]; rfl

/-- **The search fails only where no admissible certificate exists.** -/
theorem admCert?_none {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (h : admCert? ρ e = none)
    (c : Cert) : ¬ AdmA c ρ e := fun hc => by
  have := admCert?_complete hc
  rw [h] at this; cases this

/-! ## The counting twin (T2) -/

/-- The search with the number of subterms it visits. -/
def admCertN {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Option Cert × Nat
  | .failed => (some .fail, 1)
  | .choice e₁ e₂ =>
    let r₁ := admCertN ρ e₁
    let r₂ := admCertN ρ e₂
    (match r₁.1, r₂.1 with
      | some c₁, some c₂ => some (.choice c₁ c₂)
      | _, _ => none, r₁.2 + r₂.2 + 1)
  | .guard g e => match guardHead? ρ g with
    | some c => (some c, 1)
    | none => if jointFalse ρ (.guard g e) then (some .guardJoint, 1)
      else let r := admCertN ρ e; (r.1.map .guardBody, r.2 + 1)
  | .let_ .free body => (absCert?.letFree? ρ body, 1)
  | .caseNat (.var x) z f => match ρ.get x with
    | .nzero => let r := admCertN ρ z; (r.1.map .caseZero, r.2 + 1)
    | .succ u => let r := admCertN (.cons u ρ) f; (r.1.map .caseSucc, r.2 + 1)
    | _ => (none, 1)
  | .pair e₁ e₂ =>
    let r₁ := admCertN ρ e₁
    match r₁.1 with
    | some c => (some (.pairFst c), r₁.2 + 1)
    | none => let r₂ := admCertN ρ e₂; (r₂.1.map .pairSnd, r₁.2 + r₂.2 + 1)
  | _ => (none, 1)

/-- The counting twin returns the search's certificate. -/
theorem admCertN_fst {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) :
    (admCertN ρ e).1 = admCert? ρ e := by
  induction e with
  | failed => rfl
  | choice e₁ e₂ ih₁ ih₂ => simp only [admCertN, admCert?, ih₁, ih₂]
  | guard g e _ ih =>
    simp only [admCertN, admCert?]
    split
    · rfl
    · split
      · rfl
      · simp only [ih]
  | let_ e₁ body _ _ => cases e₁ <;> rfl
  | caseNat s z f _ ihz ihf =>
    cases s with
    | var x =>
      simp only [admCertN, admCert?]
      split <;> simp only [ihz, ihf]
    | _ => rfl
  | pair e₁ e₂ ih₁ ih₂ =>
    simp only [admCertN, admCert?]
    rw [ih₁]
    split <;> simp only [ih₂]
  | _ => rfl

/-- The number of nodes of a term. -/
def tmSize {Γ : Ctx} {a : Ty} : Tm Γ a → Nat
  | .let_ e b => tmSize e + tmSize b + 1
  | .choice e₁ e₂ => tmSize e₁ + tmSize e₂ + 1
  | .pair e₁ e₂ => tmSize e₁ + tmSize e₂ + 1
  | .eq e₁ e₂ => tmSize e₁ + tmSize e₂ + 1
  | .guard g e => tmSize g + tmSize e + 1
  | .fst e => tmSize e + 1
  | .snd e => tmSize e + 1
  | .succ e => tmSize e + 1
  | .caseBit s e₁ e₂ => tmSize s + tmSize e₁ + tmSize e₂ + 1
  | .caseNat s z f => tmSize s + tmSize z + tmSize f + 1
  | .recNat s z f => tmSize s + tmSize z + tmSize f + 1
  | _ => 1

/-- **A6 (step R3, Q12): the counted visits of the search are bounded by the size of the term.**

It bounds nothing else. The count is of recursive visits: `jointFalse` can rescan the leading guards
at each suffix of a guard chain (so the atoms inspected can grow with the square of the chain's
length), a node whose bounds check (`absCert?.letFree?`) runs counts as one visit, and atom
inspections are not counted here (they are measured separately, doc/reports/REPORT-R3.md). -/
theorem admCertN_le_size {Γ : Ctx} {a : Ty} (e : Tm Γ a) : ∀ ρ : Env Γ, (admCertN ρ e).2 ≤ tmSize e := by
  induction e with
  | failed => intro _; exact Nat.le_refl _
  | choice e₁ e₂ ih₁ ih₂ =>
    intro ρ
    simp only [admCertN, tmSize]
    exact Nat.succ_le_succ (Nat.add_le_add (ih₁ ρ) (ih₂ ρ))
  | guard g e _ ih =>
    intro ρ
    simp only [admCertN, tmSize]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · split
      · exact Nat.succ_le_succ (Nat.zero_le _)
      · exact Nat.succ_le_succ (Nat.le_trans (ih ρ) (Nat.le_add_left _ _))
  | let_ e₁ body _ _ =>
    intro ρ
    cases e₁ <;> exact Nat.succ_le_succ (Nat.zero_le _)
  | caseNat s z f _ ihz ihf =>
    intro ρ
    cases s with
    | var x =>
      simp only [admCertN, tmSize]
      split
      · have := ihz ρ; omega
      · rename_i u _
        have := ihf (.cons u ρ); omega
      · omega
    | _ => exact Nat.succ_le_succ (Nat.zero_le _)
  | pair e₁ e₂ ih₁ ih₂ =>
    intro ρ
    simp only [admCertN, tmSize]
    split
    · exact Nat.succ_le_succ (Nat.le_trans (ih₁ ρ) (Nat.le_add_right _ _))
    · exact Nat.succ_le_succ (Nat.add_le_add (ih₁ ρ) (ih₂ ρ))
  | _ => intro _; simp only [admCertN, tmSize]; omega

/-! ## The search at a root (B3, B4, C2) -/

/-- **The search at a root**: a certificate whose root is `r`, by the term's head; the subproofs
come from the whole library (`admCert?`), whichever roots they use. -/
def rootCert? {Γ : Ctx} {a : Ty} (r : Root) (ρ : Env Γ) : Tm Γ a → Option Cert
  | .failed => if r = .fail then some .fail else none
  | .choice e₁ e₂ =>
    if r = .choice then
      match admCert? ρ e₁, admCert? ρ e₂ with
      | some c₁, some c₂ => some (.choice c₁ c₂)
      | _, _ => none
    else none
  | .guard g e =>
    match r with
    | .guardAtom | .guardProjAtom => (guardHead? ρ g).filter (·.root = r)
    | .guardJoint => if jointFalse ρ (.guard g e) then some .guardJoint else none
    | .guardBody => (admCert? ρ e).map .guardBody
    | _ => none
  | .let_ .free body => if r = .letFree then absCert?.letFree? ρ body else none
  | .caseNat (.var x) z f =>
    match r, ρ.get x with
    | .caseZero, .nzero => (admCert? ρ z).map .caseZero
    | .caseSucc, .succ u => (admCert? (.cons u ρ) f).map .caseSucc
    | _, _ => none
  | .pair e₁ e₂ =>
    match r with
    | .pairFst => (admCert? ρ e₁).map .pairFst
    | .pairSnd => (admCert? ρ e₂).map .pairSnd
    | _ => none
  | _ => none

theorem guardHead?_root {Γ : Ctx} {ρ : Env Γ} {g : Tm Γ .bit} {c : Cert}
    (h : guardHead? ρ g = some c) : c = .guardAtom ∨ c = .guardProjAtom := by
  unfold guardHead? at h
  split at h
  · split at h
    · cases h; exact .inl rfl
    · cases h
  · split at h
    · cases h; exact .inr rfl
    · cases h
  · cases h

/-- **The search at a root is sound**: the certificate has that root, and is admissible. -/
theorem rootCert?_sound {Γ : Ctx} {a : Ty} {r : Root} {ρ : Env Γ} {e : Tm Γ a} {c : Cert}
    (h : rootCert? r ρ e = some c) : c.root = r ∧ AdmA c ρ e := by
  cases e with
  | failed =>
    simp only [rootCert?] at h
    split at h
    · rename_i hr; cases h; exact ⟨hr.symm, .fail⟩
    · cases h
  | choice e₁ e₂ =>
    simp only [rootCert?] at h
    split at h
    · rename_i hr
      split at h
      · rename_i c₁ c₂ h₁ h₂; cases h
        exact ⟨hr.symm, .choice (admCert?_sound h₁) (admCert?_sound h₂)⟩
      · cases h
    · cases h
  | guard g e =>
    simp only [rootCert?] at h
    split at h
    · cases hg : guardHead? ρ g with
      | none => rw [hg] at h; cases h
      | some c' =>
        rw [hg] at h
        simp only [Option.filter, decide_eq_true_eq] at h
        split at h
        · rename_i hr; cases h; exact ⟨hr, guardHead?_admA e hg⟩
        · cases h
    · cases hg : guardHead? ρ g with
      | none => rw [hg] at h; cases h
      | some c' =>
        rw [hg] at h
        simp only [Option.filter, decide_eq_true_eq] at h
        split at h
        · rename_i hr; cases h; exact ⟨hr, guardHead?_admA e hg⟩
        · cases h
    · split at h
      · rename_i hj; cases h; exact ⟨rfl, .guardJoint (jointFalse_iff.mp hj)⟩
      · cases h
    · cases hc : admCert? ρ e with
      | none => rw [hc] at h; cases h
      | some c' => rw [hc] at h; cases h; exact ⟨rfl, .guardBody (admCert?_sound hc)⟩
    · cases h
  | let_ e₁ body =>
    cases e₁ with
    | free =>
      simp only [rootCert?] at h
      split at h
      · rename_i hr
        refine ⟨?_, letFree?_admA h⟩
        unfold absCert?.letFree? at h
        split at h
        · split at h
          · cases h; exact hr.symm
          · cases h
        · cases h
      · cases h
    | _ => cases h
  | caseNat s z f =>
    cases s with
    | var x =>
      simp only [rootCert?] at h
      split at h
      · rename_i hx
        cases hc : admCert? ρ z with
        | none => rw [hc] at h; cases h
        | some c' => rw [hc] at h; cases h; exact ⟨rfl, .caseZero hx (admCert?_sound hc)⟩
      · rename_i u hx
        cases hc : admCert? (.cons u ρ) f with
        | none => rw [hc] at h; cases h
        | some c' => rw [hc] at h; cases h; exact ⟨rfl, .caseSucc hx (admCert?_sound hc)⟩
      · cases h
    | _ => cases h
  | pair e₁ e₂ =>
    simp only [rootCert?] at h
    split at h
    · cases hc : admCert? ρ e₁ with
      | none => rw [hc] at h; cases h
      | some c' => rw [hc] at h; cases h; exact ⟨rfl, .pairFst (admCert?_sound hc)⟩
    · cases hc : admCert? ρ e₂ with
      | none => rw [hc] at h; cases h
      | some c' => rw [hc] at h; cases h; exact ⟨rfl, .pairSnd (admCert?_sound hc)⟩
    · cases h
  | _ => cases h

/-- **The search at a root is complete**: where an admissible certificate with root `r` exists, it
returns one (B4). -/
theorem rootCert?_complete {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a}
    (h : AdmA c ρ e) : (rootCert? c.root ρ e).isSome = true := by
  cases h with
  | guardAtom hf => simp only [rootCert?, guardHead?, atomFalse_of hf, if_true]; rfl
  | guardProjAtom hf => simp only [rootCert?, guardHead?, atomFalse_of hf, if_true]; rfl
  | fail => rfl
  | choice h₁ h₂ =>
    obtain ⟨c₁, e₁⟩ := Option.isSome_iff_exists.mp (admCert?_complete h₁)
    obtain ⟨c₂, e₂⟩ := Option.isSome_iff_exists.mp (admCert?_complete h₂)
    simp only [Cert.root, rootCert?, if_true, e₁, e₂]; rfl
  | guardJoint h =>
    have hj := jointFalse_iff.mpr h
    obtain ⟨g, e', rfl⟩ := jointFalse_guard hj
    simp only [Cert.root, rootCert?, hj, if_true]; rfl
  | guardBody h =>
    obtain ⟨c', e'⟩ := Option.isSome_iff_exists.mp (admCert?_complete h)
    simp only [Cert.root, rootCert?, e']; rfl
  | letFree hj => simp only [Cert.root, rootCert?, if_true, absCert?.letFree?, hj]; rfl
  | caseZero hx h =>
    obtain ⟨c', e'⟩ := Option.isSome_iff_exists.mp (admCert?_complete h)
    simp only [Cert.root, rootCert?, hx, e']; rfl
  | caseSucc hx h =>
    obtain ⟨c', e'⟩ := Option.isSome_iff_exists.mp (admCert?_complete h)
    simp only [Cert.root, rootCert?, hx, e']; rfl
  | pairFst h =>
    obtain ⟨c', e'⟩ := Option.isSome_iff_exists.mp (admCert?_complete h)
    simp only [Cert.root, rootCert?, e']; rfl
  | pairSnd h =>
    obtain ⟨c', e'⟩ := Option.isSome_iff_exists.mp (admCert?_complete h)
    simp only [Cert.root, rootCert?, e']; rfl

/-- **C2, exactness per root**: the search at `r` returns a certificate exactly where some admissible
certificate with root `r` exists. -/
theorem rootCert?_iff {Γ : Ctx} {a : Ty} {r : Root} {ρ : Env Γ} {e : Tm Γ a} :
    (rootCert? r ρ e).isSome = true ↔ ∃ c, c.root = r ∧ AdmA c ρ e := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    exact ⟨c, rootCert?_sound hc⟩
  · rintro ⟨c, rfl, hc⟩
    exact rootCert?_complete hc

/-! ## One summary per chain of leading guards (step R4.5, S10; Fable's ruling 1 on R4 §4)

`admCert?` decides, at each guard of a chain of leading atoms, whether the head atom is false
(`guardHead?`) and then whether any leading atom of the rest is false (`jointFalse`); where all hold
it descends one guard and scans the shorter chain again, so an all-true chain of `n` atoms costs
`n + n(n+1)/2` atom inspections. `admCertS` finds the first false leading atom in one pass
(`firstFalse`) and carries what it learned (`known`: every leading atom of the rest holds) down the
chain, where it inspects nothing more: `n` inspections. Source order, operand demand and the
priority of explanations (head atom, then joint, then body) are unchanged: A4 (`admCertS_eq`) says it
returns what `admCert?` returns, certificate included. The summary lives within one search call;
it is not reused across roots (each root request starts a fresh call). -/

/-- The index of the first false atom of a list, in one pass. -/
def firstFalse {Γ : Ctx} (ρ : Env Γ) : List (Atom Γ) → Option Nat
  | [] => none
  | c :: cs => if c.holds? ρ then (firstFalse ρ cs).map (· + 1) else some 0

theorem firstFalse_none {Γ : Ctx} {ρ : Env Γ} :
    ∀ {cs : List (Atom Γ)}, firstFalse ρ cs = none ↔ ∀ c ∈ cs, c.holds? ρ = true
  | [] => by simp [firstFalse]
  | c :: cs => by
    unfold firstFalse
    by_cases h : c.holds? ρ = true
    · simp only [h, if_true, Option.map_eq_none_iff, firstFalse_none, List.mem_cons, forall_eq_or_imp,
        true_and]
    · simp only [h, Bool.false_eq_true, if_false, reduceCtorEq, List.mem_cons, forall_eq_or_imp,
        false_and]

theorem atomFalse_eq {Γ : Ctx} (ρ : Env Γ) (rel : Rel) (ts : List (Int × Var Γ .nat)) (k : Int) :
    atomFalse ρ rel ts k = !(Atom.holds? ρ ⟨rel, ts, k⟩) := by
  unfold atomFalse Atom.holds?
  cases linVal ρ ts <;> simp

theorem any_eq_firstFalse {Γ : Ctx} (ρ : Env Γ) :
    ∀ cs : List (Atom Γ), (cs.any fun c => !c.holds? ρ) = (firstFalse ρ cs).isSome
  | [] => rfl
  | c :: cs => by
    unfold firstFalse
    cases h : c.holds? ρ <;> simp [h, any_eq_firstFalse ρ cs]

theorem jointFalse_eq {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) :
    jointFalse ρ e = (firstFalse ρ (leadAtoms e)).isSome :=
  any_eq_firstFalse ρ (leadAtoms e)

/-- Whether a guard's condition is an atom (a leading atom). -/
def isAtomTm {Γ : Ctx} : Tm Γ .bit → Bool
  | .atom .. => true
  | _ => false

/-- **The search, with one summary per chain of leading guards** (step R4.5, S10). -/
def admCertS {Γ : Ctx} {a : Ty} (ρ : Env Γ) (known : Bool) : Tm Γ a → Option Cert
  | .failed => some .fail
  | .choice e₁ e₂ => match admCertS ρ false e₁, admCertS ρ false e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard g e =>
    if known && isAtomTm g then (admCertS ρ true e).map .guardBody
    else match g with
      | .atom rel ts k =>
        -- The head first, as `guardHead?` does: a false head answers before the rest of the chain
        -- is built or scanned.
        if Atom.holds? ρ ⟨rel, ts, k⟩ then
          match firstFalse ρ (leadAtoms e) with
          | some _ => some .guardJoint
          | none => (admCertS ρ true e).map .guardBody
        else some .guardAtom
      | g => match guardHead? ρ g with
        | some c => some c
        | none => (admCertS ρ false e).map .guardBody
  | .let_ .free body => absCert?.letFree? ρ body
  | .caseNat (.var x) z f => match ρ.get x with
    | .nzero => (admCertS ρ false z).map .caseZero
    | .succ u => (admCertS (.cons u ρ) false f).map .caseSucc
    | _ => none
  | .pair e₁ e₂ => match admCertS ρ false e₁ with
    | some c => some (.pairFst c)
    | none => (admCertS ρ false e₂).map .pairSnd
  | _ => none

theorem leadAtoms_guard_nonatom {Γ : Ctx} {a : Ty} {g : Tm Γ .bit} (e : Tm Γ a)
    (hg : isAtomTm g = false) : leadAtoms (.guard g e) = [] := by
  cases g <;> first | rfl | cases hg

/-- **A4 of step R4**: the summarised search returns what the present search returns, certificate
included, given what it knows (every leading atom holds where `known`). -/
theorem admCertS_eq {Γ : Ctx} {a : Ty} (e : Tm Γ a) :
    ∀ (ρ : Env Γ) (known : Bool), (known = true → ∀ c ∈ leadAtoms e, c.holds? ρ = true) →
      admCertS ρ known e = admCert? ρ e := by
  induction e with
  | failed => intro _ _ _; rfl
  | choice e₁ e₂ ih₁ ih₂ =>
    intro ρ _ _
    simp only [admCertS, admCert?, ih₁ ρ false (fun h => nomatch h), ih₂ ρ false (fun h => nomatch h)]
    try rfl
  | guard g e _ ih =>
    intro ρ known hk
    by_cases hg : isAtomTm g = true
    · cases g with
      | atom rel ts k =>
        have hfirst := fun (h : known = true) => hk h
        cases known with
        | true =>
          have hall := hk rfl
          have hhead : Atom.holds? ρ ⟨rel, ts, k⟩ = true := hall _ (.head _)
          have htail : ∀ c ∈ leadAtoms e, c.holds? ρ = true := fun c hc => hall c (.tail _ hc)
          have hj : jointFalse ρ (.guard (.atom rel ts k) e) = false := by
            rw [jointFalse_eq, (firstFalse_none).mpr hall]; rfl
          simp only [admCertS, admCert?, hg, Bool.and_self, if_true, guardHead?, atomFalse_eq,
            hhead, Bool.not_true, Bool.false_eq_true, if_false, hj, ih ρ true (fun _ => htail)]
        | false =>
          simp only [admCertS, admCert?, Bool.false_and, Bool.false_eq_true, if_false, guardHead?,
            atomFalse_eq, jointFalse_eq]
          cases hh : Atom.holds? ρ ⟨rel, ts, k⟩ with
          | false => simp
          | true =>
            cases hf : firstFalse ρ (leadAtoms e) with
            | none =>
              have htail := (firstFalse_none).mp hf
              simp [firstFalse, leadAtoms, hh, hf, ih ρ true (fun _ => htail)]
            | some n => simp [firstFalse, leadAtoms, hh, hf]
      | _ => cases hg
    · have hg' : isAtomTm g = false := by simpa using hg
      have hl := leadAtoms_guard_nonatom e hg'
      have hj : jointFalse ρ (.guard g e) = false := by unfold jointFalse; rw [hl]; rfl
      unfold admCertS
      simp only [hg', Bool.and_false, Bool.false_eq_true, if_false]
      split
      · rename_i rel ts k; cases hg'
      · simp only [admCert?, hj, Bool.false_eq_true, if_false, ih ρ false (fun h => nomatch h)]
        try rfl
  | let_ e₁ e₂ _ _ =>
    intro _ _ _
    cases e₁ <;> rfl
  | caseNat s z f _ ihz ihf =>
    intro ρ _ _
    cases s with
    | var x =>
      simp only [admCertS, admCert?]
      cases hx : ρ.get x with
      | nzero => simp only [ihz ρ false (fun h => nomatch h)]
      | succ u => simp only [ihf _ false (fun h => nomatch h)]
      | bot => rfl
    | _ => rfl
  | pair e₁ e₂ ih₁ ih₂ =>
    intro ρ _ _
    simp only [admCertS, admCert?, ih₁ ρ false (fun h => nomatch h), ih₂ ρ false (fun h => nomatch h)]
    try rfl
  | _ => intro _ _ _; rfl

/-- **The search at a root, with the summarised subproof search** (step R4.5): `rootCert?` with
`admCertS` for its subproofs. -/
def rootCertS? {Γ : Ctx} {a : Ty} (r : Root) (ρ : Env Γ) : Tm Γ a → Option Cert
  | .failed => if r = .fail then some .fail else none
  | .choice e₁ e₂ =>
    if r = .choice then
      match admCertS ρ false e₁, admCertS ρ false e₂ with
      | some c₁, some c₂ => some (.choice c₁ c₂)
      | _, _ => none
    else none
  | .guard g e =>
    match r with
    | .guardAtom | .guardProjAtom => (guardHead? ρ g).filter (·.root = r)
    | .guardJoint => if jointFalse ρ (.guard g e) then some .guardJoint else none
    | .guardBody => (admCertS ρ false e).map .guardBody
    | _ => none
  | .let_ .free body => if r = .letFree then absCert?.letFree? ρ body else none
  | .caseNat (.var x) z f =>
    match r, ρ.get x with
    | .caseZero, .nzero => (admCertS ρ false z).map .caseZero
    | .caseSucc, .succ u => (admCertS (.cons u ρ) false f).map .caseSucc
    | _, _ => none
  | .pair e₁ e₂ =>
    match r with
    | .pairFst => (admCertS ρ false e₁).map .pairFst
    | .pairSnd => (admCertS ρ false e₂).map .pairSnd
    | _ => none
  | _ => none

/-- **A4 at a root**: the summarised root search returns what `rootCert?` returns. -/
theorem rootCertS?_eq {Γ : Ctx} {a : Ty} (r : Root) (ρ : Env Γ) (e : Tm Γ a) :
    rootCertS? r ρ e = rootCert? r ρ e := by
  have hS : ∀ {Δ : Ctx} {b : Ty} (σ : Env Δ) (t : Tm Δ b), admCertS σ false t = admCert? σ t :=
    fun σ t => admCertS_eq t σ false (fun h => nomatch h)
  cases e with
  | choice e₁ e₂ => simp only [rootCertS?, rootCert?, hS]
  | guard g e => cases r <;> simp only [rootCertS?, rootCert?, hS]
  | caseNat s z f =>
    cases s with
    | var x => cases r <;> cases ρ.get x <;> simp only [rootCertS?, rootCert?, hS]
    | _ => rfl
  | pair e₁ e₂ => cases r <;> simp only [rootCertS?, rootCert?, hS]
  | let_ e₁ e₂ => cases e₁ <;> rfl
  | _ => rfl

theorem rootCertS?_sound {Γ : Ctx} {a : Ty} {r : Root} {ρ : Env Γ} {e : Tm Γ a} {c : Cert}
    (h : rootCertS? r ρ e = some c) : c.root = r ∧ AdmA c ρ e :=
  rootCert?_sound (rootCertS?_eq r ρ e ▸ h)

theorem rootCertS?_complete {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a}
    (h : AdmA c ρ e) : (rootCertS? c.root ρ e).isSome = true := by
  rw [rootCertS?_eq]; exact rootCert?_complete h

/-! ## The table search (B5, C1) and all names (B4, C2) -/

/-- **The table search** (B5): the roots in order, the first with a certificate. -/
def searchT {Γ : Ctx} {a : Ty} (rs : List Root) (ρ : Env Γ) (e : Tm Γ a) : Option Cert :=
  rs.findSome? fun r => rootCert? r ρ e

/-- **C1, soundness**: the certificate has an enabled root, and is admissible. -/
theorem searchT_sound {Γ : Ctx} {a : Ty} {rs : List Root} {ρ : Env Γ} {e : Tm Γ a} {c : Cert}
    (h : searchT rs ρ e = some c) : c.root ∈ rs ∧ AdmA c ρ e := by
  obtain ⟨r, hr, hc⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hroot, hadm⟩ := rootCert?_sound hc
  exact ⟨hroot ▸ hr, hadm⟩

/-- **C1, an empty result excludes every enabled root.** -/
theorem searchT_none {Γ : Ctx} {a : Ty} {rs : List Root} {ρ : Env Γ} {e : Tm Γ a}
    (h : searchT rs ρ e = none) : ∀ c, c.root ∈ rs → ¬ AdmA c ρ e := by
  intro c hr hc
  have hn := List.findSome?_eq_none_iff.mp h c.root hr
  have := rootCert?_complete hc
  rw [hn] at this; cases this

/-- **All names** (B4): every enabled root with a certificate, one checked tree each, in table
order. -/
def listT {Γ : Ctx} {a : Ty} (rs : List Root) (ρ : Env Γ) (e : Tm Γ a) : List Cert :=
  rs.filterMap fun r => rootCert? r ρ e

/-- Every listed tree is admissible, with an enabled root. -/
theorem listT_sound {Γ : Ctx} {a : Ty} {rs : List Root} {ρ : Env Γ} {e : Tm Γ a} {c : Cert}
    (h : c ∈ listT rs ρ e) : c.root ∈ rs ∧ AdmA c ρ e := by
  obtain ⟨r, hr, hc⟩ := List.mem_filterMap.mp h
  obtain ⟨hroot, hadm⟩ := rootCert?_sound hc
  exact ⟨hroot ▸ hr, hadm⟩

/-- **C2, exactness per name**: a root is listed exactly when it is enabled and some admissible
certificate with that root exists. -/
theorem listT_iff {Γ : Ctx} {a : Ty} {rs : List Root} {ρ : Env Γ} {e : Tm Γ a} {r : Root} :
    r ∈ (listT rs ρ e).map Cert.root ↔ r ∈ rs ∧ ∃ c, c.root = r ∧ AdmA c ρ e := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    obtain ⟨hr, hadm⟩ := listT_sound hc
    exact ⟨hr, c, rfl, hadm⟩
  · rintro ⟨hr, hex⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (rootCert?_iff.mpr hex)
    exact List.mem_map.mpr ⟨c, List.mem_filterMap.mpr ⟨r, hr, hc⟩, (rootCert?_sound hc).1⟩

/-! ## A certificate as text -/

/-- **A certificate as text**: its roots, nested (the explanation printed is a function of the
checked tree, B14). -/
def Cert.text : Cert → String
  | .choice l r => s!"choice({l.text}, {r.text})"
  | .guardBody c => s!"guardBody({c.text})"
  | .letFree c => s!"letFree({c.text})"
  | .caseZero c => s!"caseZero({c.text})"
  | .caseSucc c => s!"caseSucc({c.text})"
  | .pairFst c => s!"pairFst({c.text})"
  | .pairSnd c => s!"pairSnd({c.text})"
  | c => c.root.label

/-! ## NEG4's leaves (B14, C4) -/

/-- NEG4's rule names as roots. -/
def _root_.Cleap.Bridge.NEG4Absence.AbsName.toRoot : AbsName → Root
  | .guardAtom => .guardAtom
  | .guardProjAtom => .guardProjAtom

/-- NEG4's rule names as one-node certificates. -/
def _root_.Cleap.Bridge.NEG4Absence.AbsName.leaf : AbsName → Cert
  | .guardAtom => .guardAtom
  | .guardProjAtom => .guardProjAtom

theorem leaf_root (n : AbsName) : n.leaf.root = n.toRoot := by cases n <;> rfl

/-- **C4**: NEG4's rule named `n` is the leaf of the trees named `n`. -/
theorem absRuleN_iff_absRuleA {Γ : Ctx} {a : Ty} {n : AbsName} {ρ : Env Γ} {e : Tm Γ a} :
    AbsRuleN n ρ e ↔ AbsRuleA n.leaf ρ e := by
  constructor
  · intro h
    cases h with
    | guardAtom hf => exact .guardAtom hf
    | guardProjAtom hf => exact .guardProjAtom hf
  · intro h
    cases n with
    | guardAtom => cases h with | guardAtom hf => exact .guardAtom hf
    | guardProjAtom => cases h with | guardProjAtom hf => exact .guardProjAtom hf

/-- **C4**, admissible: a leaf is admissible exactly when it is valid. -/
theorem absRuleN_iff_admA {Γ : Ctx} {a : Ty} {n : AbsName} {ρ : Env Γ} {e : Tm Γ a} :
    AbsRuleN n ρ e ↔ AdmA n.leaf ρ e :=
  absRuleN_iff_absRuleA.trans
    ⟨fun h => h.toAdmA (by cases n <;> rfl), AdmA.toAbsRuleA⟩

/-- A certificate whose root is a leaf root is that leaf. -/
theorem eq_leaf_of_root {c : Cert} {n : AbsName} (h : c.root = n.toRoot) : c = n.leaf := by
  cases n <;> cases c <;> first | rfl | cases h

end Cleap.Bridge.AbsRules
