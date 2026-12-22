import Cleap.Bridge.AbsCheckSound

/-!
# Cleap.Bridge.AbsEmbed: step R2's certificates embedded, and the rule library

A part of the library of absence rules; `Cleap.Bridge.AbsCases` describes the whole and imports every
part (split in step I14.2, with names and statements unchanged).

The embedding of R2's library (`Cert.toX`, A3.2) and the extended library as a `RuleLib` (`libX`).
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

/-! ## A3.2: embeddings from R2's library (K2, B1) -/

/-- **The embedding of a root.** -/
def _root_.Cleap.Bridge.AbsRules.Root.toX : Root → RootX
  | .guardAtom => .guardAtom
  | .guardProjAtom => .guardProjAtom
  | .fail => .fail
  | .choice => .choice
  | .guardJoint => .guardJoint
  | .guardBody => .guardBody
  | .letFree => .letFree
  | .caseZero => .caseZero
  | .caseSucc => .caseSucc
  | .pairFst => .pairFst
  | .pairSnd => .pairSnd

/-- **The embedding of a certificate**: each rule of A1's library to the rule of the same name. -/
def _root_.Cleap.Bridge.AbsRules.Cert.toX : Cert → CertX
  | .guardAtom => .guardAtom
  | .guardProjAtom => .guardProjAtom
  | .fail => .fail
  | .choice l r => .choice l.toX r.toX
  | .guardJoint => .guardJoint
  | .guardBody c => .guardBody c.toX
  | .letFree c => .letFree c.toX
  | .caseZero c => .caseZero c.toX
  | .caseSucc c => .caseSucc c.toX
  | .pairFst c => .pairFst c.toX
  | .pairSnd c => .pairSnd c.toX

/-- **B1, roots**: the embedding commutes with the root. -/
theorem toX_root : ∀ c : Cert, c.toX.root = c.root.toX := by
  intro c; cases c <;> rfl

/-- **B1, labels**: a root keeps its label. -/
theorem toX_label : ∀ r : Root, r.toX.label = r.label := by
  intro r; cases r <;> rfl

/-- **B1, the roots used**: the embedding commutes with the list of roots in a tree. -/
theorem toX_roots : ∀ c : Cert, c.toX.roots = c.roots.map Root.toX
  | .guardAtom | .guardProjAtom | .fail | .guardJoint => rfl
  | .choice l r => by
    show RootX.choice :: (l.toX.roots ++ r.toX.roots) = RootX.choice :: (l.roots ++ r.roots).map Root.toX
    rw [toX_roots l, toX_roots r, List.map_append]
  | .guardBody c | .letFree c | .caseZero c | .caseSucc c | .pairFst c | .pairSnd c => by
    simp only [Cert.toX, CertX.roots, Cert.roots, List.map_cons, toX_roots c]; rfl

/-- **B1, printed explanations**: an old certificate prints the same through the embedding. -/
theorem toX_text : ∀ c : Cert, c.toX.text = c.text
  | .guardAtom | .guardProjAtom | .fail | .guardJoint => rfl
  | .choice l r => by
    show s!"choice({l.toX.text}, {r.toX.text})" = s!"choice({l.text}, {r.text})"
    rw [toX_text l, toX_text r]
  | .guardBody c => by show s!"guardBody({c.toX.text})" = s!"guardBody({c.text})"; rw [toX_text c]
  | .letFree c => by show s!"letFree({c.toX.text})" = s!"letFree({c.text})"; rw [toX_text c]
  | .caseZero c => by show s!"caseZero({c.toX.text})" = s!"caseZero({c.text})"; rw [toX_text c]
  | .caseSucc c => by show s!"caseSucc({c.toX.text})" = s!"caseSucc({c.text})"; rw [toX_text c]
  | .pairFst c => by show s!"pairFst({c.toX.text})" = s!"pairFst({c.text})"; rw [toX_text c]
  | .pairSnd c => by show s!"pairSnd({c.toX.text})" = s!"pairSnd({c.text})"; rw [toX_text c]

/-- **B1, meaning, one direction**: an old proof is a proof of the embedded certificate. -/
theorem _root_.Cleap.Bridge.AbsRules.AbsRuleA.toX {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a} (h : AbsRuleA c ρ e) :
    AbsRuleX c.toX ρ e := by
  induction h with
  | guardAtom hf => exact .guardAtom hf
  | guardProjAtom hf => exact .guardProjAtom hf
  | fail => exact .fail
  | choice _ _ ih₁ ih₂ => exact .choice ih₁ ih₂
  | guardJoint h => exact .guardJoint h
  | guardBody _ ih => exact .guardBody ih
  | letFree _ ih => exact .letFree ih
  | caseZero hx _ ih => exact .caseZero hx ih
  | caseSucc hx _ ih => exact .caseSucc hx ih
  | pairFst _ ih => exact .pairFst ih
  | pairSnd _ ih => exact .pairSnd ih

/-- **B1, meaning, the other direction**: a proof of an embedded certificate is an old proof. -/
theorem AbsRuleX.ofToX : ∀ {c : Cert} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a},
    AbsRuleX c.toX ρ e → AbsRuleA c ρ e := by
  intro c
  induction c with
  | guardAtom => intro _ _ _ _ h; cases h with | guardAtom hf => exact .guardAtom hf
  | guardProjAtom => intro _ _ _ _ h; cases h with | guardProjAtom hf => exact .guardProjAtom hf
  | fail => intro _ _ _ _ h; cases h with | fail => exact .fail
  | choice l r ihl ihr => intro _ _ _ _ h; cases h with | choice h₁ h₂ => exact .choice (ihl h₁) (ihr h₂)
  | guardJoint => intro _ _ _ _ h; cases h with | guardJoint h => exact .guardJoint h
  | guardBody c ih => intro _ _ _ _ h; cases h with | guardBody h => exact .guardBody (ih h)
  | letFree c ih => intro _ _ _ _ h; cases h with | letFree h => exact .letFree fun u => ih (h u)
  | caseZero c ih => intro _ _ _ _ h; cases h with | caseZero hx h => exact .caseZero hx (ih h)
  | caseSucc c ih => intro _ _ _ _ h; cases h with | caseSucc hx h => exact .caseSucc hx (ih h)
  | pairFst c ih => intro _ _ _ _ h; cases h with | pairFst h => exact .pairFst (ih h)
  | pairSnd c ih => intro _ _ _ _ h; cases h with | pairSnd h => exact .pairSnd (ih h)

/-- **B1, the meaning of every old certificate is kept.** -/
theorem absRuleA_iff_toX {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a} :
    AbsRuleA c ρ e ↔ AbsRuleX c.toX ρ e :=
  ⟨AbsRuleA.toX, AbsRuleX.ofToX⟩

/-- **B1, admissibility where claimed**: an admissible old certificate is admissible in the extended
library. (The converse fails: the extended library admits more, K3.) -/
theorem _root_.Cleap.Bridge.AbsRules.AdmA.toX {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a} (h : AdmA c ρ e) :
    checkX c.toX ρ e = true := by
  induction h with
  | guardAtom hf => exact atomFalse_of hf
  | guardProjAtom hf => exact atomFalse_of hf
  | fail => rfl
  | choice _ _ ih₁ ih₂ =>
    show (checkX _ _ _ && checkX _ _ _) = true
    rw [ih₁, ih₂]; rfl
  | guardJoint h =>
    show anyFalse _ _ = true
    cases ha : anyFalse _ _ with
    | true => rfl
    | false => exact absurd (anyFalse_complete ha) h
  | guardBody _ ih => exact ih
  | letFree hj => exact jointEmptyB_of_jointEmpty hj
  | @caseZero _ _ ρ x z _ c hx _ ih =>
    show (match ρ.get x with | .nzero => checkX c.toX ρ z | _ => false) = true
    rw [hx]; exact ih
  | @caseSucc _ _ ρ x _ f u c hx _ ih =>
    show (match ρ.get x with | .succ u => checkX c.toX (.cons u ρ) f | _ => false) = true
    rw [hx]; exact ih
  | pairFst _ ih => exact ih
  | pairSnd _ ih => exact ih

/-- **J2**, from A1's rule: where `letFree c` applies, so does `letCases c c`, embedded. -/
theorem letCases_of_letFree {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a} {c : Cert}
    (h : AbsRuleA (.letFree c) ρ (.let_ .free body)) :
    AbsRuleX (.letCases c.toX c.toX) ρ (.let_ .free body) := by
  cases h with
  | letFree h => exact letCases_of_uniform (fun u => (h u).toX)

/-- **The old leaf conversions**, kept: NEG4's named rules are the leaves of the extended library. -/
theorem absRuleN_iff_absRuleX {Γ : Ctx} {a : Ty} {n : AbsName} {ρ : Env Γ} {e : Tm Γ a} :
    AbsRuleN n ρ e ↔ AbsRuleX n.leaf.toX ρ e :=
  Cleap.Bridge.AbsRules.absRuleN_iff_absRuleA.trans absRuleA_iff_toX

/-! ## The extended library as a rule library -/

open Cleap.Bridge.NegTable (RuleLib TableChecker Table RootSearch)

/-- **The extended library** (K1, K5): its roots, its certificates, every scheme of scope
`noResult`, admissibility by the checker. -/
def libX : RuleLib where
  Root := RootX
  Cert := CertX
  root := CertX.root
  roots := CertX.roots
  label := RootX.label
  text := CertX.text
  scope _ := .noResult
  Adm c ρ e _ := checkX c ρ e = true
  excl h hv := (checkX_sound h).excl _ hv
  noResult _ h := (checkX_sound h).excl

instance : DecidableEq libX.Cert := inferInstanceAs (DecidableEq CertX)
instance : DecidableEq libX.Root := inferInstanceAs (DecidableEq RootX)
instance : Repr libX.Cert := inferInstanceAs (Repr CertX)

/-- **B1 at the level of the libraries**: the translation keeps each certificate's root (through the
root map), its label and its printed explanation; admissibility is `AdmA.toX` (H1). -/
theorem toX_embeds (c : Cert) :
    libX.root c.toX = c.root.toX ∧ libX.label (c.root.toX) = c.root.label ∧ libX.text c.toX = c.text :=
  ⟨toX_root c, toX_label c.root, toX_text c⟩

/-- The first supplied certificate with an enabled root that the checker accepts. -/
def firstHint {Γ : Ctx} {a : Ty} (tbl : Table RootX) (ρ : Env Γ) (e : Tm Γ a) :
    List CertX → Option CertX
  | [] => none
  | c :: cs => if c.root ∈ tbl.names ∧ checkX c ρ e = true then some c else firstHint tbl ρ e cs

theorem firstHint_sound {Γ : Ctx} {a : Ty} {tbl : Table RootX} {ρ : Env Γ} {e : Tm Γ a} :
    ∀ {cs : List CertX} {c : CertX}, firstHint tbl ρ e cs = some c →
      c.root ∈ tbl.names ∧ checkX c ρ e = true
  | [], _, h => by cases h
  | c' :: cs, c, h => by
    unfold firstHint at h
    split at h
    · rename_i hc; cases h; exact hc
    · exact firstHint_sound h

end Cleap.Bridge.AbsCases
