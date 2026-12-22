import Cleap.Bridge.AbsCert

/-!
# Cleap.Bridge.AbsCheck: the checker of a given certificate, its definition

A part of the library of absence rules; `Cleap.Bridge.AbsCases` describes the whole and imports every
part (split in step I14.2, with names and statements unchanged).

`checkX` and the checks it is made of. Definitions only: that the checker is sound is
`Cleap.Bridge.AbsCheckSound`, so that a proposer, which needs the checker and not its soundness, is
built beside those proofs and not after them.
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

/-! ## The checker of a given certificate (K5) -/

/-- **The structural part of a check**, over any context: failure and the structural rules that
don't bind; anything else goes to `leaf`. Used where a premise quantifies over environments (every
value of an unknown, every successor, every environment), so that the check is the same recursion in
each mode. -/
def checkG {Δ : Ctx} (leaf : CertX → (b : Ty) → Tm Δ b → Bool) : CertX → {a : Ty} → Tm Δ a → Bool
  | .fail, _, .failed => true
  | .choice l r, _, .choice e₁ e₂ => checkG leaf l e₁ && checkG leaf r e₂
  | .guardBody c, _, .guard _ e => checkG leaf c e
  | .pairFst c, _, .pair e₁ _ => checkG leaf c e₁
  | .pairSnd c, _, .pair _ e₂ => checkG leaf c e₂
  | c, a, e => leaf c a e

/-- The check of a certificate valid at **every** environment: failure and the structural rules. -/
def checkIndep {Δ : Ctx} {a : Ty} (c : CertX) (e : Tm Δ a) : Bool := checkG (fun _ _ _ => false) c e

/-- A leaf at every value of the innermost binding: the bounds procedure (`jointEmptyB`). -/
def leafAll {Γ : Ctx} (ρ : Env Γ) : CertX → (b : Ty) → Tm (.nat :: Γ) b → Bool
  | .guardJoint, _, e => jointEmptyB ρ e
  | _, _, _ => false

/-- The check of a certificate valid at **every** value of the innermost binding (L5's premise). -/
def checkAll {Γ : Ctx} {a : Ty} (ρ : Env Γ) (c : CertX) (e : Tm (.nat :: Γ) a) : Bool :=
  checkG (leafAll ρ) c e

/-- A leaf at every successor value of the innermost binding: a match on it selects its successor
branch, which must then hold at every environment; or the bounds procedure. -/
def leafSucc {Γ : Ctx} (ρ : Env Γ) : CertX → (b : Ty) → Tm (.nat :: Γ) b → Bool
  | .caseSucc c, _, .caseNat (.var .here) _ f => checkIndep c f
  | .guardJoint, _, e => jointEmptyB ρ e
  | _, _, _ => false

/-- The check of a certificate valid at **every** successor value of the innermost binding
(A2.1's successor premise; it covers every tail, incomplete ones included, K10). -/
def checkSucc {Γ : Ctx} {a : Ty} (ρ : Env Γ) (c : CertX) (e : Tm (.nat :: Γ) a) : Bool :=
  checkG (leafSucc ρ) c e

/-- A2.2's head check: a chain of projections bound by `let`, then an atom false at the chain's
environment. Stated over every type index, so that its recursion is structural and it evaluates by
`rfl` (an index fixed at `.bit` would compile by well-founded recursion). -/
def projFalse {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Bool
  | .atom rel ts k => atomFalse ρ rel ts k
  | .let_ (.fst (.var x)) g => projFalse (.cons (fstVal (ρ.get x)) ρ) g
  | .let_ (.snd (.var x)) g => projFalse (.cons (sndVal (ρ.get x)) ρ) g
  | _ => false

/-- Whether some atom of the list is false at `ρ`: the premise of the joint rule, decided. -/
def anyFalse {Γ : Ctx} (ρ : Env Γ) : List (Atom Γ) → Bool
  | [] => false
  | c :: cs => !c.holds? ρ || anyFalse ρ cs

/-- NEG4's head check on number variables. -/
def atomHead {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Bool
  | .atom rel ts k => atomFalse ρ rel ts k
  | _ => false

/-- NEG4's head check on the first field of a pair. -/
def projAtomHead {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Bool
  | .let_ (.fst (.var x)) (.atom rel ts k) => atomFalse (.cons (fstVal (ρ.get x)) ρ) rel ts k
  | _ => false

/-- L5's premise for a binder of any type: by the bounds procedure for a number, else valid at
every environment. -/
def checkLet {Γ : Ctx} {a b : Ty} (ρ : Env Γ) (c : CertX) (body : Tm (b :: Γ) a) : Bool :=
  match b, body with
  | .nat, body => checkAll ρ c body
  | _, body => checkIndep c body

/-- **The checker of a given certificate at `ρ`** (K5): structural recursion on the certificate.
Admissibility in the extended library is this check; it doesn't depend on how the certificate was
found. -/
def checkX : CertX → {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Bool
  | .guardAtom, _, _, ρ, e => match e with
    | .guard g _ => atomHead ρ g
    | _ => false
  | .guardProjAtom, _, _, ρ, e => match e with
    | .guard g _ => projAtomHead ρ g
    | _ => false
  | .guardProj, _, _, ρ, e => match e with
    | .guard g _ => projFalse ρ g
    | _ => false
  | .fail, _, _, _, e => match e with
    | .failed => true
    | _ => false
  | .choice l r, _, _, ρ, e => match e with
    | .choice e₁ e₂ => checkX l ρ e₁ && checkX r ρ e₂
    | _ => false
  | .guardJoint, _, _, ρ, e => anyFalse ρ (leadAtoms e)
  | .guardBody c, _, _, ρ, e => match e with
    | .guard _ e => checkX c ρ e
    | _ => false
  | .letFree c, _, _, ρ, e => match e with
    | .let_ .free body => checkLet ρ c body
    | _ => false
  | .letCases cz cs, _, _, ρ, e => match e with
    | .let_ (a := .nat) .free body => checkX cz (.cons .nzero ρ) body && checkSucc ρ cs body
    | _ => false
  | .caseZero c, _, _, ρ, e => match e with
    | .caseNat (.var x) z _ => match ρ.get x with
      | .nzero => checkX c ρ z
      | _ => false
    | _ => false
  | .caseSucc c, _, _, ρ, e => match e with
    | .caseNat (.var x) _ f => match ρ.get x with
      | .succ u => checkX c (.cons u ρ) f
      | _ => false
    | _ => false
  | .pairFst c, _, _, ρ, e => match e with
    | .pair e₁ _ => checkX c ρ e₁
    | _ => false
  | .pairSnd c, _, _, ρ, e => match e with
    | .pair _ e₂ => checkX c ρ e₂
    | _ => false
  | .freeN n ls, _, _, ρ, e => match peel n e with
    | some body => refutesN n ρ (leadAtoms body) ls
    | none => false
  | .parity n i d, _, _, ρ, e => match peel n e with
    | some body => parityOk n ρ (leadAtoms body) i d
    | none => false

/-! The two equations that hold by unfolding but that `show` doesn't reach (what they match on isn't
a constructor). Stated here once: `unfold checkX` derives the equations of every constructor again in
each module that uses it, which takes seconds. -/

set_option smartUnfolding false in
theorem checkX_freeN {n : Nat} {ls : List Int} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} :
    checkX (.freeN n ls) ρ e = match peel n e with
      | some body => refutesN n ρ (leadAtoms body) ls
      | none => false := rfl

set_option smartUnfolding false in
theorem checkX_parity {n i : Nat} {d : Int} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} :
    checkX (.parity n i d) ρ e = match peel n e with
      | some body => parityOk n ρ (leadAtoms body) i d
      | none => false := rfl

end Cleap.Bridge.AbsCases
