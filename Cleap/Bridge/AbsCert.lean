import Cleap.Bridge.AbsLinear

/-!
# Cleap.Bridge.AbsCert: the certificate language

A part of the library of absence rules; `Cleap.Bridge.AbsCases` describes the whole and imports every
part (split in step I14.2, with names and statements unchanged).

Projections read through bindings (A2.2), one certificate for every rule (`CertX`, `AbsRuleX`, A3.1), and each rule's
exclusion, proved once (B2).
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

/-! ## A2.2: projections read through local bindings -/

/-- The second field of a pair value (as NEG4's `fstVal`). -/
def sndVal {b c : Ty} : Val (.pair b c) → Val c
  | .pair _ w => w
  | .bot => .bot

/-- Every second field derived from a pair lies below the second field of its value. -/
theorem le_sndVal {b c : Ty} {w : Val c} {p : Val (.pair b c)} (h : Val.pair .bot w ⊑ p) :
    w ⊑ sndVal p := by
  cases h with
  | pair _ h₂ => exact h₂

/-- **A chain of projections bound by `let`** in front of a condition: `let x₁ := pᵢ.1;
let x₂ := pⱼ.2; …; g`, each projection of a variable in scope (an earlier binding included). -/
inductive Proj : Ctx → Ctx → Type where
  | nil {Γ : Ctx} : Proj Γ Γ
  | fst {Γ Δ : Ctx} {b c : Ty} (x : Var Γ (.pair b c)) (rest : Proj (b :: Γ) Δ) : Proj Γ Δ
  | snd {Γ Δ : Ctx} {b c : Ty} (x : Var Γ (.pair b c)) (rest : Proj (c :: Γ) Δ) : Proj Γ Δ

/-- The chain in front of a condition, as a term. -/
def Proj.tm {Γ Δ : Ctx} : Proj Γ Δ → Tm Δ .bit → Tm Γ .bit
  | .nil, g => g
  | .fst x r, g => .let_ (.fst (.var x)) (r.tm g)
  | .snd x r, g => .let_ (.snd (.var x)) (r.tm g)

/-- The environment the condition is read in: each binding at the field of its pair's value, the
greatest value the binding can derive. -/
def Proj.env {Γ Δ : Ctx} : Proj Γ Δ → Env Γ → Env Δ
  | .nil, ρ => ρ
  | .fst x r, ρ => r.env (.cons (fstVal (ρ.get x)) ρ)
  | .snd x r, ρ => r.env (.cons (sndVal (ρ.get x)) ρ)

/-- **A condition behind the chain succeeds only if it succeeds at the chain's environment**: each
binding derives a value below its field, and the environment's monotonicity lifts the rest. -/
theorem Proj.one_of {Γ Δ : Ctx} : ∀ (ch : Proj Γ Δ) {ρ : Env Γ} {g : Tm Δ .bit},
    Derives ρ (ch.tm g) .one → Derives (ch.env ρ) g .one
  | .nil, _, _, h => h
  | .fst x r, ρ, _, h => by
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h
    have hle : u ⊑ fstVal (ρ.get x) := by
      rcases Derives.fst_iff.mp hu with rfl | hp
      · exact .bot
      · exact le_fstVal (Derives.var_iff.mp hp)
    exact r.one_of (hb.env_mono (Cleap.Source.Env.Le.cons hle (fun _ _ => Cleap.Source.Le.refl _)))
  | .snd x r, ρ, _, h => by
    obtain ⟨u, hu, hb⟩ := Derives.let_iff.mp h
    have hle : u ⊑ sndVal (ρ.get x) := by
      rcases Derives.snd_iff.mp hu with rfl | hp
      · exact .bot
      · exact le_sndVal (Derives.var_iff.mp hp)
    exact r.one_of (hb.env_mono (Cleap.Source.Env.Le.cons hle (fun _ _ => Cleap.Source.Le.refl _)))

/-! ## A3.1: one certificate language -/

/-- **The certificate of an absence, extended** (K1): one constructor per rule of A1 and A2, and the
rules of A3. The structural rules (`choice`, `guardBody`, `letFree`, the case rules, the pair rules)
appear once. -/
inductive CertX where
  /-- NEG4's leaf: a false atom on number variables. -/
  | guardAtom
  /-- NEG4's leaf: a false atom on the first field of a pair. -/
  | guardProjAtom
  /-- **A2.2** (P4): a false atom read through a chain of projections bound by `let`. -/
  | guardProj
  /-- L2: `failed`. -/
  | fail
  /-- L3: a choice whose two alternatives are absent. -/
  | choice (l r : CertX)
  /-- L4: leading atoms jointly unsatisfiable. -/
  | guardJoint
  /-- A guard in front of an absent body. -/
  | guardBody (c : CertX)
  /-- L5: one certificate for every value of a private unknown. -/
  | letFree (c : CertX)
  /-- **A2.1** (P1): a private number unknown, a subtree at zero and one for every successor. -/
  | letCases (cz cs : CertX)
  /-- L7: a match on a number variable whose value is zero. -/
  | caseZero (c : CertX)
  /-- L7: a match on a number variable whose value is a successor. -/
  | caseSucc (c : CertX)
  /-- L6: a pair whose first component has no total result. -/
  | pairFst (c : CertX)
  /-- L6: a pair whose second component has no total result. -/
  | pairSnd (c : CertX)
  /-- **A3.5** (K9): `n` private number unknowns, the leading atoms refuted by the multipliers, one
  per atom in order. -/
  | freeN (n : Nat) (ls : List Int)
  /-- **A3.4** (K8): `n` private number unknowns, the `i`-th leading atom an equality that `d`
  refutes by divisibility. -/
  | parity (n i : Nat) (d : Int)
  deriving DecidableEq, Repr

/-- **The root of an extended certificate**: the name of the rule at the top. -/
inductive RootX where
  | guardAtom
  | guardProjAtom
  | guardProj
  | fail
  | choice
  | guardJoint
  | guardBody
  | letFree
  | letCases
  | caseZero
  | caseSucc
  | pairFst
  | pairSnd
  | freeN
  | parity
  deriving DecidableEq, Repr

def CertX.root : CertX → RootX
  | .guardAtom => .guardAtom
  | .guardProjAtom => .guardProjAtom
  | .guardProj => .guardProj
  | .fail => .fail
  | .choice _ _ => .choice
  | .guardJoint => .guardJoint
  | .guardBody _ => .guardBody
  | .letFree _ => .letFree
  | .letCases _ _ => .letCases
  | .caseZero _ => .caseZero
  | .caseSucc _ => .caseSucc
  | .pairFst _ => .pairFst
  | .pairSnd _ => .pairSnd
  | .freeN _ _ => .freeN
  | .parity _ _ _ => .parity

/-- The user-visible label of a root. -/
def RootX.label : RootX → String
  | .guardAtom => "guardAtom"
  | .guardProjAtom => "guardProjAtom"
  | .guardProj => "guardProj"
  | .fail => "fail"
  | .choice => "choice"
  | .guardJoint => "guardJoint"
  | .guardBody => "guardBody"
  | .letFree => "letFree"
  | .letCases => "letCases"
  | .caseZero => "caseZero"
  | .caseSucc => "caseSucc"
  | .pairFst => "pairFst"
  | .pairSnd => "pairSnd"
  | .freeN => "freeN"
  | .parity => "parity"

/-- Every root of the extended library, in the order of its constructors. -/
def RootX.all : List RootX :=
  [.guardAtom, .guardProjAtom, .guardProj, .fail, .choice, .guardJoint, .guardBody, .letFree,
    .letCases, .caseZero, .caseSucc, .pairFst, .pairSnd, .freeN, .parity]

theorem RootX.mem_all (r : RootX) : r ∈ RootX.all := by cases r <;> decide

/-- The roots used anywhere in a certificate, top first. -/
def CertX.roots : CertX → List RootX
  | .choice l r => .choice :: (l.roots ++ r.roots)
  | .guardBody c => .guardBody :: c.roots
  | .letFree c => .letFree :: c.roots
  | .letCases cz cs => .letCases :: (cz.roots ++ cs.roots)
  | .caseZero c => .caseZero :: c.roots
  | .caseSucc c => .caseSucc :: c.roots
  | .pairFst c => .pairFst :: c.roots
  | .pairSnd c => .pairSnd :: c.roots
  | c => [c.root]

/-- **The printed form of a certificate**, a function of the certificate alone: the tree of rule
names; the case split with its two subtrees labelled; a refutation with its multipliers, one per
leading atom in order; a divisibility certificate with its atom and divisor. -/
def CertX.text : CertX → String
  | .choice l r => s!"choice({l.text}, {r.text})"
  | .guardBody c => s!"guardBody({c.text})"
  | .letFree c => s!"letFree({c.text})"
  | .letCases cz cs => s!"letCases(zero: {cz.text}, succ: {cs.text})"
  | .caseZero c => s!"caseZero({c.text})"
  | .caseSucc c => s!"caseSucc({c.text})"
  | .pairFst c => s!"pairFst({c.text})"
  | .pairSnd c => s!"pairSnd({c.text})"
  | .freeN n ls => s!"free{n}(multipliers {ls})"
  | .parity n i d => s!"parity{n}(atom {i}, divisor {d})"
  | c => c.root.label

/-- **The rules of absence, one library** (K1), indexed by the extended certificate. -/
inductive AbsRuleX : {Γ : Ctx} → {a : Ty} → CertX → Env Γ → Tm Γ a → Prop where
  /-- NEG4's rule: a guard whose atom is false in `ρ`. -/
  | guardAtom {Γ : Ctx} {a : Ty} {ρ : Env Γ} {rel : Rel} {ts : List (Int × Var Γ .nat)} {k : Int}
      {e : Tm Γ a} :
      (∀ s, linVal ρ ts = some s → rel.test (s + k) = false) →
      AbsRuleX .guardAtom ρ (.guard (.atom rel ts k) e)
  /-- NEG4's rule (G4): a false atom on the first field of a pair variable. -/
  | guardProjAtom {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} {rel : Rel} {x : Var Γ (.pair b c)}
      {ts : List (Int × Var (b :: Γ) .nat)} {k : Int} {e : Tm Γ a} :
      (∀ s, linVal (.cons (fstVal (ρ.get x)) ρ) ts = some s → rel.test (s + k) = false) →
      AbsRuleX .guardProjAtom ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e)
  /-- **A2.2.** A guard whose condition is a chain of projections bound by `let` and then an atom,
  false at the chain's environment. -/
  | guardProj {Γ Δ : Ctx} {a : Ty} {ρ : Env Γ} (ch : Proj Γ Δ) {rel : Rel}
      {ts : List (Int × Var Δ .nat)} {k : Int} {e : Tm Γ a} :
      (∀ s, linVal (ch.env ρ) ts = some s → rel.test (s + k) = false) →
      AbsRuleX .guardProj ρ (.guard (ch.tm (.atom rel ts k)) e)
  | fail {Γ : Ctx} {a : Ty} {ρ : Env Γ} : AbsRuleX .fail ρ (.failed : Tm Γ a)
  | choice {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {c₁ c₂ : CertX} :
      AbsRuleX c₁ ρ e₁ → AbsRuleX c₂ ρ e₂ → AbsRuleX (.choice c₁ c₂) ρ (.choice e₁ e₂)
  | guardJoint {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} :
      ((∀ c ∈ leadAtoms e, c.Holds ρ) → False) → AbsRuleX .guardJoint ρ e
  | guardBody {Γ : Ctx} {a : Ty} {ρ : Env Γ} {g : Tm Γ .bit} {e : Tm Γ a} {c : CertX} :
      AbsRuleX c ρ e → AbsRuleX (.guardBody c) ρ (.guard g e)
  | letFree {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {body : Tm (b :: Γ) a} {c : CertX} :
      (∀ u : Val b, AbsRuleX c (.cons u ρ) body) → AbsRuleX (.letFree c) ρ (.let_ .free body)
  /-- **A2.1.** A case split on a private number unknown: the body absent at `y = 0` with `cz`, and
  at `y = succ w` with `cs`, uniformly in `w`. No subtree for `⊥`: the proof covers it (K10). -/
  | letCases {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a} {cz cs : CertX} :
      AbsRuleX cz (.cons .nzero ρ) body → (∀ w, AbsRuleX cs (.cons (.succ w) ρ) body) →
      AbsRuleX (.letCases cz cs) ρ (.let_ .free body)
  | caseZero {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ .nat} {z : Tm Γ a} {f : Tm (.nat :: Γ) a}
      {c : CertX} :
      ρ.get x = .nzero → AbsRuleX c ρ z → AbsRuleX (.caseZero c) ρ (.caseNat (.var x) z f)
  | caseSucc {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ .nat} {z : Tm Γ a} {f : Tm (.nat :: Γ) a}
      {u : Val .nat} {c : CertX} :
      ρ.get x = .succ u → AbsRuleX c (.cons u ρ) f → AbsRuleX (.caseSucc c) ρ (.caseNat (.var x) z f)
  | pairFst {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {c : CertX} :
      AbsRuleX c ρ e₁ → AbsRuleX (.pairFst c) ρ (.pair e₁ e₂)
  | pairSnd {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {c : CertX} :
      AbsRuleX c ρ e₂ → AbsRuleX (.pairSnd c) ρ (.pair e₁ e₂)
  /-- **A3.5.** `n` private number unknowns whose body's leading atoms the multipliers refute. The
term is a variable index with the shape as a premise (`peel`), so that inversion on any term
works. -/
  | freeN {Γ : Ctx} {a : Ty} {ρ : Env Γ} {n : Nat} {e : Tm Γ a} {body : Tm (natCtx n Γ) a}
      {ls : List Int} :
      peel n e = some body → refutesN n ρ (leadAtoms body) ls = true → AbsRuleX (.freeN n ls) ρ e
  /-- **A3.4.** `n` private number unknowns, a leading equality refuted by divisibility. -/
  | parity {Γ : Ctx} {a : Ty} {ρ : Env Γ} {n i : Nat} {d : Int} {e : Tm Γ a}
      {body : Tm (natCtx n Γ) a} :
      peel n e = some body → parityOk n ρ (leadAtoms body) i d = true →
      AbsRuleX (.parity n i d) ρ e

/-! ## The exclusion of each rule, proved once (B2) -/

/-- **A2.2.** The condition can succeed only at the chain's environment, where the atom is false. -/
theorem guardProj_excl {Γ Δ : Ctx} {a : Ty} {ρ : Env Γ} (ch : Proj Γ Δ) {rel : Rel}
    {ts : List (Int × Var Δ .nat)} {k : Int} {e : Tm Γ a}
    (hf : ∀ s, linVal (ch.env ρ) ts = some s → rel.test (s + k) = false) :
    Excl ρ (.guard (ch.tm (.atom rel ts k)) e) := by
  intro v hv hd
  rcases Derives.guard_iff.mp hd with rfl | ⟨hc, _⟩
  · exact nomatch hv
  · obtain ⟨s, hs, ht⟩ := Derives.atom_one_iff.mp (ch.one_of hc)
    rw [hf s hs] at ht; cases ht

/-- **A2.1, J1.** The case split excludes every total value. The unknown's approximation is `⊥`,
zero, or a successor (`Val.nat_ind`): zero and successors are the two subtrees; at `⊥` the body
derives only what it derives at zero (monotonicity in the environment, `Derives.env_mono`), which
the zero subtree excludes (K10). -/
theorem letCases_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a}
    (hz : Excl (.cons .nzero ρ) body) (hs : ∀ w, Excl (.cons (.succ w) ρ) body) :
    Excl ρ (.let_ .free body) := by
  intro v hv hd
  obtain ⟨u, _, hb⟩ := Derives.let_iff.mp hd
  revert hb
  refine Val.nat_ind (P := fun u => ¬ Derives (.cons u ρ) body v) ?_ ?_ ?_ u
  · exact fun hb => hz v hv
      (hb.env_mono (Cleap.Source.Env.Le.cons .bot (fun _ _ => Cleap.Source.Le.refl _)))
  · exact hz v hv
  · exact fun w _ => hs w v hv

/-- **A3.5.** A refuted joint store excludes every total value, at every vector of values of the
unknowns. -/
theorem freeN_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {n : Nat} {body : Tm (natCtx n Γ) a}
    {ls : List Int} (h : refutesN n ρ (leadAtoms body) ls = true) : Excl ρ (lets n body) := by
  intro v hv hd
  obtain ⟨δ, hδ, hb⟩ := derives_lets hd
  exact refutesN_sound h hδ (leadAtoms_holds hv hb)

/-- **A3.4.** An equality refuted by divisibility excludes every total value. -/
theorem parity_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {n i : Nat} {d : Int}
    {body : Tm (natCtx n Γ) a} (h : parityOk n ρ (leadAtoms body) i d = true) :
    Excl ρ (lets n body) := by
  intro v hv hd
  obtain ⟨δ, hδ, hb⟩ := derives_lets hd
  exact parityOk_sound h hδ (leadAtoms_holds hv hb)

/-- **B2: the exclusion of every rule of the library**, one induction: no total value is derived. -/
theorem AbsRuleX.excl {Γ : Ctx} {a : Ty} {c : CertX} {ρ : Env Γ} {e : Tm Γ a}
    (h : AbsRuleX c ρ e) : Excl ρ e := by
  induction h with
  | guardAtom hf => exact fun _ hv => (AbsRule.guardAtom hf).excl hv
  | guardProjAtom hf => exact fun _ hv => (AbsRule.guardProjAtom hf).excl hv
  | guardProj ch hf => exact guardProj_excl ch hf
  | fail => exact fail_excl
  | choice _ _ ih₁ ih₂ => exact choice_excl ih₁ ih₂
  | guardJoint h => exact fun _ hv hd => h (leadAtoms_holds hv hd)
  | guardBody _ ih => exact guardBody_excl ih
  | letFree _ ih => exact letFree_excl ih
  | letCases _ _ ihz ihs => exact letCases_excl ihz ihs
  | caseZero hx _ ih => exact caseZero_excl hx ih
  | caseSucc hx _ ih => exact caseSucc_excl hx ih
  | pairFst _ ih => exact pairFst_excl ih
  | pairSnd _ ih => exact pairSnd_excl ih
  | freeN hp h => exact (peel_spec hp) ▸ freeN_excl h
  | parity hp h => exact (peel_spec hp) ▸ parity_excl h

/-- **B2, invariance under public agreement**: every rule at a public input depends only on the
input. -/
theorem invariantX {a : Ty} (c : CertX) (body : Tm [.nat] a) (p : List Nat) :
    (iface p).Invariant (fun ρ => AbsRuleX c (envAt p ρ) body) :=
  fun _ τ hag h => show AbsRuleX c (.cons (gval (τ (.prog p))) .nil) body from
    (hag _ (mem_iface_prog p)) ▸ h

/-- **J1**: the case-split rule, invariant, for every pair of subtrees. -/
theorem letCases_invariant {a : Ty} (cz cs : CertX) (body : Tm [.nat] a) (p : List Nat) :
    (iface p).Invariant (fun ρ => AbsRuleX (.letCases cz cs) (envAt p ρ) body) :=
  invariantX _ body p

/-! ## Derived rules -/

/-- **B5: A2's two-unknown rule, derived** as the instance `n = 2` of `freeN`. -/
theorem AbsRuleX.free2 {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: .nat :: Γ) a}
    {ls : List Int} (h : refutes ρ (leadAtoms body) ls = true) :
    AbsRuleX (.freeN 2 ls) ρ (.let_ .free (.let_ .free body)) :=
  .freeN (n := 2) rfl h

/-- **J2.** One certificate for every value gives the case split with that certificate twice. -/
theorem letCases_of_uniform {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a} {c : CertX}
    (h : ∀ u, AbsRuleX c (.cons u ρ) body) : AbsRuleX (.letCases c c) ρ (.let_ .free body) :=
  .letCases (h _) (fun _ => h _)

/-- **J3.** NEG4's `guardProjAtom` is the chain of one first projection. -/
theorem guardProj_of_guardProjAtom {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} {rel : Rel}
    {x : Var Γ (.pair b c)} {ts : List (Int × Var (b :: Γ) .nat)} {k : Int} {e : Tm Γ a}
    (hf : ∀ s, linVal (.cons (fstVal (ρ.get x)) ρ) ts = some s → rel.test (s + k) = false) :
    AbsRuleX .guardProj ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e) :=
  .guardProj (.fst x .nil) hf

/-- **J3**, from the leaf: a certificate `guardProjAtom` gives `guardProj`. -/
theorem guardProj_of_leaf {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} {rel : Rel}
    {x : Var Γ (.pair b c)} {ts : List (Int × Var (b :: Γ) .nat)} {k : Int} {e : Tm Γ a}
    (h : AbsRuleX .guardProjAtom ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e)) :
    AbsRuleX .guardProj ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e) := by
  cases h with
  | guardProjAtom hf => exact guardProj_of_guardProjAtom hf

/-- **J4** at the head: each alternative absent with its own subtree. -/
theorem choice_rule {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {c₁ c₂ : CertX}
    (h₁ : AbsRuleX c₁ ρ e₁) (h₂ : AbsRuleX c₂ ρ e₂) : Excl ρ (.choice e₁ e₂) :=
  (AbsRuleX.choice h₁ h₂).excl

/-- **J4** under a private binding, uniformly: one subtree per alternative, each for every value. -/
theorem letFree_choice {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ e₂ : Tm (b :: Γ) a} {c₁ c₂ : CertX}
    (h₁ : ∀ u, AbsRuleX c₁ (.cons u ρ) e₁) (h₂ : ∀ u, AbsRuleX c₂ (.cons u ρ) e₂) :
    AbsRuleX (.letFree (.choice c₁ c₂)) ρ (.let_ .free (.choice e₁ e₂)) :=
  .letFree fun u => .choice (h₁ u) (h₂ u)

/-- **J4** under a private binding, by cases: each alternative absent at zero and at every
successor, with its own subtrees. -/
theorem letCases_choice {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm (.nat :: Γ) a}
    {z₁ z₂ s₁ s₂ : CertX} (hz₁ : AbsRuleX z₁ (.cons .nzero ρ) e₁) (hz₂ : AbsRuleX z₂ (.cons .nzero ρ) e₂)
    (hs₁ : ∀ w, AbsRuleX s₁ (.cons (.succ w) ρ) e₁) (hs₂ : ∀ w, AbsRuleX s₂ (.cons (.succ w) ρ) e₂) :
    AbsRuleX (.letCases (.choice z₁ z₂) (.choice s₁ s₂)) ρ (.let_ .free (.choice e₁ e₂)) :=
  .letCases (.choice hz₁ hz₂) (fun w => .choice (hs₁ w) (hs₂ w))

end Cleap.Bridge.AbsCases
