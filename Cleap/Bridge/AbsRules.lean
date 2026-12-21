import Cleap.Bridge.NEG4Absence
import Cleap.Bridge.LinBounds
library_module bridge

/-!
# Cleap.Bridge.AbsRules: absence by inversion, a library of rules (step A1, A1.1–A1.3)

doc/TASK-A1.md L1–L7, L10, C1–C4; doc/REVIEW-G3-NEG4-G4-V14-V15-P14-E8.md (its decisions on NEG4.3
and NEG4.4); `doc/NEGATION.md`; doc/DESIGN.md D43.

Step NEG4 gave two rules of absence (a false atom at the head, on number variables or on the first
field of a pair; `Cleap/Bridge/NEG4Absence.lean`). This module adds the rules a query with a private
unknown needs. Each rule is an inversion lemma on the source derivation (L1): its exclusion
(`AbsRuleA.excl`) shows that no **total** value is derived, and enumerates nothing.

* **Indexed by its certificate.** `AbsRuleA c ρ e` is indexed by `c : Cert`, the tree of rule names
  that proves it (P1 of doc/TASK-R1.md, stated here from the start). Step R1 indexes NEG4's two rules
  by name in `NEG4Absence.lean`; it had not merged when this step began, so the relation is local, and
  NEG4's two rules are restated as its leaves `guardAtom` and `guardProjAtom` with the same premises.
  Their exclusion is NEG4's (`AbsRule.excl`). When R1 merges, `AbsRuleA` restricted to the two leaves
  is R1's `AbsRuleN`; the report proposes how the two are joined.
* **A1.1.** Failure has no total result (L2, `fail`); a choice is absent when both alternatives are
  (L3, `choice`); a guard whose leading atoms are jointly unsatisfiable (L4, `guardJoint`), where no
  single atom need be false; and a guard in front of an absent body (`guardBody`, a choice recorded in
  the report).
* **A1.2.** `let y := free; body` is absent when `body` is absent for **every** admissible value of
  `y` with one certificate (L5, `letFree`). Every approximate value is admissible, `⊥` and incomplete
  numbers included. The universal is discharged by a checked procedure on the atoms (`jointEmpty`):
  each leading atom of `body` is translated to a bound on `y` (`srcLin`, with the meaning kept in both
  directions: `srcLin_truth`), and the meet of the bounds is checked empty (`Lin.meet`,
  `Lin.isEmpty`). Nothing is enumerated. The procedure is complete for its fragment
  (`jointEmpty_complete`): where it fails on translated atoms, some value of `y` passes every leading
  atom.
* **A1.3.** A `match` on a number variable is absent when the branch selected by the variable's
  value is (L7, `caseZero`, `caseSucc`); a pair has no **total** result when one of its components
  has none (L6, `pairFst`, `pairSnd`; totality is in `Excl`'s statement).
* **The checker** `absCert?` returns a certificate where one of the rules applies at the head;
  `absCert?_sound` proves the indexed relation at the certificate it returns. A certificate is printed
  as certified only from that proof.
* **Invariance under public agreement** (L1): a rule at the environment of a public input depends
  only on the input (`invariant`, and one lemma per rule of C1).
* **L10.** In `srcLin` the read of the bound variable stays demanded on both sides of the meaning
  lemma, and a term over another variable is read in the environment, never cancelled: an operand that
  doesn't decode makes the atom false (`srcLin` gives *false*), as it does at run time.
-/

open KicsLean (Valuation)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Complement
open Cleap.Source (Ctx Ty Tm Env Val Derives Total linVal Var Rel)
open Cleap.Bridge.Graph (iface mem_iface_prog numGraph)
open Cleap.Bridge.PVal (gval)
open Cleap.Bridge.NEG4Absence (AbsRule fstVal atomFalse atomFalse_spec envAt srcSpec)
open Cleap.Bridge.NEG3Complement (Lin)
open Cleap.Bridge.NEG4Atom (Refusal boundOf boundEq boundOf_holds boundEq_holds)

namespace Cleap.Bridge.AbsRules

/-! ## Exclusion -/

/-- **Exclusion** at `ρ`: no total value is derived. Totality is part of the statement (L6): a
value with `⊥` inside may still be derived. -/
def Excl {Γ : Ctx} {a : Ty} (ρ : Env Γ) (e : Tm Γ a) : Prop := ∀ v, Total v → ¬ Derives ρ e v

/-! ## The atoms of a guard -/

/-- A linear atom of the source, `Σ c · x + k rel 0`. -/
structure Atom (Γ : Ctx) where
  rel : Rel
  ts : List (Int × Var Γ .nat)
  k : Int

/-- The atom as a term. -/
def Atom.tm {Γ : Ctx} (c : Atom Γ) : Tm Γ .bit := .atom c.rel c.ts c.k

/-- The atom succeeds at `ρ`. -/
def Atom.Holds {Γ : Ctx} (ρ : Env Γ) (c : Atom Γ) : Prop := Derives ρ c.tm .one

/-- The leading atoms of a term: the conditions of its outermost chain of guards whose conditions
are atoms. -/
def leadAtoms {Γ : Ctx} {a : Ty} : Tm Γ a → List (Atom Γ)
  | .guard (.atom rel ts k) e => ⟨rel, ts, k⟩ :: leadAtoms e
  | _ => []

/-- Every leading atom of a term holds where the term derives a total value. -/
theorem leadAtoms_holds {Γ : Ctx} {a : Ty} {ρ : Env Γ} :
    ∀ {e : Tm Γ a} {v : Val a}, Total v → Derives ρ e v → ∀ c ∈ leadAtoms e, c.Holds ρ := by
  intro e v hv hd
  fun_induction leadAtoms e with
  | case1 _ _ rel ts k e ih =>
    rcases Derives.guard_iff.mp hd with rfl | ⟨hc, he⟩
    · exact nomatch hv
    · intro c hm
      cases hm with
      | head => exact hc
      | tail _ hm => exact ih hv he c hm
  | case2 _ _ e _ => intro c hm; exact nomatch hm

/-! ## The rules, indexed by their certificate -/

/-- **The certificate of an absence**: the tree of rule names that proves it. -/
inductive Cert where
  /-- NEG4's `AbsRule.guardAtom`: a false atom on number variables. -/
  | guardAtom
  /-- NEG4's `AbsRule.guardProjAtom`: a false atom on the first field of a pair. -/
  | guardProjAtom
  /-- L2: `failed`. -/
  | fail
  /-- L3: a choice whose two alternatives are absent. -/
  | choice (l r : Cert)
  /-- L4: leading atoms jointly unsatisfiable. -/
  | guardJoint
  /-- A guard in front of an absent body. -/
  | guardBody (c : Cert)
  /-- L5: a private unknown, the body absent for every value with one certificate. -/
  | letFree (c : Cert)
  /-- L7: a match on a number variable whose value is zero. -/
  | caseZero (c : Cert)
  /-- L7: a match on a number variable whose value is a successor. -/
  | caseSucc (c : Cert)
  /-- L6: a pair whose first component has no total result. -/
  | pairFst (c : Cert)
  /-- L6: a pair whose second component has no total result. -/
  | pairSnd (c : Cert)
  deriving DecidableEq, Repr

/-- **The root of a certificate** (step R2, B2): the name of the rule at the top of the tree. A table
names roots; proof trees are separate, and there may be many with one root. -/
inductive Root where
  | guardAtom
  | guardProjAtom
  | fail
  | choice
  | guardJoint
  | guardBody
  | letFree
  | caseZero
  | caseSucc
  | pairFst
  | pairSnd
  deriving DecidableEq, Repr

/-- The rule at the top of a certificate. -/
def Cert.root : Cert → Root
  | .guardAtom => .guardAtom
  | .guardProjAtom => .guardProjAtom
  | .fail => .fail
  | .choice _ _ => .choice
  | .guardJoint => .guardJoint
  | .guardBody _ => .guardBody
  | .letFree _ => .letFree
  | .caseZero _ => .caseZero
  | .caseSucc _ => .caseSucc
  | .pairFst _ => .pairFst
  | .pairSnd _ => .pairSnd

/-- The user-visible label of a root. -/
def Root.label : Root → String
  | .guardAtom => "guardAtom"
  | .guardProjAtom => "guardProjAtom"
  | .fail => "fail"
  | .choice => "choice"
  | .guardJoint => "guardJoint"
  | .guardBody => "guardBody"
  | .letFree => "letFree"
  | .caseZero => "caseZero"
  | .caseSucc => "caseSucc"
  | .pairFst => "pairFst"
  | .pairSnd => "pairSnd"

/-- Every root, in declaration order. -/
def Root.all : List Root :=
  [.guardAtom, .guardProjAtom, .fail, .choice, .guardJoint, .guardBody, .letFree, .caseZero,
    .caseSucc, .pairFst, .pairSnd]

theorem Root.mem_all (r : Root) : r ∈ Root.all := by cases r <;> decide

/-- The roots used anywhere in a certificate, top first (for the message of B3: a root disabled
in the table may still be used inside another rule's subproof). -/
def Cert.roots : Cert → List Root
  | .choice l r => .choice :: (l.roots ++ r.roots)
  | .guardBody c => .guardBody :: c.roots
  | .letFree c => .letFree :: c.roots
  | .caseZero c => .caseZero :: c.roots
  | .caseSucc c => .caseSucc :: c.roots
  | .pairFst c => .pairFst :: c.roots
  | .pairSnd c => .pairSnd :: c.roots
  | c => [c.root]

/-- **The rules of absence, indexed by certificate** (L1–L7). -/
inductive AbsRuleA : {Γ : Ctx} → {a : Ty} → Cert → Env Γ → Tm Γ a → Prop where
  /-- NEG4's rule: a guard whose atom is false in `ρ`. -/
  | guardAtom {Γ : Ctx} {a : Ty} {ρ : Env Γ} {rel : Rel} {ts : List (Int × Var Γ .nat)} {k : Int}
      {e : Tm Γ a} :
      (∀ s, linVal ρ ts = some s → rel.test (s + k) = false) →
      AbsRuleA .guardAtom ρ (.guard (.atom rel ts k) e)
  /-- NEG4's rule (G4): a false atom on the first field of a pair variable. -/
  | guardProjAtom {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} {rel : Rel} {x : Var Γ (.pair b c)}
      {ts : List (Int × Var (b :: Γ) .nat)} {k : Int} {e : Tm Γ a} :
      (∀ s, linVal (.cons (fstVal (ρ.get x)) ρ) ts = some s → rel.test (s + k) = false) →
      AbsRuleA .guardProjAtom ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e)
  /-- **L2.** `failed` has no total result. -/
  | fail {Γ : Ctx} {a : Ty} {ρ : Env Γ} : AbsRuleA .fail ρ (.failed : Tm Γ a)
  /-- **L3.** A choice is absent when both alternatives are. -/
  | choice {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} {c₁ c₂ : Cert} :
      AbsRuleA c₁ ρ e₁ → AbsRuleA c₂ ρ e₂ → AbsRuleA (.choice c₁ c₂) ρ (.choice e₁ e₂)
  /-- **L4.** The leading atoms of `e` are jointly unsatisfiable at `ρ`. -/
  | guardJoint {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} :
      ((∀ c ∈ leadAtoms e, c.Holds ρ) → False) → AbsRuleA .guardJoint ρ e
  /-- A guard in front of an absent body. -/
  | guardBody {Γ : Ctx} {a : Ty} {ρ : Env Γ} {g : Tm Γ .bit} {e : Tm Γ a} {c : Cert} :
      AbsRuleA c ρ e → AbsRuleA (.guardBody c) ρ (.guard g e)
  /-- **L5.** `let y := free; body` is absent when `body` is, with one certificate, for **every**
  admissible value of `y`: every approximate value, `⊥` included. -/
  | letFree {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {body : Tm (b :: Γ) a} {c : Cert} :
      (∀ u : Val b, AbsRuleA c (.cons u ρ) body) → AbsRuleA (.letFree c) ρ (.let_ .free body)
  /-- **L7.** A match on a number variable whose value is zero, with an absent zero branch. -/
  | caseZero {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ .nat} {z : Tm Γ a} {f : Tm (.nat :: Γ) a}
      {c : Cert} :
      ρ.get x = .nzero → AbsRuleA c ρ z → AbsRuleA (.caseZero c) ρ (.caseNat (.var x) z f)
  /-- **L7.** A match on a number variable whose value is the successor of `u`, with an absent
  successor branch at `u`. -/
  | caseSucc {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ .nat} {z : Tm Γ a} {f : Tm (.nat :: Γ) a}
      {u : Val .nat} {c : Cert} :
      ρ.get x = .succ u → AbsRuleA c (.cons u ρ) f → AbsRuleA (.caseSucc c) ρ (.caseNat (.var x) z f)
  /-- **L6.** A pair has no total result when its first component has none. -/
  | pairFst {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {c : Cert} :
      AbsRuleA c ρ e₁ → AbsRuleA (.pairFst c) ρ (.pair e₁ e₂)
  /-- **L6.** A pair has no total result when its second component has none. -/
  | pairSnd {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b} {c : Cert} :
      AbsRuleA c ρ e₂ → AbsRuleA (.pairSnd c) ρ (.pair e₁ e₂)

/-! ## The exclusion of each rule (L1) -/

/-- **L2.** `failed` derives only `⊥`. -/
theorem fail_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} : Excl ρ (.failed : Tm Γ a) := by
  intro v hv hd
  cases Derives.failed_iff.mp hd
  exact nomatch hv

/-- **L3.** A choice derives what one of its alternatives derives. -/
theorem choice_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e₁ e₂ : Tm Γ a} (h₁ : Excl ρ e₁)
    (h₂ : Excl ρ e₂) : Excl ρ (.choice e₁ e₂) := fun v hv hd =>
  (Derives.choice_iff.mp hd).elim (h₁ v hv) (h₂ v hv)

/-- **L4.** A total value passes every leading atom. -/
theorem guardJoint_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}
    (h : (∀ c ∈ leadAtoms e, c.Holds ρ) → False) : Excl ρ e := fun _ hv hd =>
  h (leadAtoms_holds hv hd)

theorem guardBody_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {g : Tm Γ .bit} {e : Tm Γ a}
    (h : Excl ρ e) : Excl ρ (.guard g e) := by
  intro v hv hd
  rcases Derives.guard_iff.mp hd with rfl | ⟨_, he⟩
  · exact nomatch hv
  · exact h v hv he

/-- **L5.** `let` binds one approximation of `free`, any one: the body excludes it. -/
theorem letFree_excl {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {body : Tm (b :: Γ) a}
    (h : ∀ u : Val b, Excl (.cons u ρ) body) : Excl ρ (.let_ .free body) := by
  intro v hv hd
  obtain ⟨u, _, hb⟩ := Derives.let_iff.mp hd
  exact h u v hv hb

/-- **L7**, zero: the successor branch can't be selected. -/
theorem caseZero_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ .nat} {z : Tm Γ a}
    {f : Tm (.nat :: Γ) a} (hx : ρ.get x = .nzero) (h : Excl ρ z) : Excl ρ (.caseNat (.var x) z f) := by
  intro v hv hd
  rcases Derives.caseNat_iff.mp hd with rfl | ⟨_, hz⟩ | ⟨u, hs, _⟩
  · exact nomatch hv
  · exact h v hv hz
  · have hle := Derives.var_iff.mp hs
    rw [hx] at hle
    cases hle

/-- **L7**, successor: the zero branch can't be selected, and the successor branch sees an
approximation of the predecessor, which the environment's monotonicity lifts to the predecessor. -/
theorem caseSucc_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {x : Var Γ .nat} {z : Tm Γ a}
    {f : Tm (.nat :: Γ) a} {u : Val .nat} (hx : ρ.get x = .succ u) (h : Excl (.cons u ρ) f) :
    Excl ρ (.caseNat (.var x) z f) := by
  intro v hv hd
  rcases Derives.caseNat_iff.mp hd with rfl | ⟨hs, _⟩ | ⟨u', hs, hf⟩
  · exact nomatch hv
  · have hle := Derives.var_iff.mp hs
    rw [hx] at hle
    cases hle
  · have hle := Derives.var_iff.mp hs
    rw [hx] at hle
    cases hle with
    | succ hle =>
      exact h v hv (hf.env_mono (Cleap.Source.Env.Le.cons hle (fun _ _ => Cleap.Source.Le.refl _)))

/-- **L6**, first component: a total pair has a total first component. -/
theorem pairFst_excl {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b}
    (h : Excl ρ e₁) : Excl ρ (.pair e₁ e₂) := by
  intro v hv hd
  rcases Derives.pair_iff.mp hd with rfl | ⟨v₁, v₂, rfl, h₁, _⟩
  · exact nomatch hv
  · cases hv with
    | pair hv₁ _ => exact h v₁ hv₁ h₁

/-- **L6**, second component. -/
theorem pairSnd_excl {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {e₁ : Tm Γ a} {e₂ : Tm Γ b}
    (h : Excl ρ e₂) : Excl ρ (.pair e₁ e₂) := by
  intro v hv hd
  rcases Derives.pair_iff.mp hd with rfl | ⟨v₁, v₂, rfl, _, h₂⟩
  · exact nomatch hv
  · cases hv with
    | pair _ hv₂ => exact h v₂ hv₂ h₂

/-- **The exclusion of every rule** (L1): no total value is derived. -/
theorem AbsRuleA.excl {Γ : Ctx} {a : Ty} {c : Cert} {ρ : Env Γ} {e : Tm Γ a}
    (h : AbsRuleA c ρ e) : Excl ρ e := by
  induction h with
  | guardAtom hf => exact fun _ hv => (AbsRule.guardAtom hf).excl hv
  | guardProjAtom hf => exact fun _ hv => (AbsRule.guardProjAtom hf).excl hv
  | fail => exact fail_excl
  | choice _ _ ih₁ ih₂ => exact choice_excl ih₁ ih₂
  | guardJoint h => exact guardJoint_excl h
  | guardBody _ ih => exact guardBody_excl ih
  | letFree _ ih => exact letFree_excl ih
  | caseZero hx _ ih => exact caseZero_excl hx ih
  | caseSucc hx _ ih => exact caseSucc_excl hx ih
  | pairFst _ ih => exact pairFst_excl ih
  | pairSnd _ ih => exact pairSnd_excl ih

/-- Forgetting the certificate: NEG4's two rules are the leaves of the relation. -/
theorem AbsRuleA.ofAbsRule {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (h : AbsRule ρ e) :
    ∃ c, AbsRuleA c ρ e := by
  cases h with
  | guardAtom hf => exact ⟨_, .guardAtom hf⟩
  | guardProjAtom hf => exact ⟨_, .guardProjAtom hf⟩

/-! ## A1.2: the bound of an atom on the bound variable (L5, L10) -/

/-- How an atom over `y :: Γ` reads, with the environment of `Γ` fixed: the summed coefficient of
`y`, the sum of the other terms (`none` when one of their variables isn't a total number), and
whether `y` is read at all. -/
structure Split where
  coeff : Int
  rest : Option Int
  reads : Bool

/-- The split of an atom's terms at `ρ`. A term over another variable is read in `ρ`, never
cancelled (L10). -/
def split {Γ : Ctx} (ρ : Env Γ) : List (Int × Var (.nat :: Γ) .nat) → Split
  | [] => ⟨0, some 0, false⟩
  | (c, .here) :: ts => let r := split ρ ts; ⟨c + r.coeff, r.rest, true⟩
  | (c, .there x) :: ts =>
    let r := split ρ ts
    ⟨r.coeff, (match (ρ.get x).num?, r.rest with
      | some n, some s => some (c * n + s)
      | _, _ => none), r.reads⟩

theorem split_none {Γ : Ctx} {ρ : Env Γ} (u : Val .nat) :
    ∀ {ts : List (Int × Var (.nat :: Γ) .nat)}, (split ρ ts).rest = none →
      linVal (.cons u ρ) ts = none
  | [], h => by cases h
  | (c, .here) :: ts, h => by
    show (match u.num?, linVal (.cons u ρ) ts with
      | some n, some s => some (c * n + s) | _, _ => none) = none
    rw [split_none u (ts := ts) h]
    cases u.num? <;> rfl
  | (c, .there x) :: ts, h => by
    show (match (ρ.get x).num?, linVal (.cons u ρ) ts with
      | some n, some s => some (c * n + s) | _, _ => none) = none
    change (match (ρ.get x).num?, (split ρ ts).rest with
      | some n, some s => some (c * n + s) | _, _ => none) = none at h
    cases hx : (ρ.get x).num? with
    | none => rfl
    | some m =>
      cases hr : (split ρ ts).rest with
      | none => rw [split_none u hr]
      | some s => rw [hx, hr] at h; cases h

theorem split_some {Γ : Ctx} {ρ : Env Γ} {u : Val .nat} {n : Nat} (hu : u.num? = some n) :
    ∀ {ts : List (Int × Var (.nat :: Γ) .nat)} {s : Int}, (split ρ ts).rest = some s →
      linVal (.cons u ρ) ts = some ((split ρ ts).coeff * n + s)
  | [], s, h => by cases h; show some (0 : Int) = some (0 * (n : Int) + 0); rw [Int.zero_mul, Int.add_zero]
  | (c, .here) :: ts, s, h => by
    show (match u.num?, linVal (.cons u ρ) ts with
      | some n, some s => some (c * n + s) | _, _ => none) = some ((c + (split ρ ts).coeff) * n + s)
    rw [hu, split_some hu (ts := ts) h, Int.add_mul, Int.add_assoc]
  | (c, .there x) :: ts, s, h => by
    show (match (ρ.get x).num?, linVal (.cons u ρ) ts with
      | some n, some s => some (c * n + s) | _, _ => none) = some ((split ρ ts).coeff * n + s)
    change (match (ρ.get x).num?, (split ρ ts).rest with
      | some n, some s => some (c * n + s) | _, _ => none) = some s at h
    cases hx : (ρ.get x).num? with
    | none => rw [hx] at h; cases h
    | some m =>
      cases hr : (split ρ ts).rest with
      | none => rw [hx, hr] at h; cases h
      | some t =>
        rw [hx, hr] at h; cases h
        rw [split_some hu hr, Int.add_left_comm]

theorem split_reads {Γ : Ctx} {ρ : Env Γ} {u : Val .nat} (hu : u.num? = none) :
    ∀ {ts : List (Int × Var (.nat :: Γ) .nat)}, (split ρ ts).reads = true →
      linVal (.cons u ρ) ts = none
  | [], h => by cases h
  | (c, .here) :: ts, _ => by
    show (match u.num?, linVal (.cons u ρ) ts with
      | some n, some s => some (c * n + s) | _, _ => none) = none
    rw [hu]
  | (c, .there x) :: ts, h => by
    show (match (ρ.get x).num?, linVal (.cons u ρ) ts with
      | some n, some s => some (c * n + s) | _, _ => none) = none
    rw [split_reads hu (ts := ts) h]
    cases (ρ.get x).num? <;> rfl

/-- The bound for a relation (`≤`, `=`), NEG4's arithmetic and step A1's equality. -/
def boundRelS : Rel → Int → Int → Except Refusal Lin
  | .le => boundOf
  | .eq => boundEq

theorem boundRelS_holds {r : Rel} {c k : Int} {b : Lin} (h : boundRelS r c k = .ok b) (n : Nat) :
    r.test (c * n + k) = true ↔ b.holds n := by
  cases r with
  | le =>
    show decide (c * n + k ≤ 0) = true ↔ _
    rw [decide_eq_true_iff]; exact boundOf_holds h n
  | eq =>
    show decide (c * n + k = 0) = true ↔ _
    rw [decide_eq_true_iff]; exact boundEq_holds h n

/-- **The bound of a source atom on the bound variable `y`**, at `ρ` (L5, L10): *false* when another
operand isn't a total number in `ρ`; refused when the atom doesn't read `y` (`noRoot`) or when `y`'s
coefficients sum to zero (`constant`). -/
def srcLin {Γ : Ctx} (ρ : Env Γ) (c : Atom (.nat :: Γ)) : Except Refusal Lin :=
  match (split ρ c.ts).rest with
  | none => .ok .ff
  | some s => if (split ρ c.ts).reads then boundRelS c.rel (split ρ c.ts).coeff (s + c.k)
    else .error .noRoot

/-- **The meaning is kept** (L10): on the translated fragment, the atom holds at `y = u` exactly
when `u` is a total number satisfying the bound. Both directions; `y`'s read is demanded on both
sides, so a `u` with `⊥` inside makes both false. -/
theorem srcLin_truth {Γ : Ctx} {ρ : Env Γ} {c : Atom (.nat :: Γ)} {b : Lin}
    (h : srcLin ρ c = .ok b) (u : Val .nat) :
    c.Holds (.cons u ρ) ↔ ∃ n, u.num? = some n ∧ b.holds n := by
  unfold Atom.Holds Atom.tm
  rw [Derives.atom_one_iff]
  unfold srcLin at h
  cases hr : (split ρ c.ts).rest with
  | none =>
    rw [hr] at h; cases h
    rw [split_none u hr]
    exact ⟨(fun ⟨_, h, _⟩ => nomatch h), fun ⟨_, _, h⟩ => h.elim⟩
  | some s =>
    rw [hr] at h
    cases hre : (split ρ c.ts).reads with
    | false => rw [hre] at h; cases h
    | true =>
      rw [hre] at h
      have hb : boundRelS c.rel (split ρ c.ts).coeff (s + c.k) = .ok b := h
      cases hu : u.num? with
      | none =>
        rw [split_reads hu hre]
        exact ⟨(fun ⟨_, h, _⟩ => nomatch h), fun ⟨_, h, _⟩ => nomatch h⟩
      | some n =>
        rw [split_some hu hr]
        constructor
        · rintro ⟨_, he, ht⟩
          cases he
          rw [Int.add_assoc] at ht
          exact ⟨n, rfl, (boundRelS_holds hb n).mp ht⟩
        · rintro ⟨_, he, hn⟩
          cases he
          refine ⟨_, rfl, ?_⟩
          rw [Int.add_assoc]
          exact (boundRelS_holds hb n).mpr hn

/-! ## A1.2: the meet of bounds, checked empty -/

end Cleap.Bridge.AbsRules

namespace Cleap.Bridge.NEG3Complement

/-- A bound's least element and its greatest, if any. -/
def Lin.lo : Lin → Nat
  | .le _ => 0
  | .ge c => c
  | .ff => 1
  | .iv lo _ => lo

def Lin.hi : Lin → Option Nat
  | .le c => some c
  | .ge _ => none
  | .ff => some 0
  | .iv _ hi => some hi

/-- A bound holds between its least and greatest element. -/
def Lin.Within (lo : Nat) (hi : Option Nat) (n : Nat) : Prop :=
  lo ≤ n ∧ ∀ h, hi = some h → n ≤ h

theorem Lin.holds_iff : ∀ (b : Lin) (n : Nat), b.holds n ↔ Lin.Within b.lo b.hi n
  | .le c, n => ⟨fun h => ⟨Nat.zero_le n, fun _ he => by cases he; exact h⟩,
      fun ⟨_, h⟩ => h c rfl⟩
  | .ge c, n => ⟨(fun h => ⟨h, fun _ he => nomatch he⟩), fun ⟨h, _⟩ => h⟩
  | .ff, n => ⟨False.elim, fun ⟨h₁, h₂⟩ =>
      absurd (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one h₁) (h₂ 0 rfl)) (Nat.lt_irrefl 0)⟩
  | .iv lo hi, n => ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, fun _ he => by cases he; exact h₂⟩,
      fun ⟨h₁, h₂⟩ => ⟨h₁, h₂ hi rfl⟩⟩

/-- The smaller of two optional upper bounds (`none` is no bound). -/
def minHi : Option Nat → Option Nat → Option Nat
  | none, h => h
  | some h, none => some h
  | some h₁, some h₂ => some (min h₁ h₂)

theorem minHi_le {h₁ h₂ : Option Nat} {n : Nat} :
    (∀ h, minHi h₁ h₂ = some h → n ≤ h) ↔ (∀ h, h₁ = some h → n ≤ h) ∧ (∀ h, h₂ = some h → n ≤ h) := by
  cases h₁ with
  | none => exact ⟨(fun h => ⟨(fun _ he => nomatch he), h⟩), fun ⟨_, h⟩ => h⟩
  | some a =>
    cases h₂ with
    | none => exact ⟨(fun h => ⟨h, fun _ he => nomatch he⟩), fun ⟨h, _⟩ => h⟩
    | some b =>
      constructor
      · intro h
        have := Nat.le_min.mp (h _ rfl)
        exact ⟨(fun _ he => by cases he; exact this.1), fun _ he => by cases he; exact this.2⟩
      · intro ⟨h₁, h₂⟩ _ he
        cases he
        exact Nat.le_min.mpr ⟨h₁ a rfl, h₂ b rfl⟩

/-- **The meet** of two bounds: the interval between the larger least and the smaller greatest. -/
def Lin.meet (a b : Lin) : Lin :=
  match minHi a.hi b.hi with
  | none => .ge (max a.lo b.lo)
  | some h => .iv (max a.lo b.lo) h

theorem Lin.meet_holds (a b : Lin) (n : Nat) : (a.meet b).holds n ↔ a.holds n ∧ b.holds n := by
  rw [Lin.holds_iff a, Lin.holds_iff b, Lin.holds_iff (a.meet b)]
  have hmeet : (a.meet b).lo = max a.lo b.lo ∧ (a.meet b).hi = minHi a.hi b.hi := by
    unfold Lin.meet
    cases minHi a.hi b.hi <;> exact ⟨rfl, rfl⟩
  rw [hmeet.1, hmeet.2]
  unfold Lin.Within
  rw [Nat.max_le, minHi_le]
  exact ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ => ⟨⟨h₁, h₃⟩, h₂, h₄⟩, fun ⟨⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨⟨h₁, h₂⟩, h₃, h₄⟩⟩

/-- The meet of a list of bounds; *true* (`x ≥ 0`) for none. -/
def Lin.meetAll : List Lin → Lin
  | [] => .ge 0
  | b :: bs => b.meet (Lin.meetAll bs)

theorem Lin.meetAll_holds : ∀ (bs : List Lin) (n : Nat), (Lin.meetAll bs).holds n ↔ ∀ b ∈ bs, b.holds n
  | [], n => ⟨(fun _ _ h => nomatch h), fun _ => Nat.zero_le n⟩
  | b :: bs, n => by
    rw [Lin.meetAll, Lin.meet_holds, Lin.meetAll_holds bs n]
    exact ⟨fun ⟨h₁, h₂⟩ c hc => by
        cases hc with
        | head => exact h₁
        | tail _ hc => exact h₂ c hc,
      fun h => ⟨h b (.head _), fun c hc => h c (.tail _ hc)⟩⟩

/-- **The emptiness check** of a bound. -/
def Lin.isEmpty : Lin → Bool
  | .ff => true
  | .iv lo hi => decide (hi < lo)
  | _ => false

/-- The check is sound: an empty bound holds nowhere. -/
theorem Lin.isEmpty_sound : ∀ {b : Lin}, b.isEmpty = true → ∀ n, ¬ b.holds n
  | .ff, _, _, h => h
  | .iv lo _, he, _, ⟨h₁, h₂⟩ =>
    absurd (Nat.lt_of_le_of_lt (Nat.le_trans h₁ h₂) (of_decide_eq_true he)) (Nat.lt_irrefl lo)
  | .le _, he, _, _ => nomatch he
  | .ge _, he, _, _ => nomatch he

/-- The check is complete: a bound it passes holds at its least element. -/
theorem Lin.isEmpty_complete : ∀ {b : Lin}, b.isEmpty = false → b.holds b.lo
  | .le c, _ => Nat.zero_le c
  | .ge _, _ => Nat.le_refl _
  | .ff, he => nomatch he
  | .iv lo _, he => ⟨Nat.le_refl lo, Nat.not_lt.mp (of_decide_eq_false he)⟩

end Cleap.Bridge.NEG3Complement

namespace Cleap.Bridge.AbsRules

open Cleap.Bridge.NEG3Complement (minHi minHi_le)

/-- The bounds of a list of atoms, if every one translates. -/
def bounds {Γ : Ctx} (ρ : Env Γ) : List (Atom (.nat :: Γ)) → Option (List Lin)
  | [] => some []
  | c :: cs => match srcLin ρ c, bounds ρ cs with
    | .ok b, some bs => some (b :: bs)
    | _, _ => none

/-- At a total number `n`, the atoms hold exactly where their bounds do. -/
theorem bounds_holds {Γ : Ctx} {ρ : Env Γ} {u : Val .nat} {n : Nat} (hu : u.num? = some n) :
    ∀ {cs : List (Atom (.nat :: Γ))} {bs : List Lin}, bounds ρ cs = some bs →
      ((∀ c ∈ cs, c.Holds (.cons u ρ)) ↔ ∀ b ∈ bs, b.holds n)
  | [], bs, h => by
    cases h
    exact ⟨(fun _ _ h => nomatch h), fun _ _ h => nomatch h⟩
  | c :: cs, bs, h => by
    unfold bounds at h
    cases hc : srcLin ρ c with
    | error _ => rw [hc] at h; cases h
    | ok b =>
      cases hcs : bounds ρ cs with
      | none => rw [hc, hcs] at h; cases h
      | some bs' =>
        rw [hc, hcs] at h; cases h
        have ih := bounds_holds hu hcs
        have hb : c.Holds (.cons u ρ) ↔ b.holds n := by
          rw [srcLin_truth hc u]
          exact ⟨fun ⟨_, he, h⟩ => by rw [hu] at he; cases he; exact h, fun h => ⟨n, hu, h⟩⟩
        constructor
        · intro hall d hd
          cases hd with
          | head => exact hb.mp (hall c (.head _))
          | tail _ hd => exact ih.mp (fun e he => hall e (.tail _ he)) d hd
        · intro hall d hd
          cases hd with
          | head => exact hb.mpr (hall b (.head _))
          | tail _ hd => exact ih.mpr (fun e he => hall e (.tail _ he)) d hd

/-- A translated atom that holds at `y = u` makes `u` a total number. -/
theorem num_of_holds {Γ : Ctx} {ρ : Env Γ} {c : Atom (.nat :: Γ)} {b : Lin}
    (h : srcLin ρ c = .ok b) {u : Val .nat} (hc : c.Holds (.cons u ρ)) : ∃ n, u.num? = some n :=
  let ⟨n, hn, _⟩ := (srcLin_truth h u).mp hc; ⟨n, hn⟩

/-- **The checked procedure for L5's universal**: the body's leading atoms are nonempty, each
translates to a bound on `y`, and the meet of the bounds is empty. -/
def jointEmpty {Γ : Ctx} {a : Ty} (ρ : Env Γ) (body : Tm (.nat :: Γ) a) : Bool :=
  match leadAtoms body with
  | [] => false
  | c :: cs => match bounds ρ (c :: cs) with
    | some bs => (Lin.meetAll bs).isEmpty
    | none => false

/-- **C2's procedure is sound**: where it passes, the joint rule holds at **every** value of `y`. -/
theorem jointEmpty_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a}
    (h : jointEmpty ρ body = true) (u : Val .nat) : AbsRuleA .guardJoint (.cons u ρ) body := by
  refine .guardJoint fun hall => ?_
  unfold jointEmpty at h
  split at h
  · cases h
  · rename_i c cs hlead
    rw [hlead] at hall
    cases hb : bounds ρ (c :: cs) with
    | none => rw [hb] at h; cases h
    | some bs =>
      rw [hb] at h
      have hc : bounds ρ (c :: cs) = some bs := hb
      unfold bounds at hc
      cases hsc : srcLin ρ c with
      | error _ => rw [hsc] at hc; cases hc
      | ok b₀ =>
        obtain ⟨n, hn⟩ := num_of_holds hsc (hall c (.head _))
        exact Lin.isEmpty_sound h n ((Lin.meetAll_holds bs n).mpr ((bounds_holds hn hb).mp hall))

/-- **How far the procedure reaches** (complete for its fragment): where every leading atom
translates and the meet is not empty, some total value of `y` passes every leading atom, so no
certificate of `letFree` can be found from the leading atoms. -/
theorem jointEmpty_complete {Γ : Ctx} {a : Ty} {ρ : Env Γ} {body : Tm (.nat :: Γ) a} {bs : List Lin}
    (hb : bounds ρ (leadAtoms body) = some bs) (he : (Lin.meetAll bs).isEmpty = false) :
    ∃ n, ∀ c ∈ leadAtoms body, c.Holds (.cons (Val.ofNat n) ρ) :=
  ⟨_, (bounds_holds (num_ofNat _) hb).mpr
    ((Lin.meetAll_holds bs _).mp (Lin.isEmpty_complete he))⟩
where
  num_ofNat : ∀ n, (Val.ofNat n).num? = some n
    | 0 => rfl
    | n + 1 => by
      show Option.map (· + 1) (Val.ofNat n).num? = some (n + 1)
      rw [num_ofNat n]; rfl

/-! ## The checker -/

/-- The head rules of NEG4, by certificate (a guard whose condition is a false atom). -/
def guardHead? {Γ : Ctx} (ρ : Env Γ) : Tm Γ .bit → Option Cert
  | .atom rel ts k => if atomFalse ρ rel ts k then some .guardAtom else none
  | .let_ (.fst (.var x)) (.atom rel ts k) =>
    if atomFalse (.cons (fstVal (ρ.get x)) ρ) rel ts k then some .guardProjAtom else none
  | _ => none

theorem guardHead?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {g : Tm Γ .bit} {c : Cert} (e : Tm Γ a)
    (h : guardHead? ρ g = some c) : AbsRuleA c ρ (.guard g e) := by
  unfold guardHead? at h
  split at h
  · split at h
    · cases h; exact .guardAtom (atomFalse_spec (by assumption))
    · cases h
  · split at h
    · cases h; exact .guardProjAtom (atomFalse_spec (by assumption))
    · cases h
  · cases h

/-- **The checker**: a certificate of absence at `ρ`, where one of the rules applies. -/
def absCert? {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Option Cert
  | .failed => some .fail
  | .choice e₁ e₂ => match absCert? ρ e₁, absCert? ρ e₂ with
    | some c₁, some c₂ => some (.choice c₁ c₂)
    | _, _ => none
  | .guard g e => match guardHead? ρ g with
    | some c => some c
    | none => (absCert? ρ e).map .guardBody
  | .let_ .free body => letFree? ρ body
  | .caseNat (.var x) z f => match ρ.get x with
    | .nzero => (absCert? ρ z).map .caseZero
    | .succ u => (absCert? (.cons u ρ) f).map .caseSucc
    | _ => none
  | .pair e₁ e₂ => match absCert? ρ e₁ with
    | some c => some (.pairFst c)
    | none => (absCert? ρ e₂).map .pairSnd
  | _ => none
where
  /-- L5 is checked only for a number variable, by the bounds procedure. -/
  letFree? {Γ : Ctx} {a b : Ty} (ρ : Env Γ) (body : Tm (b :: Γ) a) : Option Cert :=
    match b, body with
    | .nat, body => if jointEmpty ρ body then some (.letFree .guardJoint) else none
    | _, _ => none

theorem letFree?_sound {Γ : Ctx} {a b : Ty} {ρ : Env Γ} {body : Tm (b :: Γ) a} {c : Cert}
    (h : absCert?.letFree? ρ body = some c) : AbsRuleA c ρ (.let_ .free body) := by
  unfold absCert?.letFree? at h
  split at h
  · split at h
    · rename_i hj; cases h; exact .letFree (jointEmpty_sound hj)
    · cases h
  · cases h

/-- **The checker is sound**: the relation holds at the certificate it returns. -/
theorem absCert?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : Cert}
    (h : absCert? ρ e = some c) : AbsRuleA c ρ e := by
  fun_induction absCert? ρ e generalizing c with
  | case1 => cases h; exact .fail
  | case2 _ _ _ _ _ c₁ c₂ h₂ h₁ ih₁ ih₂ => cases h; exact .choice (ih₁ h₁) (ih₂ h₂)
  | case3 => cases h
  | case4 _ _ _ g e c' hg => cases h; exact guardHead?_sound e hg
  | case5 _ _ _ g e hg ih =>
    cases hc : absCert? _ e with
    | none => rw [hc] at h; cases h
    | some c' => rw [hc] at h; cases h; exact .guardBody (ih hc)
  | case6 _ _ _ _ body => exact letFree?_sound h
  | case7 _ _ _ x z f hx ih =>
    cases hc : absCert? _ z with
    | none => rw [hc] at h; cases h
    | some c' => rw [hc] at h; cases h; exact .caseZero hx (ih hc)
  | case8 _ _ _ x z f u hx ih =>
    cases hc : absCert? _ f with
    | none => rw [hc] at h; cases h
    | some c' => rw [hc] at h; cases h; exact .caseSucc hx (ih hc)
  | case9 => cases h
  | case10 _ _ _ _ e₁ e₂ c' h₁ ih => cases h; exact .pairFst (ih h₁)
  | case11 _ _ _ _ e₁ e₂ h₁ _ ih₂ =>
    cases hc : absCert? _ e₂ with
    | none => rw [hc] at h; cases h
    | some c' => rw [hc] at h; cases h; exact .pairSnd (ih₂ hc)
  | case12 => cases h

/-- A passing checker excludes every total value. -/
theorem absCert?_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {c : Cert}
    (h : absCert? ρ e = some c) : Excl ρ e :=
  (absCert?_sound h).excl

/-! ## Invariance under public agreement (L1) -/

/-- **A rule at a public input depends only on the input**: every rule, every certificate. -/
theorem invariant {a : Ty} (c : Cert) (body : Tm [.nat] a) (p : List Nat) :
    (iface p).Invariant (fun ρ => AbsRuleA c (envAt p ρ) body) :=
  fun _ τ hag h => show AbsRuleA c (.cons (gval (τ (.prog p))) .nil) body from
    (hag _ (mem_iface_prog p)) ▸ h

/-- **C1, L2**: the failure rule, invariant. -/
theorem fail_invariant {a : Ty} (body : Tm [.nat] a) (p : List Nat) :
    (iface p).Invariant (fun ρ => AbsRuleA .fail (envAt p ρ) body) := invariant _ body p

/-- **C1, L3**: the choice rule, invariant, for every pair of certificates. -/
theorem choice_invariant {a : Ty} (c₁ c₂ : Cert) (body : Tm [.nat] a) (p : List Nat) :
    (iface p).Invariant (fun ρ => AbsRuleA (.choice c₁ c₂) (envAt p ρ) body) := invariant _ body p

/-- **C1, L4**: the joint rule, invariant. -/
theorem guardJoint_invariant {a : Ty} (body : Tm [.nat] a) (p : List Nat) :
    (iface p).Invariant (fun ρ => AbsRuleA .guardJoint (envAt p ρ) body) := invariant _ body p

/-- **C2, L5**: the private-binding rule, invariant. -/
theorem letFree_invariant {a : Ty} (c : Cert) (body : Tm [.nat] a) (p : List Nat) :
    (iface p).Invariant (fun ρ => AbsRuleA (.letFree c) (envAt p ρ) body) := invariant _ body p

/-! ## The absence specification of a query, with the library (as NEG4's `absSpec`) -/

/-- The declared negative evidence of absence: some rule of the library, at the public root's
value. -/
def absNegA (body : Tm [.nat] .nat) (p : List Nat) (ρ : Valuation) : Prop :=
  ∃ c, AbsRuleA c (envAt p ρ) body

theorem absNegA_invariant (body : Tm [.nat] .nat) (p : List Nat) :
    (iface p).Invariant (absNegA body p) :=
  fun σ τ hag ⟨c, h⟩ => ⟨c, invariant c body p σ τ hag h⟩

theorem absNegA_excl (A : Valuation → Prop) (body : Tm [.nat] .nat) (p : List Nat) (ρ : Valuation)
    (h : absNegA body p ρ) : ¬ ∃ v, (srcSpec A body p).obs v ∧ (srcSpec A body p).graph ρ v :=
  fun ⟨_, hv, _, hd⟩ => let ⟨_, hc⟩ := h; hc.excl _ hv hd

/-- **The absence specification with the library**: `Spec.noResult` of the source graph's
specification, whose declared negative evidence is the library's rules. -/
noncomputable def absSpecA (A : Valuation → Prop) (body : Tm [.nat] .nat) (p : List Nat) : Spec Unit :=
  (srcSpec A body p).noResult (absNegA body p) (absNegA_invariant body p) (absNegA_excl A body p)

noncomputable def absRunA (A : Valuation → Prop) (body : Tm [.nat] .nat) (p : List Nat) :
    Run (absSpecA A body p) false :=
  Run.ofEvidence _ trivial

theorem absRunA_sound (A : Valuation → Prop) (body : Tm [.nat] .nat) (p : List Nat) :
    NegSound (absRunA A body p) :=
  negSound_ofEvidence _ _

theorem absRunA_covers (A : Valuation → Prop) (body : Tm [.nat] .nat) (p : List Nat) :
    NegCoversRules (absRunA A body p) :=
  coversRules_ofEvidence _ _

/-- **Absence from the library**: where the checker returns a certificate at the public root's
value, every observation of the source graph is excluded, through the request's sound answer. -/
theorem absent_of_cert {A : Valuation → Prop} {body : Tm [.nat] .nat} {p : List Nat}
    {ρ : Valuation} {c : Cert} (hρ : Public A (iface p) ρ) (h : absCert? (envAt p ρ) body = some c) :
    Absent (srcSpec A body p) ρ :=
  absent_of_answer (absRunA_sound A body p)
    (absRunA_covers A body p () trivial ρ hρ ⟨c, absCert?_sound h⟩)

/-- **At an input numeral**: a certificate at `x` excludes every value of the user's graph. -/
theorem absent_numGraph {body : Tm [.nat] .nat} {x : Nat} {c : Cert}
    (h : absCert? (.cons (Val.ofNat x) .nil) body = some c) (v : Val .nat) : ¬ numGraph body x v :=
  fun ⟨hv, hd⟩ => absCert?_excl h v hv hd

end Cleap.Bridge.AbsRules
