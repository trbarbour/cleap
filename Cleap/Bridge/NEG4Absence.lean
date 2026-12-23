import Cleap.Bridge.Graph
import KicsLean.NegCertified
library_module bridge

/-!
# Cleap.Bridge.NEG4Absence: absence, licensed by a rule (step NEG4, NEG4.4)

doc/TASK-NEG4.md N7, N8, B4; doc/REVIEW-B8-V11-G2-NEG3-P13-S12-E7-V13.md ("What exactness and
absence mean").

"No result at the input" is the negative request of `Spec.noResult` (D6 of doc/TASK-NEG3.md, N7).
Its obligation is semantic: every allowed result at the fixed input is excluded, private
alternatives accounted for. A proof of absence counts as declared negative evidence only through a
rule of the absence specification (N8). This module gives one rule, on the source reading:

* **The rule** `AbsRule`: a guard whose atom is false in the environment, in front of any body
  (`atom!(…) &> e`). Its exclusion (`AbsRule.excl`) is an inversion of the source derivation
  (`Derives.guard_iff`, `Derives.atom_iff`): it enumerates nothing, and the body may contain a
  generator with no bound.
* **The check** `absCheck`: decides the rule's premise on the term; sound (`absCheck_sound`).
* **The absence specification of a query** (`absSpec`): `Spec.noResult` of the source graph's
  specification, whose declared negative evidence at `ρ` is the rule at the public root's value.
  Its run of the declared evidence (`Run.ofEvidence`) is negatively sound and covers the rule, and a
  negatively sound answer of it establishes absence (`absent_of_answer`).
* **At an input numeral** (`absent_numGraph`): a passing check at `x` excludes every observed value
  of the user's graph `numGraph body x`.
-/

open KicsLean (Valuation)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Complement
open Cleap.Source (Ctx Ty Tm Env Val Derives Total linVal)
open Cleap.Bridge.PVal (gval)
open Cleap.Bridge.Graph (srcGraph iface mem_iface_prog numGraph)

namespace Cleap.Bridge.NEG4Absence

/-! ## The rule (N8) -/

/-- The first field of a pair value; `⊥` for `⊥` (G4). -/
def fstVal {b c : Ty} : Val (.pair b c) → Val b
  | .pair u _ => u
  | .bot => .bot

/-- Every first field derived from a pair lies below the first field of its value (G4). -/
theorem le_fstVal {b c : Ty} {u : Val b} {w : Val (.pair b c)} (h : Val.pair u .bot ⊑ w) :
    u ⊑ fstVal w := by
  cases h with
  | pair h₁ _ => exact h₁

/-- **The absence rule** (N8): in the environment `ρ`, a guard whose atom is false (its expression
has no value satisfying the relation), in front of any body. -/
inductive AbsRule : {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Prop where
  | guardAtom {Γ : Ctx} {a : Ty} {ρ : Env Γ} {rel : Cleap.Source.Rel}
      {ts : List (Int × Cleap.Source.Var Γ .nat)} {k : Int} {e : Tm Γ a} :
      (∀ s, linVal ρ ts = some s → rel.test (s + k) = false) →
      AbsRule ρ (.guard (.atom rel ts k) e)
  /-- **G4** (C6 of doc/TASK-G4.md): a guard whose atom reads the first field of a pair variable,
  bound by a `let` (`atom!(… p.1 …) &> e`), false at the first field of the pair's value. -/
  | guardProjAtom {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} {rel : Cleap.Source.Rel}
      {x : Cleap.Source.Var Γ (.pair b c)} {ts : List (Int × Cleap.Source.Var (b :: Γ) .nat)}
      {k : Int} {e : Tm Γ a} :
      (∀ s, linVal (.cons (fstVal (ρ.get x)) ρ) ts = some s → rel.test (s + k) = false) →
      AbsRule ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e)

/-- A number's numeral survives refinement (as `Val.num?_le`, proved without `propext`, so that
the rule's exclusion stays axiom-free). -/
theorem num_mono : ∀ {a : Ty} {u u' : Val a} {n : Nat}, u ⊑ u' → u.num? = some n → u'.num? = some n := by
  intro a u u' n h
  induction h generalizing n with
  | bot => intro h; cases h
  | zero => intro h; exact h
  | one => intro h; exact h
  | pair _ _ _ _ => intro h; cases h
  | nzero => intro h; exact h
  | succ _ ih =>
    rename_i v w _
    intro h
    show Option.map (· + 1) (Val.num? w) = some n
    change Option.map (· + 1) (Val.num? v) = some n at h
    cases hv : Val.num? v with
    | none => rw [hv] at h; cases h
    | some m => rw [hv] at h; cases h; rw [ih hv]; rfl

/-- An atom's sum survives refinement of the environment (as `linVal_le`, without `propext`). -/
theorem linVal_mono {Γ : Ctx} {ρ ρ' : Env Γ} (h : Cleap.Source.Env.Le ρ ρ') :
    ∀ {ts : List (Int × Cleap.Source.Var Γ .nat)} {s : Int}, linVal ρ ts = some s → linVal ρ' ts = some s
  | [], _, hs => hs
  | (c, x) :: ts, s, hs => by
    unfold linVal at hs ⊢
    cases hx : (ρ.get x).num? with
    | none => rw [hx] at hs; cases hs
    | some n =>
      cases ht : linVal ρ ts with
      | none => rw [hx, ht] at hs; cases hs
      | some t => rw [hx, ht] at hs; rw [num_mono (h _ x) hx, linVal_mono h ht]; exact hs

/-- The exclusion of `guardProjAtom`, by inversion: the let-bound value lies below the pair's first
field, so the atom reads the same sum at the first field, where it is false. -/
theorem guardProj_excl {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} {rel : Cleap.Source.Rel}
    {x : Cleap.Source.Var Γ (.pair b c)} {ts : List (Int × Cleap.Source.Var (b :: Γ) .nat)}
    {k : Int} {e : Tm Γ a}
    (hf : ∀ s, linVal (.cons (fstVal (ρ.get x)) ρ) ts = some s → rel.test (s + k) = false)
    {v : Val a} (hv : Total v) : ¬ Derives ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e) v := by
  intro hd
  rcases Derives.guard_iff.mp hd with rfl | ⟨hc, _⟩
  · exact nomatch hv
  · obtain ⟨u, hu, ha⟩ := Derives.let_iff.mp hc
    rcases Derives.atom_iff.mp ha with h | ⟨_, s, hs, ht⟩
    · cases h
    have hle : u ⊑ fstVal (ρ.get x) := by
      rcases Derives.fst_iff.mp hu with rfl | hp
      · exact .bot
      · exact le_fstVal (Derives.var_iff.mp hp)
    have hs' := linVal_mono (ρ := .cons u ρ) (ρ' := .cons (fstVal (ρ.get x)) ρ)
      (fun _ y => by cases y with | here => exact hle | there y => exact Cleap.Source.Le.refl _) hs
    rw [hf s hs'] at ht; cases ht

/-- **The rule's exclusion**, by inversion: no total value is derived. Nothing is enumerated; the
body `e` is never inspected. -/
theorem AbsRule.excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (h : AbsRule ρ e) {v : Val a}
    (hv : Total v) : ¬ Derives ρ e v := by
  cases h with
  | guardAtom hf =>
    intro hd
    rcases Derives.guard_iff.mp hd with rfl | ⟨hc, _⟩
    · exact nomatch hv
    · rcases Derives.atom_iff.mp hc with h | ⟨_, s, hs, ht⟩
      · cases h
      · rw [hf s hs] at ht; cases ht
  | guardProjAtom hf => exact guardProj_excl hf hv

/-- The test of an atom's falsity in an environment. -/
def atomFalse {Γ : Ctx} (ρ : Env Γ) (rel : Cleap.Source.Rel)
    (ts : List (Int × Cleap.Source.Var Γ .nat)) (k : Int) : Bool :=
  match linVal ρ ts with
  | some s => !rel.test (s + k)
  | none => true

theorem atomFalse_spec {Γ : Ctx} {ρ : Env Γ} {rel : Cleap.Source.Rel}
    {ts : List (Int × Cleap.Source.Var Γ .nat)} {k : Int} (h : atomFalse ρ rel ts k = true) :
    ∀ s, linVal ρ ts = some s → rel.test (s + k) = false := by
  intro s hs
  unfold atomFalse at h
  rw [hs] at h
  change (!rel.test (s + k)) = true at h
  cases ht : rel.test (s + k) with
  | false => rfl
  | true => rw [ht] at h; cases h

/-- The check of the guard condition of a term's head. -/
def guardCheck {Γ : Ctx} (ρ : Env Γ) : Tm Γ .bit → Bool
  | .atom rel ts k => atomFalse ρ rel ts k
  | _ => false

/-- **The check** of the rule (N8): the term is a guard whose condition is an atom false in `ρ`. -/
def absCheck {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Bool
  | .guard c _ => guardCheck ρ c
  | _ => false

theorem guardCheck_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} :
    ∀ {c : Tm Γ .bit} (e : Tm Γ a), guardCheck ρ c = true → AbsRule ρ (.guard c e)
  | .atom _ _ _, _, h => .guardAtom (atomFalse_spec h)
  | .var _, _, h | .let_ _ _, _, h | .choice _ _, _, h | .failed, _, h | .zero, _, h
  | .one, _, h | .fst _, _, h | .snd _, _, h | .caseBit _ _ _, _, h | .caseNat _ _ _, _, h
  | .free, _, h | .eq _ _, _, h | .guard _ _, _, h | .recNat _ _ _, _, h => by cases h

/-- The check is sound: it accepts only terms the rule applies to. -/
theorem absCheck_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} :
    ∀ {e : Tm Γ a}, absCheck ρ e = true → AbsRule ρ e
  | .guard _ e, h => guardCheck_sound e h
  | .var _, h | .let_ _ _, h | .choice _ _, h | .failed, h | .zero, h | .one, h | .pair _ _, h
  | .fst _, h | .snd _, h | .caseBit _ _ _, h | .nzero, h | .succ _, h | .caseNat _ _ _, h
  | .free, h | .eq _ _, h | .atom _ _ _, h | .recNat _ _ _, h | .checked _ _ _, h => by cases h

/-! ## The rules by name (G4, C6) -/

/-- **The rules of absence, by name** (C6 of doc/TASK-G4.md): an absence is reported as strong
negative evidence only together with the rule that licensed it. -/
inductive AbsName where
  /-- `AbsRule.guardAtom`: a false atom on number variables. -/
  | guardAtom
  /-- `AbsRule.guardProjAtom`: a false atom on the first field of a pair. -/
  | guardProjAtom
  deriving DecidableEq, Repr

/-- **The checker of the rules** (G4): the name of the rule that applies to the term's head in `ρ`,
if one does. -/
def absRule? {Γ : Ctx} {a : Ty} (ρ : Env Γ) : Tm Γ a → Option AbsName
  | .guard (.atom rel ts k) _ => if atomFalse ρ rel ts k then some .guardAtom else none
  | .guard (.let_ (.fst (.var x)) (.atom rel ts k)) _ =>
    if atomFalse (.cons (fstVal (ρ.get x)) ρ) rel ts k then some .guardProjAtom else none
  | _ => none


/-! ## The rules indexed by name (step R1.1, P1 of doc/TASK-R1.md)

`AbsRule`'s conclusion does not mention a name: a checker with its two labels exchanged satisfies
`absRule?_sound` word for word. `AbsRuleN n ρ e` is the rule *named* `n`; the checker's theorem is
indexed (`absRule?_soundN`), and `AbsRule` is obtained by forgetting the index. A name is printed
as certified only from a proof of the indexed relation. -/

/-- **The absence rule named `n`** in the environment `ρ` (R1.1): one constructor per name, with
`AbsRule`'s premises. -/
inductive AbsRuleN : AbsName → {Γ : Ctx} → {a : Ty} → Env Γ → Tm Γ a → Prop where
  | guardAtom {Γ : Ctx} {a : Ty} {ρ : Env Γ} {rel : Cleap.Source.Rel}
      {ts : List (Int × Cleap.Source.Var Γ .nat)} {k : Int} {e : Tm Γ a} :
      (∀ s, linVal ρ ts = some s → rel.test (s + k) = false) →
      AbsRuleN .guardAtom ρ (.guard (.atom rel ts k) e)
  | guardProjAtom {Γ : Ctx} {a b c : Ty} {ρ : Env Γ} {rel : Cleap.Source.Rel}
      {x : Cleap.Source.Var Γ (.pair b c)} {ts : List (Int × Cleap.Source.Var (b :: Γ) .nat)}
      {k : Int} {e : Tm Γ a} :
      (∀ s, linVal (.cons (fstVal (ρ.get x)) ρ) ts = some s → rel.test (s + k) = false) →
      AbsRuleN .guardProjAtom ρ (.guard (.let_ (.fst (.var x)) (.atom rel ts k)) e)

/-- **Forgetting the name** (A1). -/
theorem AbsRuleN.forget {n : AbsName} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}
    (h : AbsRuleN n ρ e) : AbsRule ρ e := by
  cases h with
  | guardAtom hf => exact .guardAtom hf
  | guardProjAtom hf => exact .guardProjAtom hf

/-- The rule named `n` excludes every total value. -/
theorem AbsRuleN.excl {n : AbsName} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}
    (h : AbsRuleN n ρ e) {v : Val a} (hv : Total v) : ¬ Derives ρ e v :=
  h.forget.excl hv

/-- **The checker is sound, by name** (A1): the rule it names applies, under that name. -/
theorem absRule?_soundN {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {n : AbsName}
    (h : absRule? ρ e = some n) : AbsRuleN n ρ e := by
  unfold absRule? at h
  split at h
  · split at h
    · cases h; exact .guardAtom (atomFalse_spec (by assumption))
    · cases h
  · split at h
    · cases h; exact .guardProjAtom (atomFalse_spec (by assumption))
    · cases h
  · cases h

/-- The converse of `atomFalse_spec`. -/
theorem atomFalse_of {Γ : Ctx} {ρ : Env Γ} {rel : Cleap.Source.Rel}
    {ts : List (Int × Cleap.Source.Var Γ .nat)} {k : Int}
    (h : ∀ s, linVal ρ ts = some s → rel.test (s + k) = false) : atomFalse ρ rel ts k = true := by
  unfold atomFalse
  cases hs : linVal ρ ts with
  | none => rfl
  | some s => show (!rel.test (s + k)) = true; rw [h s hs]; rfl

/-- **The checker is exact** (A4, Fable's ruling 1 item 4): whatever it returns, every rule that
applies is the one it names. So it misses no rule, and names no other. -/
theorem absRule?_exact {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {n : AbsName}
    (h : AbsRuleN n ρ e) : absRule? ρ e = some n := by
  cases h with
  | guardAtom hf => simp only [absRule?, atomFalse_of hf, ite_true]
  | guardProjAtom hf => simp only [absRule?, atomFalse_of hf, ite_true]

/-- At most one rule applies at an input (the two rules' terms have different shapes). -/
theorem AbsRuleN.unique {n m : AbsName} {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a}
    (hn : AbsRuleN n ρ e) (hm : AbsRuleN m ρ e) : n = m := by
  have := (absRule?_exact hn).symm.trans (absRule?_exact hm)
  cases this; rfl

/-- **The checker is sound**: a named rule applies (since step R1, by forgetting the name). -/
theorem absRule?_sound {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {n : AbsName}
    (h : absRule? ρ e = some n) : AbsRule ρ e :=
  (absRule?_soundN h).forget

/-- A passing checker excludes every total value at `ρ`. -/
theorem absRule?_excl {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {n : AbsName}
    (h : absRule? ρ e = some n) {v : Val a} (hv : Total v) : ¬ Derives ρ e v :=
  (absRule?_sound h).excl hv

/-! ## The absence specification of a query (N7) -/

/-- The specification of the source graph of a query (as NEG3's `sf`): its rules complete on the
total values. -/
noncomputable def srcSpec (A : Valuation → Prop) (body : Tm [.nat] .nat) (p : List Nat) :
    Spec (Val .nat) :=
  Spec.ofComplete A (Cleap.Bridge.Graph.query body p) Total

/-- The environment of the public input at `ρ`. -/
def envAt (p : List Nat) (ρ : Valuation) : Env [.nat] := .cons (gval (ρ (.prog p))) .nil

/-- The rule at the public root's value: the declared negative evidence of absence. -/
def absNeg (body : Tm [.nat] .nat) (p : List Nat) (ρ : Valuation) : Prop :=
  AbsRule (envAt p ρ) body

theorem absNeg_invariant (body : Tm [.nat] .nat) (p : List Nat) : (iface p).Invariant (absNeg body p) :=
  fun _ τ hag h => show AbsRule (.cons (gval (τ (.prog p))) .nil) body from
    (hag _ (mem_iface_prog p)) ▸ h

/-- The rule excludes every observation of the source graph at `ρ`. -/
theorem absNeg_excl (A : Valuation → Prop) (body : Tm [.nat] .nat) (p : List Nat) (ρ : Valuation)
    (h : absNeg body p ρ) : ¬ ∃ v, (srcSpec A body p).obs v ∧ (srcSpec A body p).graph ρ v :=
  fun ⟨_, hv, _, hd⟩ => h.excl hv hd

/-- **The absence specification** of a query (N7, N8): `Spec.noResult` of the source graph's
specification, whose only declared negative evidence is the rule. -/
noncomputable def absSpec (A : Valuation → Prop) (body : Tm [.nat] .nat) (p : List Nat) : Spec Unit :=
  (srcSpec A body p).noResult (absNeg body p) (absNeg_invariant body p) (absNeg_excl A body p)

/-- **The absence request's run**: the rule itself, as the one residual. -/
noncomputable def absRun (A : Valuation → Prop) (body : Tm [.nat] .nat) (p : List Nat) :
    Run (absSpec A body p) false :=
  Run.ofEvidence _ trivial

theorem absRun_sound (A : Valuation → Prop) (body : Tm [.nat] .nat) (p : List Nat) :
    NegSound (absRun A body p) :=
  negSound_ofEvidence _ _

theorem absRun_covers (A : Valuation → Prop) (body : Tm [.nat] .nat) (p : List Nat) :
    NegCoversRules (absRun A body p) :=
  coversRules_ofEvidence _ _

/-- The absence run answers at every public valuation where the check passes at the root's value. -/
theorem absRun_answers {A : Valuation → Prop} {body : Tm [.nat] .nat} {p : List Nat}
    {ρ : Valuation} (hρ : Public A (iface p) ρ) (h : absCheck (envAt p ρ) body = true) :
    (absRun A body p).rel () ρ :=
  absRun_covers A body p () trivial ρ hρ (absCheck_sound h)

/-- **Absence from the rule** (N7): where the check passes, every observation of the source graph
is excluded, through the absence request's sound answer. -/
theorem absent_of_check {A : Valuation → Prop} {body : Tm [.nat] .nat} {p : List Nat}
    {ρ : Valuation} (hρ : Public A (iface p) ρ) (h : absCheck (envAt p ρ) body = true) :
    Absent (srcSpec A body p) ρ :=
  absent_of_answer (absRun_sound A body p) (absRun_answers hρ h)

/-- **At an input numeral**: a passing check at `x` excludes every value of the user's graph. -/
theorem absent_numGraph {body : Tm [.nat] .nat} {x : Nat}
    (h : absCheck (.cons (Val.ofNat x) .nil) body = true) (v : Val .nat) : ¬ numGraph body x v :=
  fun ⟨hv, hd⟩ => (absCheck_sound h).excl hv hd

/-- info: 'Cleap.Bridge.NEG4Absence.absent_of_check' does not depend on any axioms -/
#guard_msgs in #print axioms absent_of_check

end Cleap.Bridge.NEG4Absence
