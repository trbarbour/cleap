import Cleap.Bridge.PairRoute

/-!
# Cleap.Bridge.PairGenRules: generic lemmas for the generated pairing (step V4)

doc/TASK-V4.md; Fable's architecture ruling for V4. The generator (`Cleap.Meta.PairGen`) builds
completeness (`CmpF`) and soundness (`Snd`) proofs from the rules of `PairComplete*`,
`PairSound`, `PairLetF`, `PairRec` and `S5Guard`, with explicit families. It needs a few generic
lemmas beside them, none of which changes a rule:

* `CmpF.of_eq`: transport of completeness along a pointwise equal family (the generated target is
  proved equal to the predicted family `q.T` pointwise, so no function extensionality).
* `recG_mono_all`, `recL_mono_all`: the reference recursion is jointly monotone in its fuel,
  scrutinee, zero branch and step. This replaces the per-recursion lemmas `addR_mono₂` and
  `addR_refines` (H4: no hand lemma per recursion).
* `Supp.choice2`: the support of a binary choice.
* `CmpF.letC`: a `let` whose bound term has one target at every fuel, with its support premise
  under `SuppEnv R τ →` (so a bound variable's support comes from the environment).
-/

namespace Cleap.Bridge

namespace PairGenRules

open Cleap.Source (Val Total Tm Derives Env Var Ctx Obs Le)
open KicsLean (Valuation Coherent GTerm ID)
open KicsLean.N.L (Approx)
open Cleap.Tests.AtomSurface (val)
open PVal PairSound PairComplete PairCompleteF PairRec PairRecGen PairLetF

variable {Γ : Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}

/-! ## Transport along a pointwise equality -/

/-- Completeness at a family pointwise equal to one already proved. -/
theorem CmpF.of_eq {e : Tm Γ .nat} {T T' : Nat → KicsLean.N.L} (h : ∀ n, T n = T' n)
    (hc : CmpF S R τ e T') : CmpF S R τ e T := by
  intro hτ r ρ v hr hρ hd
  obtain ⟨n, r', hr', ha, hle⟩ := hc hτ r ρ v hr hρ hd
  exact ⟨n, r', hr', ha, by rw [h n]; exact hle⟩

/-- Soundness at a term equal to one already proved. -/
theorem Snd.of_eq {σ : Valuation} {ρ : Env Γ} {e : Tm Γ .nat} {t t' : KicsLean.N.L} (h : t = t')
    (hs : Snd σ ρ e t') : Snd σ ρ e t := h ▸ hs

/-! ## The lifted maps the normal form uses -/

open Cleap.Tests (N) in
/-- `toRef` through a guard at every fuel (`Cleap.Tests.Milestone.toRef_hom`), as a constant for
the generator's simp set. -/
theorem toRef_ensureL (n : Nat) (b : KicsLean.Bool.L) (x : N.L) :
    (KicsLean.ensure.L n b x).toRef = KicsLean.ensure.L n b x.toRef :=
  Cleap.Tests.Milestone.toRef_hom.ensure_L n b x

open Cleap.Tests (N) in
/-- `toRef` through the number constructors, for the generator's simp set: a constructor applied
to a case-bound variable (`N.L.ofRef p`) reaches the reference form. -/
theorem toRef_succ (x : N.L) : (N.L.succ x).toRef = KicsLean.N.L.succ x.toRef := rfl

open Cleap.Tests (N) in
theorem toRef_zero : (N.L.zero).toRef = KicsLean.N.L.zero := rfl

/-! ## Joint monotonicity of the reference recursion -/

/-- One level of the reference recursion, monotone in its continuation, zero branch, step and
scrutinee at once. -/
theorem recG_mono_all {k k' : KicsLean.N.L → KicsLean.N.L} {z z' : KicsLean.N.L}
    {st st' : KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hk : ∀ {y y'}, Approx y y' → Approx (k y) (k' y')) (hz : Approx z z')
    (hst : ∀ {p p' q q'}, Approx p p' → Approx q q' → Approx (st p q) (st' p' q')) :
    ∀ {x x' : KicsLean.N.L}, Approx x x' → Approx (recG k z st x) (recG k' z' st' x')
  | _, _, .cut _ => .cut _
  | _, _, .zero => hz
  | _, _, .succ h => hst h (recG_mono_all hk hz hst h)
  | _, _, .choice h => .choice fun j => recG_mono_all hk hz hst (h j)
  | _, _, .fail => .fail
  | _, _, .hole _ => narrow_approx fun _ => hk (Approx.refl _)
  | _, _, .guard h => .guard (recG_mono_all hk hz hst h)

/-- **The reference recursion is jointly monotone** in its fuel, scrutinee, zero family and step:
the generic form of `addR_mono₂` and `addR_refines`. -/
theorem recL_mono_all {tz tz' : Nat → KicsLean.N.L}
    {st st' : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hz : ∀ {a b : Nat}, a ≤ b → Approx (tz a) (tz' b))
    (hst : ∀ {a b : Nat} {p p' q q' : KicsLean.N.L}, a ≤ b → Approx p p' → Approx q q' →
      Approx (st a p q) (st' b p' q')) :
    ∀ {n m : Nat}, n ≤ m → ∀ {x y : KicsLean.N.L}, Approx x y →
      Approx (recL tz st n x) (recL tz' st' m y)
  | 0, 0, h, _, _, hxy =>
    recG_mono_all (fun _ => .cut _) (hz h) (fun hp hq => hst h hp hq) hxy
  | 0, _ + 1, h, _, _, hxy =>
    recG_mono_all (fun _ => .cut _) (hz h) (fun hp hq => hst h hp hq) hxy
  | _ + 1, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h, _, _, hxy =>
    recG_mono_all (fun hy => recL_mono_all hz hst (Nat.le_of_succ_le_succ h) hy) (hz h)
      (fun hp hq => hst h hp hq) hxy

/-! ## Supports -/

/-- The support of a binary choice. -/
theorem Supp.choice2 {c : ID} {a b : Unit → KicsLean.N.L} (hc : rootOf c ∈ R)
    (ha : Supp R (a ())) (hb : Supp R (b ())) : Supp R (Cleap.choice2 c a b) :=
  .choice hc fun
    | 0 => ha
    | 1 => hb
    | _ + 2 => .fail

/-! ## A guard over an atom: support and monotonicity at every fuel -/

section Guard
open KicsLean (ID)
open PairComplete

variable {R : List (List Nat)}

/-- A hole-free Boolean term reads only the roots in `R`. -/
inductive BSupp (R : List (List Nat)) : KicsLean.Bool.L → Prop
  | false : BSupp R .false
  | true : BSupp R .true
  | choice {i : ID} {ars : List Nat} {alts : Nat → KicsLean.Bool.L} :
      rootOf i ∈ R → (∀ k, BSupp R (alts k)) → BSupp R (.choice i ars alts)
  | fail : BSupp R .fail
  | guard {g : ID} {c : KicsLean.Constraint} {b : KicsLean.Bool.L} :
      csupp R c → BSupp R b → BSupp R (.guard g c b)
  | cut : BSupp R .cut

inductive OpsSupp (R : List (List Nat)) : List (Int × KicsLean.N.L) → Prop
  | nil : OpsSupp R []
  | cons {c : Int} {a : KicsLean.N.L} {ops : List (Int × KicsLean.N.L)} :
      Supp R a → OpsSupp R ops → OpsSupp R ((c, a) :: ops)

theorem tsupp_snoc : ∀ {ts : List (ID × Int)} {i : ID} {c : Int}, tsupp R ts → rootOf i ∈ R →
    tsupp R (ts ++ [(i, c)])
  | [], _, _, _, hi => ⟨hi, trivial⟩
  | (_, _) :: _, _, _, ⟨h1, h2⟩, hi => ⟨h1, tsupp_snoc h2 hi⟩

theorem BSupp.linK (c : Int) {a : KicsLean.N.L} (ha : Supp R a) :
    ∀ (ts : List (ID × Int)) (k0 : Int) {k : KicsLean.LinK}, tsupp R ts →
      (∀ ts' k0', tsupp R ts' → BSupp R (k ts' k0')) → BSupp R (KicsLean.N.L.linK c a ts k0 k) := by
  induction ha with
  | zero => intro _ _ _ ht hk; exact hk _ _ ht
  | succ _ ih => intro _ _ _ ht hk; exact ih _ _ ht hk
  | choice hi _ ih => intro _ _ _ ht hk; exact .choice hi fun q => ih q _ _ ht hk
  | fail => intro _ _ _ _ _; exact .fail
  | hole hi => intro _ _ _ ht hk; exact hk _ _ (tsupp_snoc ht hi)
  | guard hc _ ih => intro _ _ _ ht hk; exact .guard hc (ih _ _ ht hk)
  | cut => intro _ _ _ _ _; exact .cut

theorem BSupp.linAtom (s : KicsLean.Supply) (rel : KicsLean.LinRel)
    {ops : List (Int × KicsLean.N.L)} (h : OpsSupp R ops) (k : Int) :
    BSupp R (KicsLean.linAtom s rel ops k) := by
  have : ∀ {ops : List (Int × KicsLean.N.L)}, OpsSupp R ops → ∀ ts k0 {kk : KicsLean.LinK},
      tsupp R ts → (∀ ts' k0', tsupp R ts' → BSupp R (kk ts' k0')) →
      BSupp R (KicsLean.linOps ops ts k0 kk) := by
    intro ops h
    induction h with
    | nil => intro _ _ _ ht hk; exact hk _ _ ht
    | cons ha _ ih => intro _ _ _ ht hk; exact BSupp.linK _ ha _ _ ht fun _ _ ht' => ih _ _ ht' hk
  exact this h [] k trivial fun _ _ ht => .guard ht .true

theorem Supp.ensureG {b : KicsLean.Bool.L} {x : KicsLean.N.L} {k : KicsLean.Bool.L → KicsLean.N.L}
    (hb : BSupp R b) (hx : Supp R x) : Supp R (KicsLean.ensure.G x k b) := by
  induction hb with
  | false => exact .fail
  | true => exact hx
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | guard hc _ ih => exact .guard hc ih
  | cut => exact .cut

/-- The support of a guarded term, at every fuel. -/
theorem Supp.ensureL (n : Nat) {b : KicsLean.Bool.L} {x : KicsLean.N.L}
    (hb : BSupp R b) (hx : Supp R x) : Supp R (KicsLean.ensure.L n b x) := by
  cases n <;> exact Supp.ensureG hb hx

theorem Supp.ensureL_linAtom (n : Nat) (s : KicsLean.Supply) (rel : KicsLean.LinRel)
    {ops : List (Int × KicsLean.N.L)} (k : Int) {x : KicsLean.N.L}
    (hops : OpsSupp R ops) (hx : Supp R x) :
    Supp R (KicsLean.ensure.L n (KicsLean.linAtom s rel ops k) x) :=
  Supp.ensureL n (BSupp.linAtom s rel hops k) hx



theorem ensureL_linAtom_mono {n m : Nat} (h : n ≤ m) (s : KicsLean.Supply) (rel : KicsLean.LinRel)
    {ops ops' : List (Int × KicsLean.N.L)} (k : Int) {x x' : KicsLean.N.L}
    (hops : KicsLean.OpsLe ops ops') (hx : KicsLean.N.L.Approx x x') :
    KicsLean.N.L.Approx (KicsLean.ensure.L n (KicsLean.linAtom s rel ops k) x)
      (KicsLean.ensure.L m (KicsLean.linAtom s rel ops' k) x') :=
  KicsLean.ensure_mono h (KicsLean.linAtom_mono s rel hops k) hx

end Guard

/-! ## A `let` whose bound term has one target -/

/-- **A `let` over a bound term with one target at every fuel**, its support read under the
environment's support. `CmpF.letF` at a constant family. -/
theorem CmpF.letC (X : List (List Nat)) {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat}
    {t₁ : KicsLean.N.L} {T : Nat → KicsLean.N.L} (h₁ : CmpF S R τ e₁ fun _ => t₁)
    (hs : SuppEnv R τ → Supp (X ++ R) t₁) (h₂ : CmpF S (X ++ R) (.cons t₁ τ) e₂ T) :
    CmpF S R τ (.let_ e₁ e₂) T :=
  CmpF.letF (A := fun _ => t₁) (B := fun j _ => T j) X h₁ (fun h _ => hs h) (fun _ => h₂)
    (LetCmp.const t₁ T)

/-- **A `let` at one fuel**, its support read under the environment's support: `Cmp.let_` with
the premise the definition of `Cmp` makes available. A bound term over a case-bound variable
(`let y := N.succ p`) is supported only through the environment. -/
theorem Cmp.letC (X : List (List Nat)) {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat}
    {t₁ t₂ : KicsLean.N.L} (h₁ : Cmp S R τ e₁ t₁) (hs : SuppEnv R τ → Supp (X ++ R) t₁)
    (h₂ : Cmp S (X ++ R) (.cons t₁ τ) e₂ t₂) : Cmp S R τ (.let_ e₁ e₂) t₂ := by
  intro hτ
  exact Cmp.let_ X h₁ (hs hτ) h₂ hτ

/-- **A case at one fuel**, its scrutinee's support read under the environment's support:
`Cmp.case` with the premise the definition of `Cmp` makes available. A nested case on an outer
case's predecessor (`match p with …`) is supported only through the environment. -/
theorem Cmp.caseC (X : List (List Nat)) {s z : Tm Γ .nat} {f : Tm (.nat :: Γ) .nat} {n : Nat}
    {ts tz : KicsLean.N.L} {tf : KicsLean.N.L → KicsLean.N.L} (hs : Cmp S R τ s ts)
    (hts : SuppEnv R τ → Supp (X ++ R) ts) (hz : Cmp S (X ++ R) τ z tz)
    (hf : ∀ p, Cmp S (X ++ R) (.cons p τ) f (tf p)) :
    Cmp S R τ (.caseNat s z f) (PVal.caseL (n + 1) tz tf ts) := by
  intro hτ
  exact Cmp.case X hs (hts hτ) hz hf hτ

/-- **A `let` whose body does not demand its variable, at one fuel** (`CmpF.letDrop` at one
fuel): the bound term imposes nothing. -/
theorem Cmp.letDrop {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat} {t₂ : KicsLean.N.L}
    (hd : Demandless e₂) (h₂ : Cmp S R (.cons .cut τ) e₂ t₂) : Cmp S R τ (.let_ e₁ e₂) t₂ := by
  intro hτ r ρ v hr hρ h
  obtain ⟨u, -, hv⟩ := Derives.let_iff.mp h
  exact h₂ ⟨.cut, hτ⟩ r _ v hr (Env.Le.cons .bot hρ) (hd ρ u v hv)

/-! ## A generated recursion with parameters is the reference recursion

`IsRecG`/`IsRecL` (`PairRecGen`) state a generated recursion's equations for a continuation that
ignores its parameter, so a recursion whose continuation passes a parameter needs a congruence
lemma per function (`addG_congr`). Here the parameter is part of the statement: the continuation
receives it (`k b` at a hole), and the recursive call passes it unchanged. Every field of a
generated function is then `rfl`, and `IsRecP.toRef` gives its reference form with no lemma per
function. A function whose recursive call changes the parameter has no `IsRecLP` proof. -/

open Cleap.Tests (N) in
/-- The defining equations of one level of a generated recursion with a parameter of type `P`,
on its scrutinee. -/
structure IsRecP {P : Type} (G : (P → N.L → N.L) → Nat → P → N.L → N.L) (z : Nat → P → N.L)
    (st : Nat → P → N.L → N.L → N.L) : Prop where
  zero : ∀ k n b, G k n b .zero = z n b
  succ : ∀ k n b x, G k n b (.succ x) = st n b x (G k n b x)
  choice : ∀ k n b i ars alts,
    G k n b (.choice i ars alts) = KicsLean.NonDet.choice i ars fun j => G k n b (alts j)
  fail : ∀ k n b, G k n b .fail = KicsLean.NonDet.fail
  hole : ∀ k n b i, G k n b (.hole i) = N.L.narrow i (k b)
  guard : ∀ k n b g c x, G k n b (.guard g c x) = KicsLean.NonDet.guard g c (G k n b x)
  cut : ∀ k n b, G k n b .cut = KicsLean.NonDet.cut

open Cleap.Tests (N) in
/-- The fuel levels of a generated recursion with a parameter: the recursive call passes it. -/
structure IsRecLP {P : Type} (L : Nat → P → N.L → N.L) (G : (P → N.L → N.L) → Nat → P → N.L → N.L) :
    Prop where
  zero : ∀ b x, L 0 b x = G (fun _ _ => KicsLean.NonDet.cut) 0 b x
  succ : ∀ n b x, L (n + 1) b x = G (fun p t => L n p t) (n + 1) b x

open Cleap.Tests (N) in
theorem IsRecP.toRefG {P : Type} {G : (P → N.L → N.L) → Nat → P → N.L → N.L} {z : Nat → P → N.L}
    {st : Nat → P → N.L → N.L → N.L} (hG : IsRecP G z st) {z' : Nat → P → KicsLean.N.L}
    {st' : Nat → P → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hz : ∀ n b, (z n b).toRef = z' n b)
    (hst : ∀ n b p q, (st n b p q).toRef = st' n b p.toRef q.toRef)
    (k : P → N.L → N.L) (k' : KicsLean.N.L → KicsLean.N.L) (n : Nat) (b : P)
    (hk : ∀ t, (k b t).toRef = k' t.toRef) :
    ∀ x : N.L, (G k n b x).toRef = recG k' (z' n b) (st' n b) x.toRef
  | .zero => by rw [hG.zero]; exact hz n b
  | .succ p => by
    rw [hG.succ, hst, IsRecP.toRefG hG hz hst k k' n b hk p]; rfl
  | .choice i ars alts => by
    rw [hG.choice, Cleap.Tests.Milestone.toRef_hom.choice]
    show KicsLean.NonDet.choice i ars _ = KicsLean.NonDet.choice i ars _
    congr 1; funext j; exact IsRecP.toRefG hG hz hst k k' n b hk (alts j)
  | .fail => by rw [hG.fail]; exact Cleap.Tests.Milestone.toRef_hom.fail
  | .hole i => by
    rw [hG.hole]
    show (N.L.narrow i (k b)).toRef = KicsLean.N.L.narrow i k'
    unfold N.L.narrow KicsLean.N.L.narrow
    rw [Cleap.Tests.Milestone.toRef_hom.choice]
    congr 1; funext q
    rcases q with _ | _ | q
    · exact hk _
    · exact hk _
    · exact Cleap.Tests.Milestone.toRef_hom.fail
  | .guard g c x => by
    rw [hG.guard, Cleap.Tests.Milestone.toRef_hom.guard, IsRecP.toRefG hG hz hst k k' n b hk x]; rfl
  | .cut => by rw [hG.cut]; exact Cleap.Tests.Milestone.toRef_hom.cut

open Cleap.Tests (N) in
/-- **A generated recursion with a parameter is the reference recursion** through `toRef`. -/
theorem IsRecP.toRef {P : Type} {L : Nat → P → N.L → N.L}
    {G : (P → N.L → N.L) → Nat → P → N.L → N.L} {z : Nat → P → N.L}
    {st : Nat → P → N.L → N.L → N.L} (hL : IsRecLP L G) (hG : IsRecP G z st)
    {z' : Nat → P → KicsLean.N.L} {st' : Nat → P → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hz : ∀ n b, (z n b).toRef = z' n b)
    (hst : ∀ n b p q, (st n b p q).toRef = st' n b p.toRef q.toRef) :
    ∀ (n : Nat) (b : P) (x : N.L),
      (L n b x).toRef = recL (fun n => z' n b) (fun n => st' n b) n x.toRef
  | 0, b, x => by
    rw [hL.zero]
    exact hG.toRefG hz hst _ _ 0 b (fun _ => Cleap.Tests.Milestone.toRef_hom.cut) x
  | n + 1, b, x => by
    rw [hL.succ]
    exact hG.toRefG hz hst _ _ (n + 1) b (fun t => IsRecP.toRef hL hG hz hst n b t) x

/-! ## Source soundness of a run from the generated soundness -/

open Cleap.Tests (N) in
open KicsLean (Instance roundI) in
/-- **Source soundness of every round.** For a number query whose runs are `Snd`-related to `e`
under every coherent valuation (the generated `q.snd`), with generated goodness and typing: every
candidate of every round, at every fee slice and schedule, that holds under a coherent `σ` with
an instance `w`, has `w = ofVal m` for an observation `m` of `e`. No table. -/
theorem sound_of_snd {S : KicsLean.TypingCtx} {e : Tm [] .nat} (P : KicsLean.Refining N.L)
    (hs : ∀ n σ, Coherent σ → Snd σ .nil e (P.run n KicsLean.Supply.root).toRef)
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n KicsLean.Supply.root))
    (ht : ∀ n, KicsLean.TermTyping.Typed S (P.run n KicsLean.Supply.root))
    (slice : Nat) (sch : KicsLean.ISchedule) (j : Nat) {σ : Valuation} (hσ : Coherent σ)
    {c : KicsLean.Candidate N.L} (hc : c ∈ (roundI S slice sch P.run j).candidates)
    (hH : c.answer.branch.Holds S σ) {w : N} (hI : Instance σ c.answer.value w) :
    ∃ m, Obs e (Val.ofNat m) ∧ w = N.L.ofVal m := by
  have hsr := KicsLean.searchP_sound (β := N) _ (hG _) (ht _) hc hH hI
  change (KicsLean.BranchTerm.semA σ (P.run _ KicsLean.Supply.root).toRef).map _ = _ at hsr
  obtain ⟨w', hw, he⟩ := KicsLean.Transport.Sem.map_eq_value hsr
  have hp := (PVal.pval_iff σ _ w').mp hw
  have hd := hs (sch.stage j).fuel σ hσ
  unfold Snd at hd
  rw [hp] at hd
  exact ⟨w', ⟨Total.ofNat w', hd⟩, by rw [← he]; rfl⟩

/-! ## Pins -/

/-- info: 'Cleap.Bridge.PairGenRules.recL_mono_all' does not depend on any axioms -/
#guard_msgs in #print axioms recL_mono_all

/-- info: 'Cleap.Bridge.PairGenRules.Supp.ensureL_linAtom' does not depend on any axioms -/
#guard_msgs in #print axioms Supp.ensureL_linAtom

/-- info: 'Cleap.Bridge.PairGenRules.ensureL_linAtom_mono' does not depend on any axioms -/
#guard_msgs in #print axioms ensureL_linAtom_mono

/-- info: 'Cleap.Bridge.PairGenRules.sound_of_snd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sound_of_snd

/-- info: 'Cleap.Bridge.PairGenRules.IsRecP.toRef' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms IsRecP.toRef

/-- `add`, with no lemma of its own: every field is `rfl`. -/
example (n : Nat) (a b : Cleap.Tests.N.L) :
    (Cleap.Tests.Constraints.add.L n a b).toRef =
      recL (fun _ => b.toRef) (fun _ _ q => .succ q) n a.toRef :=
  IsRecP.toRef (L := fun n b x => Cleap.Tests.Constraints.add.L n x b)
    (G := Cleap.Tests.Constraints.add.G) (z := fun _ b => b) (st := fun _ _ _ r => .succ r)
    (z' := fun _ b => b.toRef) (st' := fun _ _ _ q => .succ q) ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) n b a

end PairGenRules

end Cleap.Bridge
