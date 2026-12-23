import Cleap.Bridge.StableIdentity
import Cleap.Bridge.RecSupply
import Cleap.Bridge.ReachSupp

/-!
# Cleap.Bridge.AllocRec: one allocating recursion, paired by hand (step V8.4, with L4 of V8.3)

doc/TASK-V8.md L4, L5, L6. A recursion whose step allocates is lifted with a supply. The generator
lifts `addC` (`Cleap/Bridge/V7Tests.lean`: `addC (x + 1) y = (addC x y + 1) <|> 0`) so that the
step at supply `s` draws its choice ID from `site 1 s` and passes `site 0 s` to the recursive call,
and a narrowed hole continues at the same supply (`#print addC.G`). This module writes that
reference form by hand, over `KicsLean.N.L`:

* `recGS`/`recLS`: `recG`/`recL` of `Cleap.Bridge.PairRec` with a supply. The ID of a site is its
  supply position, which is the site's **dynamic path** (H5): the depth of the recursion, not the
  fuel. Fuel only decides how far a hole is narrowed.
* **Regions** (H4, H6): a supply `s` owns the paths that end in `s` (`s <:+ c`). The step at `s`
  owns `1 :: s`'s region, the recursive call `0 :: s`'s: disjoint (`suffix_disjoint`). Inherited
  roots lie outside the recursion's region (`Fresh s₀ R`).
* **The recursion rule, `CmpF.recNatS`** (L5's "recNat companion"): the support premise is indexed
  by fuel **and supply** (`W n s`, inside `s`'s region), for a class of scrutinee terms `P`
  closed under selection; the step is complete for **every protected set that leaves its own
  region fresh**. The proof is `iter_cmp`'s, reordered as H1: the recursive result at `n₁` is
  protected (its finite support `W n₁ (0 :: s)`) while the step is built, the selection is moved
  at the scrutinee's own support, and only then is the fuel raised.
* **Step V12.3, V12.4** (doc/TASK-V12.md A3, A4): the iteration is proved once over a support
  notion (`iterS_cmpG`, its step consumer `stepS_cmpG`, `CmpFG.recNatS`), with a read set indexed
  by the term too. `CmpFR.recNatS` is its instance on reachable support; `iterS_cmp` and
  `CmpF.recNatS`, with step V8's statements, are its instance on full support.
* `Snd.recNatS`: soundness, per fuel, as `Snd.recNat`.

The instance, `addC x x` over an unknown:

* `allocs n s`: the finite read set at fuel `n` (H4), `1 :: s`, `1 :: 0 :: s`, … (`n` sites).
* **L6, `allocT_not_uniform`**: no finite list supports the family at every fuel.
* **L4, `allocT_stable`**: the family refines, so old sites keep their IDs, arities and meaning;
  every exposed site is typed by the context (`allocT_exposes_typed`).
* **L5, `allocHazV8_paired`**: `let x := free; match addC x x with | 0 => 0 | p + 1 => p`, the
  surface `allocHaz` that `#logic_pairing` refuses, paired with its hand-written lift: `CmpF` by
  L2 (`CmpF.caseRecX`) over `CmpF.recNatS`, `Snd` per fuel.
-/

namespace Cleap.Bridge

namespace AllocRec

open Cleap.Source (Val Total Tm Derives Env Var Ctx Le Iter)
open KicsLean (Valuation Coherent ID GTerm choose Supply)
open KicsLean.N.L (Approx)
open Cleap.Std (val)
open PVal PairSound PairComplete PairCompleteF PairLetF PairRec CaseRec
open StableIdentity (Exposes)
open ReachSupp (SuppNotion SuppEnvG CmpG CmpFG CmpR CmpFR SuppR SuppEnvR sel_moveR pval_agreeR
  envOf_agreeG suppEnvG_full cmpG_full cmpFG_full)

/-! ## Monotonicity in fuel -/

/-- One level is monotone in its continuation, zero branch and step, at every supply. -/
theorem recGS_mono {k k' : Supply → KicsLean.N.L → KicsLean.N.L} {z z' : KicsLean.N.L}
    {st st' : Supply → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hk : ∀ s y, Approx (k s y) (k' s y)) (hz : Approx z z')
    (hst : ∀ s p {q q'}, Approx q q' → Approx (st s p q) (st' s p q')) :
    ∀ s x, Approx (recGS k z st s x) (recGS k' z' st' s x)
  | _, .zero => hz
  | s, .succ p => hst s p (recGS_mono hk hz hst (0 :: s) p)
  | s, .choice _ _ alts => .choice fun j => recGS_mono hk hz hst s (alts j)
  | _, .fail => .fail
  | s, .hole _ => narrow_approx (hk s)
  | s, .guard _ _ x => .guard (recGS_mono hk hz hst s x)
  | _, .cut => .cut _

/-- The step refines with fuel and is monotone in the recursive result, at every supply. -/
def StepMonoS (st : StepS) : Prop :=
  ∀ {n m : Nat} (s : Supply) (p : KicsLean.N.L) {q q' : KicsLean.N.L}, n ≤ m → Approx q q' →
    Approx (st n s p q) (st m s p q')

section Mono

variable {tz : Nat → KicsLean.N.L} {st : StepS}

theorem recLS_step (hzm : Refines tz) (hfm : StepMonoS st) :
    ∀ n s x, Approx (recLS tz st n s x) (recLS tz st (n + 1) s x)
  | 0, s, x => recGS_mono (fun _ _ => .cut _) (hzm (Nat.zero_le 1))
      (fun s p _ _ h => hfm s p (Nat.zero_le 1) h) s x
  | n + 1, s, x => recGS_mono (fun s y => recLS_step hzm hfm n s y) (hzm (Nat.le_succ _))
      (fun s p _ _ h => hfm s p (Nat.le_succ _) h) s x

/-- **The recursion over a supply refines with fuel**, at every supply: the IDs it exposes are
fixed by the supply, not the fuel. -/
theorem recLS_mono (hzm : Refines tz) (hfm : StepMonoS st) {n m : Nat} (h : n ≤ m) (s : Supply)
    (x : KicsLean.N.L) : Approx (recLS tz st n s x) (recLS tz st m s x) := by
  induction h with
  | refl => exact Approx.refl _
  | step _ ih => exact ih.trans (recLS_step hzm hfm _ s x)

end Mono

/-! ## Selection -/

section Sel

variable {tz : Nat → KicsLean.N.L} {st : StepS}

theorem selS_zero (σ : Valuation) (hzm : Refines tz) (m : Nat) (s : Supply) :
    ∀ {x : KicsLean.N.L}, csel σ x = some none → pval σ (tz m) ⊑ pval σ (recLS tz st (m + 1) s x)
  | .zero, _ => by rw [recLS_zero]; exact pval_mono σ (hzm (Nat.le_succ m))
  | .succ _, h => nomatch h
  | .choice i ars alts, h => by
    rw [csel.eq_3] at h
    rcases hc : choose σ i ars with _ | k
    · rw [hc] at h; cases h
    · rw [hc] at h
      rw [recLS_choice, pval_choice_some σ _ hc]
      exact selS_zero σ hzm m s h
  | .fail, h => nomatch h
  | .hole i, h => by
    rw [recLS_hole, pval_choice_some σ _ (choose_zero (csel_hole_zero h))]
    show _ ⊑ pval σ (recLS tz st m s .zero)
    rw [recLS_zero]; exact Le.refl _
  | .guard g (.bind bs) x, h => by
    rw [csel.eq_6] at h
    rw [recLS_guard, pval.eq_6]
    by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
    · rw [ite_eq_left hc] at h ⊢; exact selS_zero σ hzm m s h
    · rw [ite_eq_right hc] at h; cases h
  | .guard g (.atom a) x, h => by
    rw [csel.eq_7] at h
    rw [recLS_guard, pval.eq_7]
    by_cases hc : a.truth σ = true
    · rw [ite_eq_left hc] at h ⊢; exact selS_zero σ hzm m s h
    · rw [ite_eq_right hc] at h; cases h
  | .cut, h => nomatch h

theorem selS_succ (σ : Valuation) (hzm : Refines tz) (hfm : StepMonoS st) (m : Nat) (s : Supply) :
    ∀ {x p : KicsLean.N.L}, csel σ x = some (some p) →
      pval σ (recLS tz st m s (.succ p)) ⊑ pval σ (recLS tz st (m + 1) s x)
  | .zero, _, h => nomatch h
  | .succ _, _, h => by cases h; exact pval_mono σ (recLS_step hzm hfm m s _)
  | .choice i ars alts, _, h => by
    rw [csel.eq_3] at h
    rcases hc : choose σ i ars with _ | k
    · rw [hc] at h; cases h
    · rw [hc] at h
      rw [recLS_choice, pval_choice_some σ _ hc]
      exact selS_succ σ hzm hfm m s h
  | .fail, _, h => nomatch h
  | .hole i, _, h => by
    obtain ⟨g, hg, rfl⟩ := csel_hole_succ h
    rw [recLS_hole, pval_choice_some σ _ (choose_one hg)]
    exact Le.refl _
  | .guard g (.bind bs) x, _, h => by
    rw [csel.eq_6] at h
    rw [recLS_guard, pval.eq_6]
    by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
    · rw [ite_eq_left hc] at h ⊢; exact selS_succ σ hzm hfm m s h
    · rw [ite_eq_right hc] at h; cases h
  | .guard g (.atom a) x, _, h => by
    rw [csel.eq_7] at h
    rw [recLS_guard, pval.eq_7]
    by_cases hc : a.truth σ = true
    · rw [ite_eq_left hc] at h ⊢; exact selS_succ σ hzm hfm m s h
    · rw [ite_eq_right hc] at h; cases h
  | .cut, _, h => nomatch h

end Sel

/-! ## Soundness -/

variable {Γ : Ctx}

/-- **The iteration over a supply**, as `iter_recL`: every fuel, supply and term. -/
theorem iter_recLS {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {z : Tm Γ .nat}
    {f : Tm (.nat :: .nat :: Γ) .nat} {tz : Nat → KicsLean.N.L} {st : StepS}
    (hz : ∀ n, Snd σ ρ z (tz n))
    (hf : ∀ n s p q, Snd σ (.cons (pval σ q) (.cons (pval σ p) ρ)) f (st n s p q)) :
    ∀ n s x, Iter ρ z f (pval σ x) (pval σ (recLS tz st n s x)) := by
  intro n
  induction n with
  | zero =>
    intro s x
    induction x generalizing s with
    | zero => exact .zero (hz 0)
    | succ p ih => exact .succ (ih (0 :: s)) (hf 0 s p _)
    | choice i ars alts ih =>
      show Iter ρ z f (pval σ (.choice i ars alts)) (pval σ (.choice i ars _))
      rcases h : choose σ i ars with _ | q
      · simp only [pval, h]; exact .bot
      · simp only [pval, h]; exact ih q s
    | fail => exact .bot
    | hole i =>
      change Iter ρ z f (pval σ (.hole i))
        (pval σ (KicsLean.N.L.narrow i (fun _ => (KicsLean.N.L.cut : KicsLean.N.L))))
      rcases pval_narrow hσ i (fun _ => .cut) with h | ⟨-, h⟩ | ⟨-, h⟩ <;> (rw [h]; exact .bot)
    | guard g c x ih =>
      cases c with
      | bind bs =>
        show Iter ρ z f (pval σ (.guard g (.bind bs) x)) (pval σ (.guard g (.bind bs) _))
        simp only [pval]
        by_cases hb : (KicsLean.Constraint.bind bs).holds σ
        · rw [ite_eq_left hb, ite_eq_left hb]; exact ih s
        · rw [ite_eq_right hb, ite_eq_right hb]; exact .bot
      | atom a =>
        show Iter ρ z f (pval σ (.guard g (.atom a) x)) (pval σ (.guard g (.atom a) _))
        simp only [pval]
        by_cases hb : a.truth σ
        · rw [ite_eq_left hb, ite_eq_left hb]; exact ih s
        · rw [ite_eq_right hb, ite_eq_right hb]; exact .bot
    | cut => exact .bot
  | succ n ihn =>
    intro s x
    induction x generalizing s with
    | zero => exact .zero (hz (n + 1))
    | succ p ih => exact .succ (ih (0 :: s)) (hf (n + 1) s p _)
    | choice i ars alts ih =>
      show Iter ρ z f (pval σ (.choice i ars alts)) (pval σ (.choice i ars _))
      rcases h : choose σ i ars with _ | q
      · simp only [pval, h]; exact .bot
      · simp only [pval, h]; exact ih q s
    | fail => exact .bot
    | hole i =>
      change Iter ρ z f (pval σ (.hole i)) (pval σ (KicsLean.N.L.narrow i (recLS tz st n s)))
      rcases pval_narrow hσ i (recLS tz st n s) with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h]; exact .bot
      · rw [h₁, h₂]; exact ihn s .zero
      · rw [h₁, h₂]; exact ihn s (.succ (.hole (.arg 0 i)))
    | guard g c x ih =>
      cases c with
      | bind bs =>
        show Iter ρ z f (pval σ (.guard g (.bind bs) x)) (pval σ (.guard g (.bind bs) _))
        simp only [pval]
        by_cases hb : (KicsLean.Constraint.bind bs).holds σ
        · rw [ite_eq_left hb, ite_eq_left hb]; exact ih s
        · rw [ite_eq_right hb, ite_eq_right hb]; exact .bot
      | atom a =>
        show Iter ρ z f (pval σ (.guard g (.atom a) x)) (pval σ (.guard g (.atom a) _))
        simp only [pval]
        by_cases hb : a.truth σ
        · rw [ite_eq_left hb, ite_eq_left hb]; exact ih s
        · rw [ite_eq_right hb, ite_eq_right hb]; exact .bot
    | cut => exact .bot

/-- **Soundness of an allocating recursion**, at every fuel and supply. -/
theorem Snd.recNatS {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {e z : Tm Γ .nat}
    {f : Tm (.nat :: .nat :: Γ) .nat} {ts : KicsLean.N.L} {tz : Nat → KicsLean.N.L} {st : StepS}
    (n : Nat) (s : Supply) (hs : Snd σ ρ e ts) (hz : ∀ n, Snd σ ρ z (tz n))
    (hf : ∀ n s p q, Snd σ (.cons (pval σ q) (.cons (pval σ p) ρ)) f (st n s p q)) :
    Snd σ ρ (.recNat e z f) (recLS tz st n s ts) :=
  Derives.recNat_iff.mpr ⟨_, hs, iter_recLS hσ hz hf n s ts⟩

/-! ## Completeness: the recursion rule with support indexed by fuel -/

section Complete

variable {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}
  {tz : Nat → KicsLean.N.L} {st : StepS}

/-! ### Over a support notion (step V12.3, V12.4)

doc/TASK-V12.md Z3, Z4, A3, A4. The iteration is proved once, over a support notion `K`
(`ReachSupp.SuppNotion`): the scrutinees, the recursion's read set, the environment and the step's
protected set are supported in the sense of `K`. Its two instances are step V8's rule (`full`,
`iterS_cmp`, `CmpF.recNatS`, derived below with their statements unchanged) and the rule on
reachable support (`reach`, `CmpFR.recNatS`). The step's completeness premise has its support to
the left of an arrow, so neither instance is obtained from the other by converting supports (Z4):
both come from the one proof. The read set is indexed by the term as well as fuel and supply
(`W n s x`, as `ReadSetTerm.wT`), so the class of scrutinees need not be bounded at one fuel. -/

/-- **A3, the consumer of one step.** The recursive result `q` at the recursive call's supply
`0 :: s` is supported by its read set `Wq` (inside `0 :: s`'s region) and the inherited roots;
the step at `s` is complete for every protected set that leaves `1 :: s`'s region fresh. Then
from an assignment under which the step's environment covers the source's, the step covers the
step's value at some fuel, changing no root of `Wq ++ R`. Supports are in the sense of `K`; at
`reach`, this is the step consumer on `SuppR`. -/
theorem stepS_cmpG (K : SuppNotion) {s₀ s : Supply} (hs : s₀ <:+ s) (hR : Fresh s₀ R)
    {p q : KicsLean.N.L} {Wq : List (List Nat)} (hWq : ∀ c ∈ Wq, (0 :: s) <:+ c)
    (hq : K.holds (Wq ++ R) q) (hsp : K.holds R p) (hτ : SuppEnvG K R τ)
    {f : Tm (.nat :: .nat :: Γ) .nat}
    (hf : ∀ Z : List (List Nat), Fresh (1 :: s) (Z ++ R) →
      CmpFG K S (Z ++ R) (.cons q (.cons p τ)) f fun n => st n s p q)
    {r₁ : List Nat → GTerm} (hr₁ : RootsOK S r₁) {ρ' : Env (.nat :: .nat :: Γ)} {v : Val .nat}
    (hρ₁ : Env.Le ρ' (envOf (val r₁) (.cons q (.cons p τ)))) (hfd : Derives ρ' f v) :
    ∃ n r₂, RootsOK S r₂ ∧ AgreeOn (Wq ++ R) r₁ r₂ ∧ v ⊑ pval (val r₂) (st n s p q) := by
  have hfresh : Fresh (1 :: s) (Wq ++ R) := by
    intro c hc h₁
    rcases List.mem_append.mp hc with hc | hc
    · exact suffix_disjoint (hWq _ hc) h₁
    · exact hR c hc ((hs.trans (List.suffix_cons 1 s)).trans h₁)
  exact hf Wq hfresh ⟨hq, K.mono_append Wq hsp, hτ.mono_append Wq⟩ r₁ ρ' v hr₁ hρ₁ hfd

/-- **The iteration, complete, over a supply and a support notion.** `P` is a class of scrutinee
terms closed under selection and supported by `R`; `W n s x` is a finite read set of the recursion
over the `P`-term `x` at fuel `n` and supply `s`, inside `s`'s region. The step at `s` is complete
for every protected set that leaves `1 :: s`'s region fresh. From a root assignment under which
`x` covers the iterated value, the recursion at some fuel covers the result, changing only roots
outside `R`. -/
theorem iterS_cmpG (K : SuppNotion) (s₀ : Supply) (hR : Fresh s₀ R) (P : KicsLean.N.L → Prop)
    (hPsel : ∀ (σ : Valuation) x p, P x → csel σ x = some (some p) → P p)
    (hPR : ∀ x, P x → K.holds R x) (W : Nat → Supply → KicsLean.N.L → List (List Nat))
    (hW : ∀ n s x, P x → K.holds (W n s x ++ R) (recLS tz st n s x))
    (hWreg : ∀ n s x c, c ∈ W n s x → s <:+ c)
    {ρ : Env Γ} {z : Tm Γ .nat} {f : Tm (.nat :: .nat :: Γ) .nat} (hτ : SuppEnvG K R τ)
    (hz : CmpFG K S R τ z tz) (hzm : Refines tz)
    (hf : ∀ s, s₀ <:+ s → ∀ p q (Z : List (List Nat)), Fresh (1 :: s) (Z ++ R) →
      CmpFG K S (Z ++ R) (.cons q (.cons p τ)) f fun n => st n s p q)
    (hfm : StepMonoS st) {u v : Val .nat} (hi : Iter ρ z f u v) :
    ∀ (s : Supply) (r : List Nat → GTerm) (x : KicsLean.N.L), s₀ <:+ s → RootsOK S r →
      Env.Le ρ (envOf (val r) τ) → P x → u ⊑ pval (val r) x →
        ∃ n r', RootsOK S r' ∧ AgreeOn R r r' ∧ v ⊑ pval (val r') (recLS tz st n s x) := by
  induction hi with
  | bot => intro _ r _ _ hr _ _ _; exact ⟨0, r, hr, AgreeOn.refl _ r, .bot⟩
  | zero hzd =>
    intro s r x _ hr hρ hx hux
    have hsel := csel_of_pval_zero _ (le_nzero_eq hux)
    obtain ⟨n, r', hr', ha, hle⟩ := hz hτ r ρ _ hr hρ hzd
    exact ⟨n + 1, r', hr', ha,
      hle.trans (selS_zero _ hzm n s (sel_moveR ha (K.toR (hPR x hx)) hsel))⟩
  | @succ u' rs v' _ hfd ih =>
    intro s r x hs hr hρ hx hux
    obtain ⟨w, hw, hu'⟩ := le_succ_eq hux
    obtain ⟨p, hsel, hp⟩ := csel_of_pval_succ (AtomPaired.coherent_val r) hw
    have hpP : P p := hPsel _ x p hx hsel
    have hsp : K.holds R p := hPR p hpP
    -- (1) the recursive result at `n₁`, at the recursive call's supply
    obtain ⟨n₁, r₁, hr₁, ha₁, hle₁⟩ :=
      ih (0 :: s) r p (hs.trans (List.suffix_cons 0 s)) hr hρ hpP (by rw [hp]; exact hu')
    have hρ₁ : Env.Le (.cons rs (.cons u' ρ))
        (envOf (val r₁) (.cons (recLS tz st n₁ (0 :: s) p) (.cons p τ))) :=
      Env.Le.cons hle₁ (Env.Le.cons (by rw [← pval_agreeR ha₁ (K.toR hsp), hp]; exact hu')
        (by rw [← envOf_agreeG ha₁ hτ]; exact hρ))
    -- the step, consuming the recursive result with its finite support protected (A3)
    obtain ⟨n₂, r₂, hr₂, ha₂, hle₂⟩ := stepS_cmpG K hs hR (hWreg n₁ (0 :: s) p)
      (hW n₁ (0 :: s) p hpP) hsp hτ (hf s hs p _) hr₁ hρ₁ hfd
    -- (2) the selection moves at the scrutinee's own support
    have ha : AgreeOn R r r₂ := ha₁.trans ha₂.append_right
    have hsel₂ : csel (val r₂) x = some (some p) := sel_moveR ha (K.toR (hPR x hx)) hsel
    -- (3) the fuel rises at the fixed assignment
    refine ⟨max n₁ n₂ + 1, r₂, hr₂, ha, hle₂.trans (Le.trans ?_ (selS_succ _ hzm hfm _ s hsel₂))⟩
    rw [recLS_succ]
    exact pval_mono _ (hfm s p (Nat.le_max_right _ _)
      (recLS_mono hzm hfm (Nat.le_max_left _ _) (0 :: s) p))

/-- **The recursion rule over a support notion.** The recursion over a supply `s₀` whose region
holds no inherited root is complete, given the scrutinee at one target of class `P`, the zero
branch, the step complete for every protected set leaving its own region fresh, and the support
indexed by fuel, supply and term. -/
theorem CmpFG.recNatS (K : SuppNotion) (s₀ : Supply) (hR : Fresh s₀ R) (P : KicsLean.N.L → Prop)
    (hPsel : ∀ (σ : Valuation) x p, P x → csel σ x = some (some p) → P p)
    (hPR : ∀ x, P x → K.holds R x) (W : Nat → Supply → KicsLean.N.L → List (List Nat))
    (hW : ∀ n s x, P x → K.holds (W n s x ++ R) (recLS tz st n s x))
    (hWreg : ∀ n s x c, c ∈ W n s x → s <:+ c)
    {e z : Tm Γ .nat} {f : Tm (.nat :: .nat :: Γ) .nat} {ts : KicsLean.N.L}
    (hs : CmpG K S R τ e ts) (hts : SuppEnvG K R τ → P ts)
    (hz : CmpFG K S R τ z tz) (hzm : Refines tz)
    (hf : ∀ s, s₀ <:+ s → ∀ p q (Z : List (List Nat)), Fresh (1 :: s) (Z ++ R) →
      CmpFG K S (Z ++ R) (.cons q (.cons p τ)) f fun n => st n s p q)
    (hfm : StepMonoS st) : CmpFG K S R τ (.recNat e z f) fun n => recLS tz st n s₀ ts := by
  intro hτ r ρ v hr hρ h
  obtain ⟨u, hu, hit⟩ := Derives.recNat_iff.mp h
  obtain ⟨r₁, hr₁, ha₁, hle₁⟩ := hs hτ r ρ u hr hρ hu
  have hρ₁ : Env.Le ρ (envOf (val r₁) τ) := by rw [← envOf_agreeG ha₁ hτ]; exact hρ
  obtain ⟨n, r₂, hr₂, ha₂, hle₂⟩ := iterS_cmpG K s₀ hR P hPsel hPR W hW hWreg hτ hz hzm hf hfm
    hit s₀ r₁ ts (List.suffix_refl s₀) hr₁ hρ₁ (hts hτ) hle₁
  exact ⟨n, r₂, hr₂, ha₁.trans ha₂, hle₂⟩

/-- **A4. The recursion rule on reachable support.** `CmpFG.recNatS` at `reach`: scrutinees, read
sets and environments need only reachable support, and the read set may depend on the term. -/
theorem CmpFR.recNatS (s₀ : Supply) (hR : Fresh s₀ R) (P : KicsLean.N.L → Prop)
    (hPsel : ∀ (σ : Valuation) x p, P x → csel σ x = some (some p) → P p)
    (hPR : ∀ x, P x → SuppR R x) (W : Nat → Supply → KicsLean.N.L → List (List Nat))
    (hW : ∀ n s x, P x → SuppR (W n s x ++ R) (recLS tz st n s x))
    (hWreg : ∀ n s x c, c ∈ W n s x → s <:+ c)
    {e z : Tm Γ .nat} {f : Tm (.nat :: .nat :: Γ) .nat} {ts : KicsLean.N.L}
    (hs : CmpR S R τ e ts) (hts : SuppEnvR R τ → P ts)
    (hz : CmpFR S R τ z tz) (hzm : Refines tz)
    (hf : ∀ s, s₀ <:+ s → ∀ p q (Z : List (List Nat)), Fresh (1 :: s) (Z ++ R) →
      CmpFR S (Z ++ R) (.cons q (.cons p τ)) f fun n => st n s p q)
    (hfm : StepMonoS st) : CmpFR S R τ (.recNat e z f) fun n => recLS tz st n s₀ ts :=
  CmpFG.recNatS .reach s₀ hR P hPsel hPR W hW hWreg hs hts hz hzm hf hfm

/-- **The iteration, complete, over a supply** (step V8, unchanged): `iterS_cmpG` at full
support, with a read set that ignores the term. -/
theorem iterS_cmp (s₀ : Supply) (hR : Fresh s₀ R) (P : KicsLean.N.L → Prop)
    (hPsel : ∀ (σ : Valuation) x p, P x → csel σ x = some (some p) → P p)
    (hPR : ∀ x, P x → Supp R x) (W : Nat → Supply → List (List Nat))
    (hW : ∀ n s x, P x → Supp (W n s ++ R) (recLS tz st n s x))
    (hWreg : ∀ n s c, c ∈ W n s → s <:+ c)
    {ρ : Env Γ} {z : Tm Γ .nat} {f : Tm (.nat :: .nat :: Γ) .nat} (hτ : SuppEnv R τ)
    (hz : CmpF S R τ z tz) (hzm : Refines tz)
    (hf : ∀ s, s₀ <:+ s → ∀ p q (Z : List (List Nat)), Fresh (1 :: s) (Z ++ R) →
      CmpF S (Z ++ R) (.cons q (.cons p τ)) f fun n => st n s p q)
    (hfm : StepMonoS st) {u v : Val .nat} (hi : Iter ρ z f u v) :
    ∀ (s : Supply) (r : List Nat → GTerm) (x : KicsLean.N.L), s₀ <:+ s → RootsOK S r →
      Env.Le ρ (envOf (val r) τ) → P x → u ⊑ pval (val r) x →
        ∃ n r', RootsOK S r' ∧ AgreeOn R r r' ∧ v ⊑ pval (val r') (recLS tz st n s x) :=
  iterS_cmpG .full s₀ hR P hPsel hPR (fun n s _ => W n s) hW (fun n s _ => hWreg n s)
    (suppEnvG_full.mpr hτ) (cmpFG_full.mpr hz) hzm
    (fun s hs p q Z hZ => cmpFG_full.mpr (hf s hs p q Z hZ)) hfm hi

/-- **L5's recursion companion, `CmpF.recNatS`** (step V8, unchanged). The recursion over a
supply `s₀` whose region holds no inherited root is complete, given the scrutinee at one target of
class `P`, the zero branch, the step complete for every protected set leaving its own region
fresh, and the support indexed by fuel and supply. `CmpFG.recNatS` at full support. -/
theorem CmpF.recNatS (s₀ : Supply) (hR : Fresh s₀ R) (P : KicsLean.N.L → Prop)
    (hPsel : ∀ (σ : Valuation) x p, P x → csel σ x = some (some p) → P p)
    (hPR : ∀ x, P x → Supp R x) (W : Nat → Supply → List (List Nat))
    (hW : ∀ n s x, P x → Supp (W n s ++ R) (recLS tz st n s x))
    (hWreg : ∀ n s c, c ∈ W n s → s <:+ c)
    {e z : Tm Γ .nat} {f : Tm (.nat :: .nat :: Γ) .nat} {ts : KicsLean.N.L}
    (hs : Cmp S R τ e ts) (hts : SuppEnv R τ → P ts)
    (hz : CmpF S R τ z tz) (hzm : Refines tz)
    (hf : ∀ s, s₀ <:+ s → ∀ p q (Z : List (List Nat)), Fresh (1 :: s) (Z ++ R) →
      CmpF S (Z ++ R) (.cons q (.cons p τ)) f fun n => st n s p q)
    (hfm : StepMonoS st) : CmpF S R τ (.recNat e z f) fun n => recLS tz st n s₀ ts :=
  cmpFG_full.mp (CmpFG.recNatS .full s₀ hR P hPsel hPR (fun n s _ => W n s) hW
    (fun n s _ => hWreg n s) (cmpG_full.mpr hs) (fun hτ => hts (suppEnvG_full.mp hτ))
    (cmpFG_full.mpr hz) hzm (fun s hs p q Z hZ => cmpFG_full.mpr (hf s hs p q Z hZ)) hfm)

end Complete

/-! ## The instance: `addC x x` over an unknown -/

/-- `addC`'s step: a choice at the step's own site `1 :: s` between the successor of the
recursive result and zero. It doesn't use the fuel or the predecessor. -/
def stC : StepS := fun _ s _ q => Cleap.choice2 (.prog (1 :: s)) (fun _ => .succ q) fun _ => .zero

theorem stC_mono : StepMonoS stC := by
  intro _ _ _ _ _ _ _ h
  exact .choice fun
    | 0 => .succ h
    | 1 => Approx.refl _
    | _ + 2 => .fail

/-- The scrutinees of the instance: holes whose root is inherited. Closed under selection. -/
def HoleIn (R : List (List Nat)) (x : KicsLean.N.L) : Prop := ∃ i, x = .hole i ∧ rootOf i ∈ R

theorem holeIn_sel {R : List (List Nat)} (σ : Valuation) (x p : KicsLean.N.L) (hx : HoleIn R x)
    (h : csel σ x = some (some p)) : HoleIn R p := by
  obtain ⟨i, rfl, hi⟩ := hx
  obtain ⟨_, _, rfl⟩ := csel_hole_succ h
  exact ⟨_, rfl, hi⟩

theorem holeIn_supp {R : List (List Nat)} (x : KicsLean.N.L) (hx : HoleIn R x) : Supp R x := by
  obtain ⟨i, rfl, hi⟩ := hx
  exact .hole hi

/-- **H4, the finite read set at fuel `n`**: the step sites `1 :: s`, `1 :: 0 :: s`, … of the
first `n` levels. Listed, finite, and inside `s`'s region. -/
def allocs : Nat → Supply → List (List Nat)
  | 0, _ => []
  | n + 1, s => (1 :: s) :: allocs n (0 :: s)

theorem allocs_reg : ∀ (n : Nat) (s c : List Nat), c ∈ allocs n s → s <:+ c
  | 0, _, _, h => nomatch h
  | n + 1, s, c, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.suffix_cons 1 s
    · exact (List.suffix_cons 0 s).trans (allocs_reg n (0 :: s) c h)

/-- **The support at fuel `n`** of the recursion over a hole: the hole's root (inherited) and the
`n` step sites. -/
theorem supp_allocs {R : List (List Nat)} {tz : Nat → KicsLean.N.L} (hzs : ∀ n, Supp R (tz n)) :
    ∀ (n : Nat) (s : Supply) (i : ID), rootOf i ∈ R →
      Supp (allocs n s ++ R) (recLS tz stC n s (.hole i))
  | 0, _, _, hi => .choice hi fun
      | 0 => .cut
      | 1 => .cut
      | _ + 2 => .fail
  | n + 1, s, i, hi => by
    rw [recLS_hole]
    refine .choice (List.mem_cons_of_mem _ (List.mem_append_right _ hi)) fun
      | 0 => ?_
      | 1 => ?_
      | _ + 2 => .fail
    · rw [recLS_zero]; exact ((hzs n).mono_append (allocs n (0 :: s))).mono_cons _
    · rw [recLS_succ]
      refine .choice (List.mem_cons_self) fun
        | 0 => .succ ((supp_allocs hzs n (0 :: s) (.arg 0 i) hi).mono_cons _)
        | 1 => .zero
        | _ + 2 => .fail

/-! ### L6: no uniform support -/

/-- Any list supporting the family at fuel `n + 1` holds the step site at `s` and supports the
next level. -/
theorem supp_step_inv {L : List (List Nat)} {tz : Nat → KicsLean.N.L} {n : Nat} {s : Supply}
    {i : ID} (h : Supp L (recLS tz stC (n + 1) s (.hole i))) :
    (1 :: s) ∈ L ∧ Supp L (recLS tz stC n (0 :: s) (.hole (.arg 0 i))) := by
  rw [recLS_hole] at h
  cases h with
  | choice _ ha =>
    have h1 := ha 1
    simp only at h1
    rw [recLS_succ] at h1
    cases h1 with
    | choice hc ha' =>
      refine ⟨hc, ?_⟩
      have h2 := ha' 0
      cases h2 with
      | succ h3 => exact h3

/-- Any list supporting the family at fuel `n` holds the first `n` step sites. -/
theorem supp_deep {L : List (List Nat)} {tz : Nat → KicsLean.N.L} :
    ∀ (n : Nat) (s : Supply) (i : ID), Supp L (recLS tz stC n s (.hole i)) →
      ∀ k, k < n → (1 :: deep k s) ∈ L
  | 0, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, s, i, h, k, hk => by
    obtain ⟨h₁, h₂⟩ := supp_step_inv h
    cases k with
    | zero => exact h₁
    | succ k => exact supp_deep n (0 :: s) (.arg 0 i) h₂ k (Nat.lt_of_succ_lt_succ hk)

theorem length_le_sum : ∀ {L : List (List Nat)} {c : List Nat}, c ∈ L →
    c.length ≤ (L.map List.length).sum
  | _ :: _, _, .head _ => by simp only [List.map_cons, List.sum_cons]; omega
  | _ :: _, _, .tail _ h => by
    simp only [List.map_cons, List.sum_cons]; have := length_le_sum h; omega

/-- **L6. Uniform support fails, as a theorem.** For every finite list of roots, some fuel's member
of the family reads a root outside it: the step site at depth `N`, where `N` exceeds every listed
path's length. -/
theorem allocT_not_uniform (tz : Nat → KicsLean.N.L) (s : Supply) (i : ID)
    (L : List (List Nat)) : ∃ n, ¬ Supp L (recLS tz stC n s (.hole i)) := by
  let N := (L.map List.length).sum
  refine ⟨N + 1, fun h => ?_⟩
  have hm := supp_deep (N + 1) s i h N (Nat.lt_succ_self N)
  have := length_le_sum hm
  rw [List.length_cons, deep_length] at this
  omega

/-- L6 in the form `CmpF.caseRec`'s `hts` and `CmpF.recNat`'s `hzs`/`hfs` ask for: no `X` gives
`Supp (X ++ R)` at every fuel. -/
theorem allocT_no_uniform_X (tz : Nat → KicsLean.N.L) (s : Supply) (i : ID)
    (R : List (List Nat)) : ¬ ∃ X : List (List Nat), ∀ n, Supp (X ++ R) (recLS tz stC n s (.hole i)) :=
  fun ⟨X, h⟩ => (allocT_not_uniform tz s i (X ++ R)).elim fun n hn => hn (h n)

/-! ### The source and its lift -/

/-- The roots of the instance at the root supply: the unknown at `[0]`, a number; the recursion's
region under `[1]`, branch sites. -/
def allocCtx : KicsLean.TypingCtx := fun c =>
  if c = [0] then some (.data .nat) else if [1] <:+ c then some .branch else none

theorem allocCtx_natOnly : NatOnly allocCtx := by
  intro c s h
  unfold allocCtx at h
  by_cases h0 : c = [0]
  · rw [ite_eq_left h0] at h; cases h; rfl
  · rw [ite_eq_right h0] at h
    by_cases h1 : [1] <:+ c
    · rw [ite_eq_left h1] at h; cases h
    · rw [ite_eq_right h1] at h; cases h

theorem allocCtx_branch {s : Supply} (hs : [1] <:+ s) : allocCtx (1 :: s) = some .branch := by
  have hne : (1 :: s) ≠ [0] := fun e => nomatch e
  unfold allocCtx
  rw [ite_eq_right hne, ite_eq_left (hs.trans (List.suffix_cons 1 s))]

/-- `addC x x` over the variable `x`: `recNat x x ((r + 1) <|> 0)`. -/
def addCxx : Tm [.nat] .nat :=
  .recNat (.var .here) (.var .here) (.choice (.succ (.var .here)) .nzero)

/-- **The source of `allocHaz`**: `let x := free; match addC x x with | 0 => 0 | p + 1 => p`. -/
def allocHazSrc : Tm [] .nat := .let_ .free (.caseNat addCxx .nzero (.var .here))

/-- The unknown's hole at a supply. -/
def xHole (s : Supply) : KicsLean.N.L := .hole (.prog (0 :: s))

/-- **The hand-written lift of `addC x x`** at fuel `n` and supply `s`: the recursion's own supply
is `1 :: s`. -/
def allocT (n : Nat) (s : Supply) : KicsLean.N.L := recLS (fun _ => xHole s) stC n (1 :: s) (xHole s)

/-- **The hand-written lift of `allocHaz`.** -/
def allocHazP : KicsLean.Program KicsLean.N.L := fun n s =>
  caseL n .zero (fun p => p) (allocT n s)

theorem allocT_refines (s : Supply) : Refines fun n => allocT n s :=
  fun h => recLS_mono (fun _ => Approx.refl _) stC_mono h _ _

/-- The environment after the `let`. -/
def allocEnv : TEnv [.nat] := .cons (xHole []) .nil

/-- **L5, the recursion.** `addC x x` is complete for its lift at the root supply, by
`CmpF.recNatS` with the read set `allocs n s` at fuel `n`. -/
theorem addCxx_cmpF : CmpF allocCtx [[0]] allocEnv addCxx fun n => allocT n [] := by
  refine CmpF.recNatS (P := HoleIn [[0]]) (W := allocs) [1] ?_ holeIn_sel holeIn_supp
    (fun n s x hx => ?_) allocs_reg (Cmp.var .here) (fun _ => ⟨_, rfl, List.mem_singleton_self _⟩)
    (Cmp.toF (n := 0) (Cmp.var .here)) (fun _ => Approx.refl _) ?_ stC_mono
  · intro c hc h
    rw [List.mem_singleton.mp hc] at h
    exact absurd h (by decide)
  · obtain ⟨i, rfl, hi⟩ := hx
    exact supp_allocs (tz := fun _ => xHole []) (fun _ => .hole (List.mem_singleton_self [0])) n s i hi
  · intro s hs p q Z hZ
    exact Cmp.toF (n := 0) (Cmp.choice (allocCtx_branch hs) (fun hc => hZ _ hc (List.suffix_refl _))
      (Cmp.succ (Cmp.var .here)) Cmp.nzero)

/-- **L5, the case over it, by L2.** The scrutinee's support is the family `allocs i [1] ++ [[0]]`;
the branches read no private root, so they are complete for every protected set. -/
theorem allocBody_cmpF : CmpF allocCtx [[0]] allocEnv (.caseNat addCxx .nzero (.var .here))
    fun k => caseL k .zero (fun p => p) (allocT k []) :=
  CaseRecIndexed.CmpF.caseRecX (TZ := fun _ => .zero) (TF := fun _ p => p)
    (fun i => allocs i [1]) addCxx_cmpF (allocT_refines [])
    (fun _ i => supp_allocs (tz := fun _ => xHole []) (fun _ => .hole (List.mem_singleton_self [0]))
      i [1] (.prog [0]) (List.mem_singleton_self [0]))
    (fun _ => Cmp.toF (n := 0) Cmp.nzero) (fun _ => Approx.refl _)
    (fun _ _ => Cmp.toF (n := 0) (Cmp.var .here)) (fun _ h => h)

/-- **L5, completeness of `allocHaz`'s lift.** -/
theorem allocHaz_cmpF : CmpF allocCtx [] .nil allocHazSrc fun n => allocHazP n KicsLean.Supply.root :=
  PairGenRules.CmpF.letC [[0]] (Cmp.toF (n := 0) (Cmp.free (by rfl) (List.not_mem_nil)))
    (fun _ => .hole (List.mem_singleton_self _)) allocBody_cmpF

/-- **L5, soundness of `allocHaz`'s lift**, at every fuel and supply. -/
theorem allocHaz_snd (n : Nat) (s : Supply) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil allocHazSrc (allocHazP n s) :=
  Snd.let_ (t₁ := xHole s) Snd.free (Snd.case hσ
    (Snd.recNatS (ts := xHole s) (tz := fun _ => xHole s) (st := stC) hσ n (1 :: s) (Snd.var rfl)
      (fun _ => Snd.var rfl)
      (fun _ _ _ q => by
        unfold stC
        exact Snd.choice (a := fun _ => .succ q) (b := fun _ => .zero) (Snd.succ (Snd.var (t := q) rfl))
          Snd.nzero))
    Snd.nzero (fun _ => Snd.var rfl))

/-- **L5. `allocHaz` paired by hand**: its hand-written lift over a supply has, at the source
level, exactly the answers of its source. -/
theorem allocHazV8_paired : AtomPaired.SourceLevelA allocCtx allocHazSrc AtomPaired.encNat allocHazP :=
  paired_ofF (fun n σ hσ => allocHaz_snd n _ σ hσ) allocHaz_cmpF allocCtx_natOnly

/-! ### L4: stability of the allocating family -/

/-- The roots the family's sites read: the unknown's root, or a step site `1 :: deep k s`. -/
theorem allocT_exposes_root {tz : Nat → KicsLean.N.L} (htz : ∀ n j bs, ¬ Exposes (tz n) j bs) :
    ∀ (n : Nat) (s : Supply) (i : ID) {j : ID} {bs : List Nat},
      Exposes (recLS tz stC n s (.hole i)) j bs →
        (rootOf j = rootOf i ∧ bs = [0, 1]) ∨ (∃ k, rootOf j = 1 :: deep k s ∧ bs = [0, 0])
  | 0, _, _, _, _, h => by
    rcases h.choice_inv with ⟨rfl, rfl⟩ | ⟨k, h⟩
    · exact .inl ⟨rfl, rfl⟩
    · match k, h with
      | 0, h => exact absurd h Exposes.not_cut
      | 1, h => exact absurd h Exposes.not_cut
      | _ + 2, h => exact absurd h Exposes.not_fail
  | n + 1, s, i, _, _, h => by
    rw [recLS_hole] at h
    rcases h.choice_inv with ⟨rfl, rfl⟩ | ⟨k, h⟩
    · exact .inl ⟨rfl, rfl⟩
    · match k, h with
      | 0, h => rw [recLS_zero] at h; exact absurd h (htz _ _ _)
      | 1, h =>
        simp only at h
        rw [recLS_succ] at h
        rcases h.choice_inv with ⟨rfl, rfl⟩ | ⟨k', h⟩
        · exact .inr ⟨0, rfl, rfl⟩
        · match k', h with
          | 0, h =>
            rcases allocT_exposes_root htz n (0 :: s) (.arg 0 i) h.succ_inv with h | ⟨k, hk, hb⟩
            · exact .inl h
            · exact .inr ⟨k + 1, hk, hb⟩
          | 1, h => exact absurd h Exposes.not_zero
          | _ + 2, h => exact absurd h Exposes.not_fail
      | _ + 2, h => exact absurd h Exposes.not_fail

/-- **Every exposed site is typed** by the context, at every fuel: the unknown's narrowing is a
number root, a step site a branch site. A root exposed only at a larger fuel was typed all along
(H6), because the context types the recursion's whole region. -/
theorem allocT_exposes_typed (n : Nat) {j : ID} {bs : List Nat} (h : Exposes (allocT n []) j bs) :
    (allocCtx (rootOf j) = some (.data .nat) ∧ bs = [0, 1]) ∨
      (allocCtx (rootOf j) = some .branch ∧ bs = [0, 0]) := by
  rcases allocT_exposes_root (fun _ _ _ h => Exposes.not_hole h) n [1] _ h with
    ⟨hr, hb⟩ | ⟨k, hr, hb⟩
  · exact .inl ⟨by rw [hr]; rfl, hb⟩
  · refine .inr ⟨?_, hb⟩
    rw [hr]
    have : [1] <:+ deep k [1] := by
      clear hr h
      suffices ∀ (k : Nat) (s : Supply), s <:+ deep k s from this k [1]
      intro k
      induction k with
      | zero => exact List.suffix_refl
      | succ k ih => exact fun s => (List.suffix_cons 0 s).trans (ih (0 :: s))
    exact allocCtx_branch this

/-- **L4. Stability of the allocating family.** Raising fuel keeps every exposed site, with its ID
and arities, and every history's meaning; the sites are typed by the context at every fuel. -/
theorem allocT_stable :
    Refines (fun n => allocT n []) ∧ StableIdentity.StableIds (fun n => allocT n []) ∧
      StableIdentity.KeepsMeaning (fun n => allocT n []) ∧
      ∀ n {j : ID} {bs : List Nat}, Exposes (allocT n []) j bs →
        allocCtx (rootOf j) = some (.data .nat) ∨ allocCtx (rootOf j) = some .branch :=
  ⟨allocT_refines [], StableIdentity.stableIds_of_refines (allocT_refines []),
    StableIdentity.keepsMeaning_of_refines (allocT_refines []),
    fun n _ _ h => (allocT_exposes_typed n h).elim (fun h => .inl h.1) (fun h => .inr h.1)⟩

/-! ## Pins -/

/-- info: 'Cleap.Bridge.AllocRec.CmpF.recNatS' depends on axioms: [propext] -/
#guard_msgs in #print axioms CmpF.recNatS

/-- info: 'Cleap.Bridge.AllocRec.allocHazV8_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allocHazV8_paired

/-- info: 'Cleap.Bridge.AllocRec.allocT_not_uniform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allocT_not_uniform

/-- info: 'Cleap.Bridge.AllocRec.allocT_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allocT_stable

end AllocRec

end Cleap.Bridge
