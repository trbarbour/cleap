import Cleap.Bridge.PairGenRules
import Cleap.Bridge.NoAtomRules
import Cleap.Source.RecursionTwo
library_module bridge

/-!
# Cleap.Bridge.A8RecTwo: a recursion that steps by two, paired (step A8, Z8, Z9)

doc/TASK-A8.md, H3. The lifter compiles the alternatives `zero`, `succ zero` and `succ (succ n)` into
**two mutually recursive functions**: one on the number, and one on what is left once a successor has
been seen. Both recurse structurally on the term at one fuel, and a hole of either is narrowed at one
fuel level less. `rec2G`/`rec2L` are the reference form, with the function chosen by a `Bool`: `false`
on the number, `true` below a successor.

**The rules relate the lifted function to the direct recursion `Iter2`**, not to the pair of adjacent
results that `Tm.rec2` is defined by; `rec2_iff` does the rest, in the source. So the two levels of the
number at one level of fuel need no new measure:

* `iter2_rec2L`, soundness: at the state `true` the value recursed on is the successor of the term's
  (`upVal`), and each constructor is one case of `Iter2`.
* `iter2_cmp`, completeness, by induction on `Iter2`: a step by two is two selections (`sel2_succ`),
  each of which costs a level of fuel at most.

`IsRec2P.toRef` reads the generated pair of functions as `rec2L`, from defining equations that are each
`rfl`.
-/

namespace Cleap.Bridge.A8RecTwo

open Cleap.Source (Val Total Tm Derives Env Var Ctx Obs Le Iter2 rec2_iff)
open KicsLean (Valuation Coherent ID choose)
open KicsLean.N.L (Approx NoAtom)
open PVal PairSound PairComplete

/-! ## The reference recursion -/

/-- One fuel level: at `false` on the number, at `true` below a successor. `k` continues after
narrowing a hole, in the state it was met in. -/
def rec2G (k : Bool → KicsLean.N.L → KicsLean.N.L) (z o : KicsLean.N.L)
    (st : KicsLean.N.L → KicsLean.N.L → KicsLean.N.L) : KicsLean.N.L → Bool → KicsLean.N.L
  | .zero, b => cond b o z
  | .succ p, b => cond b (st p (rec2G k z o st p false)) (rec2G k z o st p true)
  | .choice i ars alts, b => .choice i ars fun j => rec2G k z o st (alts j) b
  | .fail, _ => .fail
  | .hole i, b => KicsLean.N.L.narrow i (k b)
  | .guard g c x, b => .guard g c (rec2G k z o st x b)
  | .cut, _ => .cut

/-- The reference recursion at fuel `n`, in the state `b`. -/
def rec2L (z o : Nat → KicsLean.N.L) (st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L) :
    Nat → Bool → KicsLean.N.L → KicsLean.N.L
  | 0, b, x => rec2G (fun _ _ => .cut) (z 0) (o 0) (st 0) x b
  | n + 1, b, x => rec2G (rec2L z o st n) (z (n + 1)) (o (n + 1)) (st (n + 1)) x b

section Eqns

variable (tz to : Nat → KicsLean.N.L) (st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L)

theorem rec2L_zero (n : Nat) (b : Bool) : rec2L tz to st n b .zero = cond b (to n) (tz n) := by
  cases n <;> rfl

theorem rec2L_first (n : Nat) (p : KicsLean.N.L) :
    rec2L tz to st n false (.succ p) = rec2L tz to st n true p := by cases n <;> rfl

theorem rec2L_second (n : Nat) (p : KicsLean.N.L) :
    rec2L tz to st n true (.succ p) = st n p (rec2L tz to st n false p) := by cases n <;> rfl

theorem rec2L_choice (n : Nat) (b : Bool) (i : ID) (ars : List Nat) (alts : Nat → KicsLean.N.L) :
    rec2L tz to st n b (.choice i ars alts) =
      KicsLean.NonDet.choice i ars fun j => rec2L tz to st n b (alts j) := by cases n <;> rfl

theorem rec2L_guard (n : Nat) (b : Bool) (g : ID) (c : KicsLean.Constraint) (x : KicsLean.N.L) :
    rec2L tz to st n b (.guard g c x) = .guard g c (rec2L tz to st n b x) := by cases n <;> rfl

theorem rec2L_hole (n : Nat) (b : Bool) (i : ID) :
    rec2L tz to st (n + 1) b (.hole i) = KicsLean.NonDet.choice i [0, 1] fun
      | 0 => rec2L tz to st n b .zero
      | 1 => rec2L tz to st n b (.succ (.hole (.arg 0 i)))
      | _ => KicsLean.NonDet.fail := rfl

end Eqns

/-! ## Soundness -/

variable {Γ : Ctx}

/-- The number recursed on, from the state and the value of the term at hand. -/
def upVal (b : Bool) (u : Val .nat) : Val .nat := cond b (.succ u) u

/-- **The iteration, sound.** One level of fuel, over a continuation that is. -/
theorem iter2_rec2G {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {z o : Tm Γ .nat}
    {f : Tm (.nat :: .nat :: Γ) .nat} {tz to : KicsLean.N.L}
    {st : KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} {k : Bool → KicsLean.N.L → KicsLean.N.L}
    (hz : Snd σ ρ z tz) (ho : Snd σ ρ o to)
    (hf : ∀ p r, Snd σ (.cons (pval σ r) (.cons (pval σ p) ρ)) f (st p r))
    (hk : ∀ b x, Iter2 ρ z o f (upVal b (pval σ x)) (pval σ (k b x))) :
    ∀ x b, Iter2 ρ z o f (upVal b (pval σ x)) (pval σ (rec2G k tz to st x b)) := by
  intro x
  induction x with
  | zero => intro b; cases b with
    | false => exact .zero hz
    | true => exact .one ho
  | succ p ih => intro b; cases b with
    | false => exact ih true
    | true => exact .succ (ih false) (hf p _)
  | choice i ars alts ih =>
    intro b
    show Iter2 ρ z o f (upVal b (pval σ (.choice i ars alts))) (pval σ (.choice i ars _))
    rcases h : choose σ i ars with _ | q
    · simp only [pval, h]; exact .bot
    · simp only [pval, h]; exact ih q b
  | fail => intro b; exact .bot
  | hole i =>
    intro b
    change Iter2 ρ z o f (upVal b (pval σ (.hole i))) (pval σ (KicsLean.N.L.narrow i (k b)))
    rcases PairRec.pval_narrow hσ i (k b) with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h]; exact .bot
    · rw [h₁, h₂]; exact hk b .zero
    · rw [h₁, h₂]; exact hk b (.succ (.hole (.arg 0 i)))
  | guard g c x ih =>
    intro b
    cases c with
    | bind bs =>
      show Iter2 ρ z o f (upVal b (pval σ (.guard g (.bind bs) x))) (pval σ (.guard g (.bind bs) _))
      simp only [pval]
      by_cases hb : (KicsLean.Constraint.bind bs).holds σ
      · rw [ite_eq_left hb, ite_eq_left hb]; exact ih b
      · rw [ite_eq_right hb, ite_eq_right hb]; exact .bot
    | atom a =>
      show Iter2 ρ z o f (upVal b (pval σ (.guard g (.atom a) x))) (pval σ (.guard g (.atom a) _))
      simp only [pval]
      by_cases hb : a.truth σ
      · rw [ite_eq_left hb, ite_eq_left hb]; exact ih b
      · rw [ite_eq_right hb, ite_eq_right hb]; exact .bot
  | cut => intro b; exact .bot

/-- **The iteration, sound**, at every fuel, in both states. -/
theorem iter2_rec2L {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {z o : Tm Γ .nat}
    {f : Tm (.nat :: .nat :: Γ) .nat} {tz to : Nat → KicsLean.N.L}
    {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hz : ∀ n, Snd σ ρ z (tz n)) (ho : ∀ n, Snd σ ρ o (to n))
    (hf : ∀ n p r, Snd σ (.cons (pval σ r) (.cons (pval σ p) ρ)) f (st n p r)) :
    ∀ n b x, Iter2 ρ z o f (upVal b (pval σ x)) (pval σ (rec2L tz to st n b x))
  | 0, b, x => iter2_rec2G hσ (hz 0) (ho 0) (hf 0) (fun _ _ => .bot) x b
  | n + 1, b, x => iter2_rec2G hσ (hz _) (ho _) (hf _) (iter2_rec2L hσ hz ho hf n) x b

/-- **Soundness of a recursion that steps by two.** -/
theorem Snd.rec2 {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} {s z o : Tm Γ .nat}
    {f : Tm (.nat :: .nat :: Γ) .nat} {ts : KicsLean.N.L} {tz to : Nat → KicsLean.N.L}
    {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} (n : Nat)
    (hs : Snd σ ρ s ts) (hz : ∀ n, Snd σ ρ z (tz n)) (ho : ∀ n, Snd σ ρ o (to n))
    (hf : ∀ n p r, Snd σ (.cons (pval σ r) (.cons (pval σ p) ρ)) f (st n p r)) :
    Snd σ ρ (.rec2 s z o f) (rec2L tz to st n false ts) :=
  rec2_iff.mpr ⟨_, hs, iter2_rec2L hσ hz ho hf n false ts⟩

/-! ## Monotonicity -/

/-- One level is jointly monotone. -/
theorem rec2G_mono_all {k k' : Bool → KicsLean.N.L → KicsLean.N.L} {z z' o o' : KicsLean.N.L}
    {st st' : KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hk : ∀ b {y y'}, Approx y y' → Approx (k b y) (k' b y')) (hz : Approx z z') (ho : Approx o o')
    (hst : ∀ {p p' q q'}, Approx p p' → Approx q q' → Approx (st p q) (st' p' q')) :
    ∀ {x y : KicsLean.N.L}, Approx x y → ∀ b, Approx (rec2G k z o st x b) (rec2G k' z' o' st' y b)
  | _, _, .cut _, _ => .cut _
  | _, _, .zero, false => hz
  | _, _, .zero, true => ho
  | _, _, .succ h, false => rec2G_mono_all hk hz ho hst h true
  | _, _, .succ h, true => hst h (rec2G_mono_all hk hz ho hst h false)
  | _, _, .choice h, b => .choice fun j => rec2G_mono_all hk hz ho hst (h j) b
  | _, _, .fail, _ => .fail
  | _, _, .hole _, b => PairRec.narrow_approx fun _ => hk b (Approx.refl _)
  | _, _, .guard h, b => .guard (rec2G_mono_all hk hz ho hst h b)

/-- **The reference recursion is jointly monotone** in its fuel, its number and its alternatives. -/
theorem rec2L_mono_all {tz tz' to to' : Nat → KicsLean.N.L}
    {st st' : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hz : ∀ {a b : Nat}, a ≤ b → Approx (tz a) (tz' b))
    (ho : ∀ {a b : Nat}, a ≤ b → Approx (to a) (to' b))
    (hst : ∀ {a b : Nat} {p p' q q' : KicsLean.N.L}, a ≤ b → Approx p p' → Approx q q' →
      Approx (st a p q) (st' b p' q')) :
    ∀ {n m : Nat}, n ≤ m → ∀ {b : Bool} {x y : KicsLean.N.L}, Approx x y →
      Approx (rec2L tz to st n b x) (rec2L tz' to' st' m b y)
  | 0, 0, h, b, _, _, hxy =>
    rec2G_mono_all (fun _ _ _ _ => .cut _) (hz h) (ho h) (fun hp hq => hst h hp hq) hxy b
  | 0, _ + 1, h, b, _, _, hxy =>
    rec2G_mono_all (fun _ _ _ _ => .cut _) (hz h) (ho h) (fun hp hq => hst h hp hq) hxy b
  | _ + 1, 0, h, _, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h, b, _, _, hxy =>
    rec2G_mono_all (k := rec2L tz to st _) (k' := rec2L tz' to' st' _)
      (fun _ _ _ hy => rec2L_mono_all hz ho hst (Nat.le_of_succ_le_succ h) hy) (hz h)
      (ho h) (fun hp hq => hst h hp hq) hxy b

/-! ## Supports and atoms -/

theorem Supp.rec2G {R : List (List Nat)} {k : Bool → KicsLean.N.L → KicsLean.N.L}
    {z o : KicsLean.N.L} {st : KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hk : ∀ b y, Supp R y → Supp R (k b y)) (hz : Supp R z) (ho : Supp R o)
    (hst : ∀ p q, Supp R p → Supp R q → Supp R (st p q)) :
    ∀ {x : KicsLean.N.L}, Supp R x → ∀ b, Supp R (rec2G k z o st x b)
  | _, .zero, false => hz
  | _, .zero, true => ho
  | _, .succ hp, false => Supp.rec2G hk hz ho hst hp true
  | _, .succ hp, true => hst _ _ hp (Supp.rec2G hk hz ho hst hp false)
  | _, .choice hi ha, b => .choice hi fun j => Supp.rec2G hk hz ho hst (ha j) b
  | _, .fail, _ => .fail
  | _, .hole hi, b => .choice hi fun
      | 0 => hk b _ .zero
      | 1 => hk b _ (.succ (.hole hi))
      | _ + 2 => .fail
  | _, .guard hc hx, b => .guard hc (Supp.rec2G hk hz ho hst hx b)
  | _, .cut, _ => .cut

/-- The reference recursion keeps supports. -/
theorem Supp.rec2L {R : List (List Nat)} {tz to : Nat → KicsLean.N.L}
    {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} (hzs : ∀ n, Supp R (tz n))
    (hos : ∀ n, Supp R (to n)) (hfs : ∀ n p q, Supp R p → Supp R q → Supp R (st n p q)) :
    ∀ (n : Nat) {b : Bool} {x : KicsLean.N.L}, Supp R x → Supp R (rec2L tz to st n b x)
  | 0, b, _, h => Supp.rec2G (fun _ _ _ => .cut) (hzs 0) (hos 0) (hfs 0) h b
  | n + 1, b, _, h =>
    Supp.rec2G (fun _ _ hy => Supp.rec2L hzs hos hfs n hy) (hzs _) (hos _) (hfs _) h b

theorem rec2G_noAtom {k : Bool → KicsLean.N.L → KicsLean.N.L} {z o : KicsLean.N.L}
    {st : KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} (hk : ∀ b p, NoAtom p → NoAtom (k b p))
    (hz : NoAtom z) (ho : NoAtom o) (hst : ∀ p q, NoAtom p → NoAtom q → NoAtom (st p q)) :
    ∀ {x : KicsLean.N.L}, NoAtom x → ∀ b, NoAtom (rec2G k z o st x b)
  | _, .zero, false => hz
  | _, .zero, true => ho
  | _, .succ hp, false => rec2G_noAtom hk hz ho hst hp true
  | _, .succ hp, true => hst _ _ hp (rec2G_noAtom hk hz ho hst hp false)
  | _, .choice ha, b => .choice fun j => rec2G_noAtom hk hz ho hst (ha j) b
  | _, .fail, _ => .fail
  | _, .hole, b => NoAtomRules.narrow (hk b)
  | _, .guard hx, b => .guard (rec2G_noAtom hk hz ho hst hx b)
  | _, .cut, _ => .cut

/-- The reference recursion keeps terms without atoms. -/
theorem rec2L_noAtom {tz to : Nat → KicsLean.N.L}
    {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} (hzs : ∀ n, NoAtom (tz n))
    (hos : ∀ n, NoAtom (to n)) (hfs : ∀ n p q, NoAtom p → NoAtom q → NoAtom (st n p q)) :
    ∀ (n : Nat) {b : Bool} {x : KicsLean.N.L}, NoAtom x → NoAtom (rec2L tz to st n b x)
  | 0, b, _, h => rec2G_noAtom (fun _ _ _ => .cut) (hzs 0) (hos 0) (hfs 0) h b
  | n + 1, b, _, h =>
    rec2G_noAtom (fun _ _ hy => rec2L_noAtom hzs hos hfs n hy) (hzs _) (hos _) (hfs _) h b

/-! ## Refinement with fuel, and selection -/

section Sel

open PairCompleteF (Refines pval_mono)
open PairRec (StepMono)

/-- One level is monotone in its continuation and its alternatives, on one term. -/
theorem rec2G_mono {k k' : Bool → KicsLean.N.L → KicsLean.N.L} {z z' o o' : KicsLean.N.L}
    {st st' : KicsLean.N.L → KicsLean.N.L → KicsLean.N.L} (hk : ∀ b y, Approx (k b y) (k' b y))
    (hz : Approx z z') (ho : Approx o o')
    (hst : ∀ p {q q'}, Approx q q' → Approx (st p q) (st' p q')) :
    ∀ x b, Approx (rec2G k z o st x b) (rec2G k' z' o' st' x b)
  | .zero, false => hz
  | .zero, true => ho
  | .succ p, false => rec2G_mono hk hz ho hst p true
  | .succ p, true => hst p (rec2G_mono hk hz ho hst p false)
  | .choice _ _ alts, b => .choice fun j => rec2G_mono hk hz ho hst (alts j) b
  | .fail, _ => .fail
  | .hole _, b => PairRec.narrow_approx (hk b)
  | .guard _ _ x, b => .guard (rec2G_mono hk hz ho hst x b)
  | .cut, _ => .cut _

variable {tz to : Nat → KicsLean.N.L} {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}

theorem rec2L_step (hzm : Refines tz) (hom : Refines to) (hfm : StepMono st) :
    ∀ n b x, Approx (rec2L tz to st n b x) (rec2L tz to st (n + 1) b x)
  | 0, b, x => rec2G_mono (fun _ _ => .cut _) (hzm (Nat.zero_le 1)) (hom (Nat.zero_le 1))
      (fun p _ _ h => hfm p (Nat.zero_le 1) h) x b
  | n + 1, b, x => rec2G_mono (rec2L_step hzm hom hfm n) (hzm (Nat.le_succ _)) (hom (Nat.le_succ _))
      (fun p _ _ h => hfm p (Nat.le_succ _) h) x b

/-- **The reference recursion refines with fuel.** -/
theorem rec2L_mono (hzm : Refines tz) (hom : Refines to) (hfm : StepMono st) {n m : Nat}
    (h : n ≤ m) (b : Bool) (x : KicsLean.N.L) :
    Approx (rec2L tz to st n b x) (rec2L tz to st m b x) := by
  induction h with
  | refl => exact Approx.refl _
  | step _ ih => exact ih.trans (rec2L_step hzm hom hfm _ b x)

/-- **The recursion at a selected constructor.** A term that selects `y`, a constructor, covers one
level of fuel up what the recursion gives at `y`. The two cases are those of `csel`. -/
theorem sel2 (σ : Valuation) (hzm : Refines tz) (hom : Refines to) (hfm : StepMono st) (m : Nat)
    (b : Bool) : ∀ {x : KicsLean.N.L} {c : Option KicsLean.N.L}, csel σ x = some c →
      pval σ (rec2L tz to st m b (c.elim .zero .succ)) ⊑ pval σ (rec2L tz to st (m + 1) b x)
  | .zero, _, h => by cases h; exact pval_mono σ (rec2L_step hzm hom hfm m b _)
  | .succ _, _, h => by cases h; exact pval_mono σ (rec2L_step hzm hom hfm m b _)
  | .choice i ars alts, _, h => by
    rw [csel.eq_3] at h
    rcases hc : choose σ i ars with _ | k
    · rw [hc] at h; cases h
    · rw [hc] at h
      rw [rec2L_choice, pval_choice_some σ _ hc]
      exact sel2 σ hzm hom hfm m b h
  | .fail, _, h => nomatch h
  | .hole i, none, h => by
    rw [rec2L_hole, pval_choice_some σ _ (choose_zero (csel_hole_zero h))]
    exact Le.refl _
  | .hole i, some _, h => by
    obtain ⟨g, hg, rfl⟩ := csel_hole_succ h
    rw [rec2L_hole, pval_choice_some σ _ (choose_one hg)]
    exact Le.refl _
  | .guard g (.bind bs) x, _, h => by
    rw [csel.eq_6] at h
    rw [rec2L_guard, pval.eq_6]
    by_cases hc : (KicsLean.Constraint.bind bs).holds σ = true
    · rw [ite_eq_left hc] at h ⊢; exact sel2 σ hzm hom hfm m b h
    · rw [ite_eq_right hc] at h; cases h
  | .guard g (.atom a) x, _, h => by
    rw [csel.eq_7] at h
    rw [rec2L_guard, pval.eq_7]
    by_cases hc : a.truth σ = true
    · rw [ite_eq_left hc] at h ⊢; exact sel2 σ hzm hom hfm m b h
    · rw [ite_eq_right hc] at h; cases h
  | .cut, _, h => nomatch h

/-- **A step by two.** A term that selects `succ p`, with `p` selecting `y`: two levels of fuel up,
it covers what the recursion below a successor gives at `y`. -/
theorem sel2_two (σ : Valuation) (hzm : Refines tz) (hom : Refines to) (hfm : StepMono st) (m : Nat)
    {x p : KicsLean.N.L} {c : Option KicsLean.N.L} (h : csel σ x = some (some p))
    (h' : csel σ p = some c) :
    pval σ (rec2L tz to st m true (c.elim .zero .succ)) ⊑ pval σ (rec2L tz to st (m + 2) false x) := by
  refine (sel2 σ hzm hom hfm m true h').trans ?_
  rw [← rec2L_first]
  exact sel2 σ hzm hom hfm (m + 1) false h

end Sel

/-! ## Completeness -/

section Complete

open Cleap.Std (val)
open KicsLean (GTerm)
open PairCompleteF (CmpF Refines pval_mono)
open PairRec (StepMono)

variable {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}
  {tz to : Nat → KicsLean.N.L} {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}

/-- **The iteration, complete**, by induction on `Iter2`. -/
theorem iter2_cmp (X : List (List Nat)) {ρ : Env Γ} {z o : Tm Γ .nat}
    {f : Tm (.nat :: .nat :: Γ) .nat} (hτ : SuppEnv (X ++ R) τ)
    (hz : CmpF S (X ++ R) τ z tz) (hzm : Refines tz) (hzs : ∀ n, Supp (X ++ R) (tz n))
    (ho : CmpF S (X ++ R) τ o to) (hom : Refines to) (hos : ∀ n, Supp (X ++ R) (to n))
    (hf : ∀ p q, CmpF S (X ++ R) (.cons q (.cons p τ)) f fun n => st n p q)
    (hfs : ∀ n p q, Supp (X ++ R) p → Supp (X ++ R) q → Supp (X ++ R) (st n p q))
    (hfm : StepMono st) {u v : Val .nat} (hi : Iter2 ρ z o f u v) :
    ∀ (r : List Nat → GTerm) (x : KicsLean.N.L), RootsOK S r → Env.Le ρ (envOf (val r) τ) →
      Supp (X ++ R) x → u ⊑ pval (val r) x →
        ∃ n r', RootsOK S r' ∧ AgreeOn (X ++ R) r r' ∧ v ⊑ pval (val r') (rec2L tz to st n false x) := by
  induction hi with
  | bot => intro r _ hr _ _ _; exact ⟨0, r, hr, AgreeOn.refl _ r, .bot⟩
  | zero hzd =>
    intro r x hr hρ hx hux
    have hsel := csel_of_pval_zero _ (le_nzero_eq hux)
    obtain ⟨n, r', hr', ha, hle⟩ := hz hτ r ρ _ hr hρ hzd
    rw [csel_agree ha hx] at hsel
    refine ⟨n + 1, r', hr', ha, hle.trans (Le.trans ?_ (sel2 _ hzm hom hfm n false hsel))⟩
    show _ ⊑ pval _ (rec2L tz to st n false .zero)
    rw [rec2L_zero]; exact Le.refl _
  | one hod =>
    intro r x hr hρ hx hux
    obtain ⟨w, hw, hu'⟩ := le_succ_eq hux
    obtain ⟨p, hsel, hp⟩ := csel_of_pval_succ (AtomPaired.coherent_val r) hw
    have hsp : Supp (X ++ R) p := hx.csel hsel
    have hsel' := csel_of_pval_zero _ (le_nzero_eq (by rw [hp]; exact hu') : pval (val r) p = .nzero)
    obtain ⟨n, r', hr', ha, hle⟩ := ho hτ r ρ _ hr hρ hod
    rw [csel_agree ha hx] at hsel
    rw [csel_agree ha hsp] at hsel'
    refine ⟨n + 2, r', hr', ha, hle.trans (Le.trans ?_ (sel2_two _ hzm hom hfm n hsel hsel'))⟩
    show _ ⊑ pval _ (rec2L tz to st n true .zero)
    rw [rec2L_zero]; exact Le.refl _
  | @succ u' rs v' _ hfd ih =>
    intro r x hr hρ hx hux
    obtain ⟨w, hw, hu'⟩ := le_succ_eq hux
    obtain ⟨p, hsel, hp⟩ := csel_of_pval_succ (AtomPaired.coherent_val r) hw
    have hsp : Supp (X ++ R) p := hx.csel hsel
    obtain ⟨w', hw', hu''⟩ := le_succ_eq (by rw [hp]; exact hu' : Val.succ u' ⊑ pval (val r) p)
    obtain ⟨p', hsel', hp'⟩ := csel_of_pval_succ (AtomPaired.coherent_val r) hw'
    have hsp' : Supp (X ++ R) p' := hsp.csel hsel'
    obtain ⟨n₁, r₁, hr₁, ha₁, hle₁⟩ := ih r p' hr hρ hsp' (by rw [hp']; exact hu'')
    have hq : Supp (X ++ R) (rec2L tz to st n₁ false p') := Supp.rec2L hzs hos hfs n₁ hsp'
    have hρ₁ : Env.Le (.cons rs (.cons u' ρ))
        (envOf (val r₁) (.cons (rec2L tz to st n₁ false p') (.cons p' τ))) :=
      Env.Le.cons hle₁ (Env.Le.cons (by rw [← pval_agree ha₁ hsp', hp']; exact hu'')
        (by rw [← envOf_agree ha₁ hτ]; exact hρ))
    obtain ⟨n₂, r₂, hr₂, ha₂, hle₂⟩ :=
      hf p' (rec2L tz to st n₁ false p') ⟨hq, hsp', hτ⟩ r₁ _ _ hr₁ hρ₁ hfd
    have ha := ha₁.trans ha₂
    rw [csel_agree ha hx] at hsel
    rw [csel_agree ha hsp] at hsel'
    refine ⟨max n₁ n₂ + 2, r₂, hr₂, ha, hle₂.trans (Le.trans ?_ (sel2_two _ hzm hom hfm _ hsel hsel'))⟩
    show _ ⊑ pval _ (rec2L tz to st _ true (.succ p'))
    rw [rec2L_second]
    exact pval_mono _ (hfm p' (Nat.le_max_right _ _) (rec2L_mono hzm hom hfm (Nat.le_max_left _ _) _ p'))

/-- **Completeness of a recursion that steps by two.** The premises are those of
`PairRec.CmpF.recNat`, and the same three for the alternative at one. -/
theorem CmpF.rec2 (X : List (List Nat)) {s z o : Tm Γ .nat} {f : Tm (.nat :: .nat :: Γ) .nat}
    {ts : KicsLean.N.L} (hs : Cmp S R τ s ts) (hts : SuppEnv R τ → Supp (X ++ R) ts)
    (hz : CmpF S (X ++ R) τ z tz) (hzm : Refines tz)
    (hzs : SuppEnv R τ → ∀ n, Supp (X ++ R) (tz n))
    (ho : CmpF S (X ++ R) τ o to) (hom : Refines to)
    (hos : SuppEnv R τ → ∀ n, Supp (X ++ R) (to n))
    (hf : ∀ p q, CmpF S (X ++ R) (.cons q (.cons p τ)) f fun n => st n p q)
    (hfs : SuppEnv R τ → ∀ n p q, Supp (X ++ R) p → Supp (X ++ R) q → Supp (X ++ R) (st n p q))
    (hfm : StepMono st) : CmpF S R τ (.rec2 s z o f) fun n => rec2L tz to st n false ts := by
  intro hτ r ρ v hr hρ h
  obtain ⟨u, hu, hit⟩ := rec2_iff.mp h
  obtain ⟨r₁, hr₁, ha₁, hle₁⟩ := hs hτ r ρ u hr hρ hu
  have hρ₁ : Env.Le ρ (envOf (val r₁) τ) := by rw [← envOf_agree ha₁ hτ]; exact hρ
  obtain ⟨n, r₂, hr₂, ha₂, hle₂⟩ := iter2_cmp X (hτ.mono_append X) hz hzm (hzs hτ) ho hom (hos hτ)
    hf (hfs hτ) hfm hit r₁ ts hr₁ hρ₁ (hts hτ) hle₁
  exact ⟨n, r₂, hr₂, ha₁.trans ha₂.append_right, hle₂⟩

end Complete

/-! ## The generated pair of functions is the reference recursion -/

section Lifted

open Cleap.Std (N)

/-- **One level of a generated recursion with three alternatives**, by its defining equations: `G` on
the number, `A` below a successor. `k` and `ka` are their continuations at a narrowed hole. The
parameter `b` is passed on unchanged. -/
structure IsRec2P {P : Type} (G A : (P → N.L → N.L) → (P → N.L → N.L) → Nat → P → N.L → N.L)
    (z o : Nat → P → N.L) (st : Nat → P → N.L → N.L → N.L) : Prop where
  zero : ∀ k ka n b, G k ka n b .zero = z n b
  succ : ∀ k ka n b x, G k ka n b (.succ x) = A k ka n b x
  choice : ∀ k ka n b i ars alts,
    G k ka n b (.choice i ars alts) = KicsLean.NonDet.choice i ars fun j => G k ka n b (alts j)
  fail : ∀ k ka n b, G k ka n b .fail = KicsLean.NonDet.fail
  hole : ∀ k ka n b i, G k ka n b (.hole i) = N.L.narrow i (k b)
  guard : ∀ k ka n b g c x, G k ka n b (.guard g c x) = KicsLean.NonDet.guard g c (G k ka n b x)
  cut : ∀ k ka n b, G k ka n b .cut = KicsLean.NonDet.cut
  zeroA : ∀ k ka n b, A k ka n b .zero = o n b
  succA : ∀ k ka n b x, A k ka n b (.succ x) = st n b x (G k ka n b x)
  choiceA : ∀ k ka n b i ars alts,
    A k ka n b (.choice i ars alts) = KicsLean.NonDet.choice i ars fun j => A k ka n b (alts j)
  failA : ∀ k ka n b, A k ka n b .fail = KicsLean.NonDet.fail
  holeA : ∀ k ka n b i, A k ka n b (.hole i) = N.L.narrow i (ka b)
  guardA : ∀ k ka n b g c x, A k ka n b (.guard g c x) = KicsLean.NonDet.guard g c (A k ka n b x)
  cutA : ∀ k ka n b, A k ka n b .cut = KicsLean.NonDet.cut

/-- The fuel levels of such a recursion: each function's hole continues in that function. -/
structure IsRec2LP {P : Type} (L M : Nat → P → N.L → N.L)
    (G A : (P → N.L → N.L) → (P → N.L → N.L) → Nat → P → N.L → N.L) : Prop where
  zero : ∀ b x, L 0 b x = G (fun _ _ => KicsLean.NonDet.cut) (fun _ _ => KicsLean.NonDet.cut) 0 b x
  succ : ∀ n b x, L (n + 1) b x = G (fun p t => L n p t) (fun p t => M n p t) (n + 1) b x
  zeroA : ∀ b x, M 0 b x = A (fun _ _ => KicsLean.NonDet.cut) (fun _ _ => KicsLean.NonDet.cut) 0 b x
  succA : ∀ n b x, M (n + 1) b x = A (fun p t => L n p t) (fun p t => M n p t) (n + 1) b x

theorem toRef_narrow {i : ID} {k : N.L → N.L} {k' : KicsLean.N.L → KicsLean.N.L}
    (hk : ∀ t, (k t).toRef = k' t.toRef) : (N.L.narrow i k).toRef = KicsLean.N.L.narrow i k' := by
  unfold N.L.narrow KicsLean.N.L.narrow
  rw [Cleap.Tests.Milestone.toRef_hom.choice]
  congr 1; funext q
  rcases q with _ | _ | q
  · exact hk _
  · exact hk _
  · exact Cleap.Tests.Milestone.toRef_hom.fail

variable {P : Type} {G A : (P → N.L → N.L) → (P → N.L → N.L) → Nat → P → N.L → N.L}
  {z o : Nat → P → N.L} {st : Nat → P → N.L → N.L → N.L}
  {z' o' : Nat → P → KicsLean.N.L} {st' : Nat → P → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}

/-- One level, through `toRef`, for both functions at once. -/
theorem IsRec2P.toRefG (hG : IsRec2P G A z o st) (hz : ∀ n b, (z n b).toRef = z' n b)
    (ho : ∀ n b, (o n b).toRef = o' n b)
    (hst : ∀ n b p q, (st n b p q).toRef = st' n b p.toRef q.toRef)
    (k ka : P → N.L → N.L) (k' : Bool → KicsLean.N.L → KicsLean.N.L) (n : Nat) (b : P)
    (hk : ∀ t, (k b t).toRef = k' false t.toRef) (hka : ∀ t, (ka b t).toRef = k' true t.toRef) :
    ∀ x : N.L, (G k ka n b x).toRef = rec2G k' (z' n b) (o' n b) (st' n b) x.toRef false ∧
      (A k ka n b x).toRef = rec2G k' (z' n b) (o' n b) (st' n b) x.toRef true
  | .zero => ⟨by rw [hG.zero]; exact hz n b, by rw [hG.zeroA]; exact ho n b⟩
  | .succ p => by
    have ih := IsRec2P.toRefG hG hz ho hst k ka k' n b hk hka p
    exact ⟨by rw [hG.succ, ih.2]; rfl, by rw [hG.succA, hst, ih.1]; rfl⟩
  | .choice i ars alts => by
    constructor
    · rw [hG.choice, Cleap.Tests.Milestone.toRef_hom.choice]
      show KicsLean.NonDet.choice i ars _ = KicsLean.NonDet.choice i ars _
      congr 1; funext j; exact (IsRec2P.toRefG hG hz ho hst k ka k' n b hk hka (alts j)).1
    · rw [hG.choiceA, Cleap.Tests.Milestone.toRef_hom.choice]
      show KicsLean.NonDet.choice i ars _ = KicsLean.NonDet.choice i ars _
      congr 1; funext j; exact (IsRec2P.toRefG hG hz ho hst k ka k' n b hk hka (alts j)).2
  | .fail => ⟨by rw [hG.fail]; exact Cleap.Tests.Milestone.toRef_hom.fail,
      by rw [hG.failA]; exact Cleap.Tests.Milestone.toRef_hom.fail⟩
  | .hole i => ⟨by rw [hG.hole]; exact toRef_narrow hk, by rw [hG.holeA]; exact toRef_narrow hka⟩
  | .guard g c x => by
    have ih := IsRec2P.toRefG hG hz ho hst k ka k' n b hk hka x
    exact ⟨by rw [hG.guard, Cleap.Tests.Milestone.toRef_hom.guard, ih.1]; rfl,
      by rw [hG.guardA, Cleap.Tests.Milestone.toRef_hom.guard, ih.2]; rfl⟩
  | .cut => ⟨by rw [hG.cut]; exact Cleap.Tests.Milestone.toRef_hom.cut,
      by rw [hG.cutA]; exact Cleap.Tests.Milestone.toRef_hom.cut⟩

/-- **A generated recursion with three alternatives is the reference recursion** through `toRef`: both
functions, by induction on the fuel. -/
theorem IsRec2P.toRefB {L M : Nat → P → N.L → N.L} (hL : IsRec2LP L M G A) (hG : IsRec2P G A z o st)
    (hz : ∀ n b, (z n b).toRef = z' n b) (ho : ∀ n b, (o n b).toRef = o' n b)
    (hst : ∀ n b p q, (st n b p q).toRef = st' n b p.toRef q.toRef) (b : P) : ∀ (n : Nat) (x : N.L),
    (L n b x).toRef = rec2L (fun n => z' n b) (fun n => o' n b) (fun n => st' n b) n false x.toRef ∧
      (M n b x).toRef = rec2L (fun n => z' n b) (fun n => o' n b) (fun n => st' n b) n true x.toRef
  | 0, x => by
    rw [hL.zero, hL.zeroA]
    exact hG.toRefG hz ho hst _ _ (fun _ _ => .cut) 0 b
      (fun _ => Cleap.Tests.Milestone.toRef_hom.cut) (fun _ => Cleap.Tests.Milestone.toRef_hom.cut) x
  | n + 1, x => by
    rw [hL.succ, hL.succA]
    exact hG.toRefG hz ho hst _ _ _ (n + 1) b (fun t => (IsRec2P.toRefB hL hG hz ho hst b n t).1)
      (fun t => (IsRec2P.toRefB hL hG hz ho hst b n t).2) x

/-- **The function on the number**, which is what a program calls. -/
theorem IsRec2P.toRef {L M : Nat → P → N.L → N.L} (hL : IsRec2LP L M G A) (hG : IsRec2P G A z o st)
    (hz : ∀ n b, (z n b).toRef = z' n b) (ho : ∀ n b, (o n b).toRef = o' n b)
    (hst : ∀ n b p q, (st n b p q).toRef = st' n b p.toRef q.toRef) (n : Nat) (b : P) (x : N.L) :
    (L n b x).toRef = rec2L (fun n => z' n b) (fun n => o' n b) (fun n => st' n b) n false x.toRef :=
  (IsRec2P.toRefB hL hG hz ho hst b n x).1

end Lifted

/-! ## Pins -/

/-- info: 'Cleap.Bridge.A8RecTwo.Snd.rec2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Snd.rec2
/-- info: 'Cleap.Bridge.A8RecTwo.CmpF.rec2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CmpF.rec2
/-- info: 'Cleap.Bridge.A8RecTwo.IsRec2P.toRef' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms IsRec2P.toRef
/-- info: 'Cleap.Bridge.A8RecTwo.rec2L_mono_all' does not depend on any axioms -/
#guard_msgs in #print axioms rec2L_mono_all
/-- info: 'Cleap.Bridge.A8RecTwo.rec2L_noAtom' does not depend on any axioms -/
#guard_msgs in #print axioms rec2L_noAtom

end Cleap.Bridge.A8RecTwo
