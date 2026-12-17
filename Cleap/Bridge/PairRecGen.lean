import Cleap.Bridge.PairRec
import Cleap.Bridge.AtomPairedGen
import Cleap.Bridge.V2Regressions

/-!
# Cleap.Bridge.PairRecGen: a recursive query paired from the rules (step V2.2, V3, V4)

doc/TASK-V2.md. A generated structural recursion on a number (`f.G`, `f.L`) reaches the
reference recursion `PairRec.recL` through `toRef`, given its defining equations, each by `rfl`
(`IsRecG`, `IsRecL`, as `IsCaseG`/`IsCaseL` do for matchers in step N4).

* `add_toRef`: `Constraints.add` is `recL` with the second argument as the zero branch.
* `mixG_toRef`: T2's `mixG` is `recL` whose step calls `add` at the same fuel.
* **`mixQ_paired`** (V4 on T2's query, Fable's choice; `sumTo` waits for V2.3, because its
  source uses `=:=` on a compound term): the joint pairing of `mixG (one ? two)` with the
  source `mixT`, built only from the per-former rules (`Snd.recNat`, `CmpF.recNat`) and
  `paired_ofF`. Its answers are exactly 1 and 3 (`mix_obs`), so the two mixed histories of T2
  are excluded by the rules, not by computation.
-/

namespace Cleap.Bridge.PairRecGen

open Cleap.Source (Obs Val Tm Total Derives Env Var Le)
open KicsLean (Valuation Coherent ID)
open Cleap.Tests (N)
open Cleap.Tests.AtomSurface
open PVal PairSound PairComplete PairCompleteF PairRec
open Cleap.Bridge.AtomPairedGen (toRef_choice2 s₀)
open Cleap.Bridge.V2Regressions

/-! ## Generic transport -/

/-- The defining equations of one level of a generated structural recursion on a number, with
zero branch `z n` and step `st n p q` (predecessor `p`, recursive result `q`) at level `n`. -/
structure IsRecG (G : (N.L → N.L) → Nat → N.L → N.L) (z : Nat → N.L)
    (st : Nat → N.L → N.L → N.L) : Prop where
  zero : ∀ k n, G k n .zero = z n
  succ : ∀ k n p, G k n (.succ p) = st n p (G k n p)
  choice : ∀ k n i ars alts,
    G k n (.choice i ars alts) = KicsLean.NonDet.choice i ars fun j => G k n (alts j)
  fail : ∀ k n, G k n .fail = KicsLean.NonDet.fail
  hole : ∀ k n i, G k n (.hole i) = N.L.narrow i k
  guard : ∀ k n g c x, G k n (.guard g c x) = KicsLean.NonDet.guard g c (G k n x)
  cut : ∀ k n, G k n .cut = KicsLean.NonDet.cut

/-- The fuel levels of a generated recursion. -/
structure IsRecL (L : Nat → N.L → N.L) (G : (N.L → N.L) → Nat → N.L → N.L) : Prop where
  zero : ∀ x, L 0 x = G (fun _ => KicsLean.NonDet.cut) 0 x
  succ : ∀ n x, L (n + 1) x = G (fun t => L n t) (n + 1) x

theorem IsRecG.toRef {G : (N.L → N.L) → Nat → N.L → N.L} {z : Nat → N.L}
    {st : Nat → N.L → N.L → N.L} (hG : IsRecG G z st) {z' : Nat → KicsLean.N.L}
    {st' : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hz : ∀ n, (z n).toRef = z' n) (hst : ∀ n p q, (st n p q).toRef = st' n p.toRef q.toRef)
    (k : N.L → N.L) (k' : KicsLean.N.L → KicsLean.N.L) (hk : ∀ t, (k t).toRef = k' t.toRef)
    (n : Nat) : ∀ x : N.L, (G k n x).toRef = recG k' (z' n) (st' n) x.toRef
  | .zero => by rw [hG.zero]; exact hz n
  | .succ p => by
    rw [hG.succ, hst, IsRecG.toRef hG hz hst k k' hk n p]; rfl
  | .choice i ars alts => by
    rw [hG.choice, Cleap.Tests.Milestone.toRef_hom.choice]
    show KicsLean.NonDet.choice i ars _ = KicsLean.NonDet.choice i ars _
    congr 1; funext j; exact IsRecG.toRef hG hz hst k k' hk n (alts j)
  | .fail => by rw [hG.fail]; exact Cleap.Tests.Milestone.toRef_hom.fail
  | .hole i => by
    rw [hG.hole]
    show (N.L.narrow i k).toRef = KicsLean.N.L.narrow i k'
    unfold N.L.narrow KicsLean.N.L.narrow
    rw [Cleap.Tests.Milestone.toRef_hom.choice]
    congr 1; funext q
    rcases q with _ | _ | q
    · exact hk _
    · exact hk _
    · exact Cleap.Tests.Milestone.toRef_hom.fail
  | .guard g c x => by
    rw [hG.guard, Cleap.Tests.Milestone.toRef_hom.guard, IsRecG.toRef hG hz hst k k' hk n x]; rfl
  | .cut => by rw [hG.cut]; exact Cleap.Tests.Milestone.toRef_hom.cut

/-- **A generated recursion is the reference recursion** through `toRef`. -/
theorem IsRecL.toRef {L : Nat → N.L → N.L} {G : (N.L → N.L) → Nat → N.L → N.L}
    {z : Nat → N.L} {st : Nat → N.L → N.L → N.L} (hL : IsRecL L G) (hG : IsRecG G z st)
    {z' : Nat → KicsLean.N.L} {st' : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hz : ∀ n, (z n).toRef = z' n) (hst : ∀ n p q, (st n p q).toRef = st' n p.toRef q.toRef) :
    ∀ (n : Nat) (x : N.L), (L n x).toRef = recL z' st' n x.toRef
  | 0, x => by
    rw [hL.zero]
    exact hG.toRef hz hst _ _ (fun _ => Cleap.Tests.Milestone.toRef_hom.cut) 0 x
  | n + 1, x => by
    rw [hL.succ]
    exact hG.toRef hz hst _ _ (fun t => IsRecL.toRef hL hG hz hst n t) (n + 1) x

/-! ## `add` and `mixG` -/

/-- The reference `add`: recursion on the first argument, the second as the zero branch. -/
def addR (n : Nat) (p q : KicsLean.N.L) : KicsLean.N.L :=
  recL (fun _ => q) (fun _ _ r => .succ r) n p

/-- One level of `add` at a fixed second argument. -/
abbrev addG (b : N.L) (k : N.L → N.L) (n : Nat) (a : N.L) : N.L :=
  Cleap.Tests.Constraints.add.G (fun _ => k) n b a

theorem add_rec (b : N.L) : IsRecG (addG b) (fun _ => b) (fun _ _ r => .succ r) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩

/-- One level of `add` reads its continuation only at the second argument. -/
theorem addG_congr (b : N.L) {k₁ k₂ : N.L → N.L → N.L} (hk : k₁ b = k₂ b) (n : Nat) :
    ∀ a, Cleap.Tests.Constraints.add.G k₁ n b a = Cleap.Tests.Constraints.add.G k₂ n b a
  | .zero => rfl
  | .succ p => congrArg N.L.succ (addG_congr b hk n p)
  | .choice i ars alts => by
    show KicsLean.NonDet.choice i ars _ = KicsLean.NonDet.choice i ars _
    congr 1; funext j; exact addG_congr b hk n (alts j)
  | .fail => rfl
  | .hole i => by
    show N.L.narrow i (k₁ b) = N.L.narrow i (k₂ b)
    rw [hk]
  | .guard g c x => by
    show KicsLean.NonDet.guard g c _ = KicsLean.NonDet.guard g c _
    rw [addG_congr b hk n x]
  | .cut => rfl

theorem add_recL (b : N.L) : IsRecL (fun n a => Cleap.Tests.Constraints.add.L n a b) (addG b) :=
  ⟨fun _ => rfl, fun n x => by
    show Cleap.Tests.Constraints.add.G (fun p t => Cleap.Tests.Constraints.add.L n t p) (n + 1) b x = _
    exact addG_congr b (k₁ := fun p t => Cleap.Tests.Constraints.add.L n t p)
      (k₂ := fun _ t => Cleap.Tests.Constraints.add.L n t b) rfl _ x⟩

theorem add_toRef (n : Nat) (a b : N.L) :
    (Cleap.Tests.Constraints.add.L n a b).toRef = addR n a.toRef b.toRef :=
  (add_recL b).toRef (add_rec b) (fun _ => rfl) (fun _ _ _ => rfl) n a

/-- The reference step of `mixG`: the successor of `add` at the same level. -/
def mixSt (n : Nat) (p q : KicsLean.N.L) : KicsLean.N.L := .succ (addR n p q)

theorem mixG_rec : IsRecG mixG.G (fun _ => .zero)
    (fun n p q => .succ (Cleap.Tests.Constraints.add.L n p q)) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem mixG_recL : IsRecL mixG.L mixG.G := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem mixG_toRef (n : Nat) (x : N.L) :
    (mixG.L n x).toRef = recL (fun _ => .zero) mixSt n x.toRef :=
  mixG_recL.toRef mixG_rec (fun _ => rfl)
    (fun n p q => by
      show KicsLean.N.L.succ (Cleap.Tests.Constraints.add.L n p q).toRef = _
      rw [add_toRef]; rfl) n x

/-! ## Monotonicity and supports of the steps -/

theorem addR_mono {n m : Nat} (hnm : n ≤ m) (p : KicsLean.N.L) {q q' : KicsLean.N.L}
    (hq : KicsLean.N.L.Approx q q') : KicsLean.N.L.Approx (addR n p q) (addR m p q') := by
  have h₁ : ∀ k x, KicsLean.N.L.Approx (recL (fun _ => q) (fun _ _ r => .succ r) k x)
      (recL (fun _ => q') (fun _ _ r => .succ r) k x) := by
    intro k
    induction k with
    | zero => exact recG_mono (fun _ => .cut _) hq (fun _ _ _ h => .succ h)
    | succ k ih => exact recG_mono (ih ·) hq (fun _ _ _ h => .succ h)
  exact (h₁ n p).trans (recL_mono (fun _ => KicsLean.N.L.Approx.refl _)
    (fun {_ _} _ {_ _} _ hq => .succ hq) hnm p)

theorem mixSt_mono : StepMono mixSt := fun {_ _} p {_ _} hnm hq => .succ (addR_mono hnm p hq)

theorem Supp.addR {R : List (List Nat)} (n : Nat) {p q : KicsLean.N.L} (hp : Supp R p)
    (hq : Supp R q) : Supp R (addR n p q) :=
  Supp.recL (fun _ => hq) (fun _ _ _ _ h => .succ h) n hp

/-! ## The source step against the reference step -/

variable {Γ : Cleap.Source.Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)}

theorem CmpF.succ {τ : TEnv Γ} {e : Tm Γ .nat} {T : Nat → KicsLean.N.L} (h : CmpF S R τ e T) :
    CmpF S R τ (.succ e) fun n => .succ (T n) := by
  intro hτ r ρ v hr hρ hd
  rcases Derives.succ_iff.mp hd with rfl | ⟨u, rfl, hu⟩
  · exact ⟨0, r, hr, AgreeOn.refl R r, .bot⟩
  · obtain ⟨n, r', hr', ha, hle⟩ := h hτ r ρ u hr hρ hu
    exact ⟨n, r', hr', ha, .succ hle⟩

/-- `add` in the source against `addR`: a recursion whose scrutinee is the variable bound to
`p` and whose zero branch is the variable bound to `q`. -/
theorem add_cmpF {τ : TEnv Γ} (p q : KicsLean.N.L) :
    CmpF S R (.cons q (.cons p τ)) (Tm.add (Cleap.Source.Unknowns.v1) (Cleap.Source.Examples.v0))
      fun n => addR n p q :=
  CmpF.recNat [] (Cmp.var (.there .here)) (fun h => h.2.1)
    (Cmp.toF (T := fun _ => q) (n := 0) (Cmp.var .here)) (fun _ => KicsLean.N.L.Approx.refl _)
    (fun h _ => h.1)
    (fun _ q' => CmpF.succ (Cmp.toF (T := fun _ => q') (n := 0) (Cmp.var .here)))
    (fun _ _ _ _ _ h => .succ h) (fun {_ _} _ {_ _} _ hq => .succ hq)

/-- The source step against `mixSt`. -/
theorem step_cmpF {τ : TEnv Γ} (p q : KicsLean.N.L) :
    CmpF S R (.cons q (.cons p τ)) stepT fun n => mixSt n p q :=
  CmpF.succ (add_cmpF p q)

/-- The source `add` is sound for `addR`, at every fuel. -/
theorem add_snd {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} (n : Nat) (p q : KicsLean.N.L) :
    Snd σ (.cons (pval σ q) (.cons (pval σ p) ρ))
      (Tm.add (Cleap.Source.Unknowns.v1) (Cleap.Source.Examples.v0)) (addR n p q) :=
  Snd.recNat hσ n (Snd.var rfl) (fun _ => Snd.var rfl) (fun _ _ _ => Snd.succ (Snd.var rfl))

/-! ## V4 on T2: `mixG (one ? two)` paired from the rules -/

/-- The scrutinee: the choice at root `[0]` between one and two. -/
abbrev mixS : KicsLean.N.L :=
  Cleap.choice2 (.prog [0]) (fun _ => .succ .zero) fun _ => .succ (.succ .zero)

theorem mixQ_toRef (n : Nat) : (mixQ.L n s₀).toRef = recL (fun _ => .zero) mixSt n mixS := by
  simp only [mixQ.L, mixG_toRef, toRef_choice2]; rfl

theorem mixS_supp : Supp [[0]] mixS :=
  .choice (by decide) fun
    | 0 => .succ .zero
    | 1 => .succ (.succ .zero)
    | _ + 2 => .fail

/-- **V4, soundness half**, from `Snd.recNat`. -/
theorem mixQ_snd (n : Nat) (σ : Valuation) (hσ : Coherent σ) :
    Snd σ .nil mixT (mixQ.L n s₀).toRef := by
  rw [mixQ_toRef]
  exact Snd.recNat hσ n (Snd.choice (Snd.succ Snd.nzero) (Snd.succ (Snd.succ Snd.nzero)))
    (fun _ => Snd.nzero) (fun n p q => Snd.succ (add_snd hσ n p q))

/-- **V4, completeness half**, from `CmpF.recNat`, with the fuel chosen per derivation. -/
theorem mixQ_cmpF : CmpF mixQ.ctx [] .nil mixT fun n => (mixQ.L n s₀).toRef := by
  have e : (fun n => (mixQ.L n s₀).toRef) = fun n => recL (fun _ => .zero) mixSt n mixS :=
    funext mixQ_toRef
  rw [e]
  exact CmpF.recNat [[0]]
    (Cmp.choice (c := [0]) rfl (by decide) (Cmp.succ Cmp.nzero) (Cmp.succ (Cmp.succ Cmp.nzero)))
    (fun _ => mixS_supp) (Cmp.toF (T := fun _ => .zero) (n := 0) Cmp.nzero)
    (fun _ => KicsLean.N.L.Approx.refl _) (fun _ _ => .zero) step_cmpF
    (fun _ n _ _ hp hq => .succ (Supp.addR n hp hq)) mixSt_mono

/-- **V4 on T2: the joint pairing of `mixQ`, from the rules.** The generated recursion answers
exactly what the source recursion observes: 1 and 3, never a mixed history. -/
theorem mixQ_paired : AtomPaired.SourceLevelA mixQ.ctx mixT AtomPaired.encNat
    fun n s => (mixQ.L n s).toRef :=
  paired_ofF (fun n σ hσ => mixQ_snd n σ hσ) mixQ_cmpF (by natOnly_tac mixQ.ctx mixQ.ctxR)

/-! ## V7: a recursive mutant -/

/-- A step that reuses the recursive result of another branch: the recursion's result comes
from an independent copy of the scrutinee's choice. -/
@[logic] def mixGM : N → N → N
  | .zero, _ => .zero
  | .succ p, .zero => .succ p
  | .succ p, .succ q => .succ (Cleap.Tests.Constraints.add p (mixG q))

/-- `mixQ` with the scrutinee's choice duplicated, one copy for the predecessor and one for the
recursive result. -/
@[logic] def mixQM : N :=
  mixGM (N.succ N.zero <|> N.succ (N.succ N.zero)) (N.succ N.zero <|> N.succ (N.succ N.zero))

/-- The mixed history: predecessor 0 (from one), recursive result `mixG 1 = 1` (from two),
answer 2. -/
theorem mixQM_answers_two :
    KicsLean.answersA mixQM.ctx (fun n s => (mixQM.L n s).toRef) 2 :=
  ⟨6, val (upd (fun _ => gn 0) [1] (.app 1 [])), AtomPaired.coherent_val _,
    wellTyped_val ((rootsOK_zero (by natOnly_tac mixQM.ctx mixQM.ctxR)).upd_branch rfl _),
    by decide +kernel⟩

/-- **V7.** The mutant does not pair with T2's source: it answers the mixed value 2. -/
theorem mixQM_unpaired : ¬ AtomPaired.SourceLevelA mixQM.ctx mixT AtomPaired.encNat
    fun n s => (mixQM.L n s).toRef := fun h =>
  mix_unmixed (by rw [← encNat_eq]; exact (h 2).mpr mixQM_answers_two)

/-! ## Pins -/

/-- info: 'Cleap.Bridge.PairRecGen.mixG_toRef' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms mixG_toRef
/-- info: 'Cleap.Bridge.PairRecGen.mixQ_paired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mixQ_paired
/-- info: 'Cleap.Bridge.PairRecGen.mixQM_unpaired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mixQM_unpaired

end Cleap.Bridge.PairRecGen
