import Cleap.Bridge.PairRec
import Cleap.Bridge.PairCase
import Cleap.Std.Add
import Cleap.Source.Recursion

/-!
# Cleap.Bridge.PairRecRules: a generated recursion reaches the reference recursion (step E3.2)

doc/TASK-E3.md H1, H4, H5: the generic transport of step V2.2 and the rules for the addition the
generator's recursive pairings use, moved out of the example module `Cleap.Bridge.PairRecGen`
(where they were proved beside T2's `mixG`). The declarations keep their names (H3): their
namespace `Cleap.Bridge.PairRecGen` doesn't match this module's path (REPORT-E3 lists them).

* `IsRecG`, `IsRecL`, `IsRecG.toRef`, `IsRecL.toRef`: a generated structural recursion on a number
  (`f.G`, `f.L`) reaches `PairRec.recL` through `toRef`, given its defining equations.
* `addR` and its rules (`add_toRef`, `addR_mono`, `Supp.addR`, `add_cmpF`, `add_snd`): the reference
  `add` of `Cleap.Tests.Constraints.add` (`Cleap.Std.Add`), H5.
* `CmpF.succ`: the source successor against the reference one.
-/

namespace Cleap.Bridge.PairRecGen

open Cleap.Source (Obs Val Tm Total Derives Env Var Le)
open KicsLean (Valuation Coherent ID)
open Cleap.Tests (N)
open Cleap.Tests.AtomSurface
open PVal PairSound PairComplete PairCompleteF PairRec
open Cleap.Bridge.AtomPairedGen (toRef_choice2 s₀)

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

/-! ## A recursion with a supply (step V10.1)

doc/TASK-V10.md H1. A recursion whose step allocates is lifted with a supply: one level `f.G`
takes the continuation at a supply, the fuel, the supply, the fixed parameter and the scrutinee;
the successor branch passes `site 0 s` to the recursive call and the step draws from `s` (its
choice at `site 1 s`); a narrowed hole continues at the same supply. `IsRecGS`/`IsRecLS` state
these equations, as `IsRecP`/`IsRecLP` do without a supply; `IsRecLS.toRef`
(`Cleap.Bridge.RecLSLift`) turns them into the equation with the model `AllocRec.recLS`.

The zero branch does not take the supply (`zero`): a base case that allocates has no `IsRecGS`
proof, and the generated proof refuses it by name (H8). -/

/-- The defining equations of one level of a generated recursion **with a supply** and one fixed
parameter: zero branch `z n b` (no supply), step `st n s b p q` at supply `s`, recursive call at
`site 0 s`. -/
structure IsRecGS {P : Type}
    (G : (KicsLean.Supply → P → N.L → N.L) → Nat → KicsLean.Supply → P → N.L → N.L)
    (z : Nat → P → N.L) (st : Nat → KicsLean.Supply → P → N.L → N.L → N.L) : Prop where
  zero : ∀ k n s b, G k n s b .zero = z n b
  succ : ∀ k n s b x, G k n s b (.succ x) = st n s b x (G k n (Cleap.Supply.site 0 s) b x)
  choice : ∀ k n s b i ars alts,
    G k n s b (.choice i ars alts) = KicsLean.NonDet.choice i ars fun j => G k n s b (alts j)
  fail : ∀ k n s b, G k n s b .fail = KicsLean.NonDet.fail
  hole : ∀ k n s b i, G k n s b (.hole i) = N.L.narrow i (k s b)
  guard : ∀ k n s b g c x, G k n s b (.guard g c x) = KicsLean.NonDet.guard g c (G k n s b x)
  cut : ∀ k n s b, G k n s b .cut = KicsLean.NonDet.cut

/-- **`IsRecLS`, beside `IsRecL`**: the fuel levels of a generated recursion with a supply. The
recursive call keeps the parameter; the continuation is the previous level at the supply it is
given. -/
structure IsRecLS {P : Type} (L : Nat → KicsLean.Supply → P → N.L → N.L)
    (G : (KicsLean.Supply → P → N.L → N.L) → Nat → KicsLean.Supply → P → N.L → N.L) : Prop where
  zero : ∀ s b x, L 0 s b x = G (fun _ _ _ => KicsLean.NonDet.cut) 0 s b x
  succ : ∀ n s b x, L (n + 1) s b x = G (fun s p t => L n s p t) (n + 1) s b x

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

/-- The source `add` is sound for `addR`, at every fuel. -/
theorem add_snd {σ : Valuation} (hσ : Coherent σ) {ρ : Env Γ} (n : Nat) (p q : KicsLean.N.L) :
    Snd σ (.cons (pval σ q) (.cons (pval σ p) ρ))
      (Tm.add (Cleap.Source.Unknowns.v1) (Cleap.Source.Examples.v0)) (addR n p q) :=
  Snd.recNat hσ n (Snd.var rfl) (fun _ => Snd.var rfl) (fun _ _ _ => Snd.succ (Snd.var rfl))

end Cleap.Bridge.PairRecGen
