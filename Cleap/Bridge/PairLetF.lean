import Cleap.Bridge.PairChecked
import Cleap.Bridge.PairRecRules
library_module bridge

/-!
# Cleap.Bridge.PairLetF: a `let` rule for a bound term that depends on fuel (step V3.1)

doc/TASK-V3.md, Y1–Y4, G1, G2. `PairChecked.CmpF.let_` takes the bound term's completeness as
`Cmp`, at one target term `t₁`, and the body's at a family over that one term. A call reads as a
chain of `let`s (step B2), and the bound term of a call such as `add a (add b b)` is a recursion
whose target is a family `A` indexed by fuel; the target of the whole `let` at fuel `k` is
`B k (A k)`, the body at fuel `k` over the bound term at fuel `k` (the lifter shares one fuel).

Completeness gives a fuel `i` for the bound term and then, over `A i`, a fuel `j` for the body: a
result at `B j (A i)`. Monotonicity of the body in its own fuel reaches `B k (A i)` and stops, so
the rule takes the step from `B j (A i)` to some `B k (A k)` as a premise (Y2):

* **`LetCmp S A B`** (Y2): under every well-typed root assignment, every `B j (A i)` is below some
  `B k (A k)`. It is stated on the valuation the rule ends with and on approximate values, which is
  all the proof uses (L24); `LetCmp.of_mono` derives it from term-level monotonicity of `A` in fuel
  and of `B` in fuel and argument, at `k = max i j`, so a lift that decrements fuel inside `B` is
  covered as long as `B` stays monotone.
* **G1, `CmpF.letF`**: `CmpF` of `e₁` over `A`, a uniform support for every `A i` (Y3), and the
  body's `CmpF` over each `A i` at `fun j => B j (A i)` give `CmpF` of `let e₁ e₂` at
  `fun k => B k (A k)`. **`CmpF.let_ofF`** recovers `PairChecked.CmpF.let_` at a constant family,
  with no monotonicity.
* **G2, `Snd.letF`**: `Snd.let_` already serves a family at every fuel, since soundness is stated
  per fuel; the corollary only names it.
* **Y4, `CmpF.letDrop`, `Snd.letDrop`**: a body that does not demand its variable (`Demandless`)
  pairs with no premise at all on the bound term, which is bound to `cut` on both sides: the
  source `let` does not force it and nothing in the target reads it.
* `recL_mono_arg`, `addR_mono₂`: the reference recursion is monotone in its scrutinee too, which
  the comparison needs when the bound term is the recursion's scrutinee (`g (add b b)`).
-/

namespace Cleap.Bridge

namespace PairLetF

open Cleap.Source (Val Total Tm Derives Env Var Ctx Obs Le)
open KicsLean (Valuation Coherent GTerm)
open KicsLean.N.L (Approx)
open Cleap.Std (val)
open PVal PairSound PairComplete PairCompleteF PairRec PairRecGen

variable {Γ : Ctx} {S : KicsLean.TypingCtx} {R : List (List Nat)} {τ : TEnv Γ}

/-! ## Y2: the comparison -/

/-- **Y2, the comparison the rule needs.** Under every well-typed root assignment, the body at
fuel `j` over the bound term at fuel `i` is below the target at some fuel `k`. -/
def LetCmp (S : KicsLean.TypingCtx) (A : Nat → KicsLean.N.L)
    (B : Nat → KicsLean.N.L → KicsLean.N.L) : Prop :=
  ∀ r : List Nat → GTerm, RootsOK S r → ∀ i j : Nat,
    ∃ k, pval (val r) (B j (A i)) ⊑ pval (val r) (B k (A k))

/-- A body monotone in its fuel and its argument, in the term order. -/
def BodyMono (B : Nat → KicsLean.N.L → KicsLean.N.L) : Prop :=
  ∀ {j k : Nat} {x y : KicsLean.N.L}, j ≤ k → Approx x y → Approx (B j x) (B k y)

/-- **Y2 from monotonicity**: a refining bound family and a monotone body give the comparison at
`k = max i j`, under every valuation. -/
theorem LetCmp.of_mono {A : Nat → KicsLean.N.L} {B : Nat → KicsLean.N.L → KicsLean.N.L}
    (hA : Refines A) (hB : BodyMono B) : LetCmp S A B :=
  fun _ _ i j => ⟨max i j, pval_mono _ (hB (Nat.le_max_right i j) (hA (Nat.le_max_left i j)))⟩

/-- A body that ignores its fuel's link to the bound term: the comparison holds at `k = j` when
the family is constant. -/
theorem LetCmp.const (t₁ : KicsLean.N.L) (T : Nat → KicsLean.N.L) :
    LetCmp S (fun _ => t₁) (fun j _ => T j) :=
  fun _ _ _ j => ⟨j, Le.refl _⟩

/-! ## G1: the refining `let` rule -/

/-- **G1, `CmpF.letF`.** The bound term is complete over a family `A`, every member of which reads
only `X ++ R` (Y3, uniform disjoint support: the body's footprint lies outside it); the body is
complete over each `A i` at the family `fun j => B j (A i)`; and the comparison of Y2 holds.
Then the `let` is complete at `fun k => B k (A k)`. The bound term is evaluated once in the source
(`Derives.let_iff`) and bound once in the target environment (Y4): the body's environment holds
`A i`, not a copy per use. -/
theorem CmpF.letF (X : List (List Nat)) {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat}
    {A : Nat → KicsLean.N.L} {B : Nat → KicsLean.N.L → KicsLean.N.L}
    (h₁ : CmpF S R τ e₁ A) (hs : SuppEnv R τ → ∀ i, Supp (X ++ R) (A i))
    (h₂ : ∀ i, CmpF S (X ++ R) (.cons (A i) τ) e₂ fun j => B j (A i))
    (hc : LetCmp S A B) : CmpF S R τ (.let_ e₁ e₂) fun k => B k (A k) := by
  intro hτ r ρ v hr hρ h
  obtain ⟨u, hu, hv⟩ := Derives.let_iff.mp h
  obtain ⟨i, r₁, hr₁, ha₁, hle₁⟩ := h₁ hτ r ρ u hr hρ hu
  have hρ₁ : Env.Le (.cons u ρ) (envOf (val r₁) (.cons (A i) τ)) :=
    Env.Le.cons hle₁ (by rw [← envOf_agree ha₁ hτ]; exact hρ)
  obtain ⟨j, r₂, hr₂, ha₂, hle₂⟩ := h₂ i ⟨hs hτ i, hτ.mono_append X⟩ r₁ _ v hr₁ hρ₁ hv
  obtain ⟨k, hk⟩ := hc r₂ hr₂ i j
  exact ⟨k, r₂, hr₂, ha₁.trans ha₂.append_right, Le.trans hle₂ hk⟩

/-- **G1, the constant family.** `PairChecked.CmpF.let_` is the special case of a bound term at one
fuel, with no monotonicity. -/
theorem CmpF.let_ofF (X : List (List Nat)) {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat}
    {t₁ : KicsLean.N.L} {T : Nat → KicsLean.N.L} (h₁ : Cmp S R τ e₁ t₁) (hs : Supp (X ++ R) t₁)
    (h₂ : CmpF S (X ++ R) (.cons t₁ τ) e₂ T) : CmpF S R τ (.let_ e₁ e₂) T :=
  CmpF.letF (A := fun _ => t₁) (B := fun j _ => T j) X (Cmp.toF (n := 0) h₁) (fun _ _ => hs)
    (fun _ => h₂) (LetCmp.const t₁ T)

/-- The two statements agree: the rule of step V2 is recovered literally. -/
theorem CmpF.let_ofF_eq (X : List (List Nat)) {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat}
    {t₁ : KicsLean.N.L} {T : Nat → KicsLean.N.L} (h₁ : Cmp S R τ e₁ t₁) (hs : Supp (X ++ R) t₁)
    (h₂ : CmpF S (X ++ R) (.cons t₁ τ) e₂ T) :
    CmpF.let_ofF X h₁ hs h₂ = PairChecked.CmpF.let_ X h₁ hs h₂ := rfl

/-! ## G2: soundness over a family -/

/-- **G2.** Soundness is stated per fuel, so `Snd.let_` serves the family at every fuel: the bound
term at fuel `k` and the body at fuel `k` over it. -/
theorem Snd.letF {σ : Valuation} {ρ : Env Γ} {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat}
    {A : Nat → KicsLean.N.L} {B : Nat → KicsLean.N.L → KicsLean.N.L}
    (h₁ : ∀ k, Snd σ ρ e₁ (A k)) (h₂ : ∀ k, Snd σ (.cons (pval σ (A k)) ρ) e₂ (B k (A k))) :
    ∀ k, Snd σ ρ (.let_ e₁ e₂) (B k (A k)) :=
  fun k => Snd.let_ (h₁ k) (h₂ k)

/-! ## Y4: a body that does not demand its variable -/

/-- The body never demands its variable: every value it derives, it derives with the variable
unknown (`⊥`). -/
def Demandless (e₂ : Tm (.nat :: Γ) .nat) : Prop :=
  ∀ (ρ : Env Γ) (u v : Val .nat), Derives (.cons u ρ) e₂ v → Derives (.cons .bot ρ) e₂ v

theorem Demandless.nzero : Demandless (Γ := Γ) .nzero :=
  fun _ _ _ h => Derives.nzero_iff.mpr (Derives.nzero_iff.mp h)

/-- **Y4, completeness.** A body that does not demand its variable is complete with the variable
bound to `cut`; the `let` is then complete with no premise on the bound term: no completeness,
support, `NoAtom` or `DecOK` (Y5). -/
theorem CmpF.letDrop {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat} {T : Nat → KicsLean.N.L}
    (hd : Demandless e₂) (h₂ : CmpF S R (.cons .cut τ) e₂ T) : CmpF S R τ (.let_ e₁ e₂) T := by
  intro hτ r ρ v hr hρ h
  obtain ⟨u, -, hv⟩ := Derives.let_iff.mp h
  exact h₂ ⟨.cut, hτ⟩ r _ v hr (Env.Le.cons .bot hρ) (hd ρ u v hv)

/-- **Y4, soundness.** The bound term at `cut` derives `⊥` whatever it is. -/
theorem Snd.letDrop {σ : Valuation} {ρ : Env Γ} {e₁ : Tm Γ .nat} {e₂ : Tm (.nat :: Γ) .nat}
    {t₂ : KicsLean.N.L} (h₂ : Snd σ (.cons .bot ρ) e₂ t₂) : Snd σ ρ (.let_ e₁ e₂) t₂ :=
  Snd.let_ (t₁ := .cut) Derives.bot h₂

/-! ## Monotonicity of the reference recursion in its scrutinee -/

/-- One level of the reference recursion is monotone in its scrutinee, given a monotone
continuation and a step monotone in both arguments. -/
theorem recG_mono_arg {k : KicsLean.N.L → KicsLean.N.L} {z : KicsLean.N.L}
    {st : KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hst : ∀ {p p' q q'}, Approx p p' → Approx q q' → Approx (st p q) (st p' q')) :
    ∀ {x x' : KicsLean.N.L}, Approx x x' → Approx (recG k z st x) (recG k z st x')
  | _, _, .cut _ => .cut _
  | _, _, .zero => Approx.refl _
  | _, _, .succ h => hst h (recG_mono_arg hst h)
  | _, _, .choice h => .choice fun j => recG_mono_arg hst (h j)
  | _, _, .fail => .fail
  | _, _, .hole _ => Approx.refl _
  | _, _, .guard h => .guard (recG_mono_arg hst h)

/-- The reference recursion is monotone in its scrutinee. -/
theorem recL_mono_arg {tz : Nat → KicsLean.N.L} {st : Nat → KicsLean.N.L → KicsLean.N.L → KicsLean.N.L}
    (hst : ∀ n {p p' q q'}, Approx p p' → Approx q q' → Approx (st n p q) (st n p' q')) (n : Nat)
    {x x' : KicsLean.N.L} (h : Approx x x') : Approx (recL tz st n x) (recL tz st n x') := by
  cases n with
  | zero => exact recG_mono_arg (hst 0) h
  | succ n => exact recG_mono_arg (hst (n + 1)) h

/-- `addR` is monotone in fuel and in both arguments. -/
theorem addR_mono₂ {n m : Nat} (hnm : n ≤ m) {p p' q q' : KicsLean.N.L} (hp : Approx p p')
    (hq : Approx q q') : Approx (addR n p q) (addR m p' q') :=
  (recL_mono_arg (tz := fun _ => q) (st := fun _ _ r => .succ r) (fun _ {_ _ _ _} _ h => .succ h) n hp).trans
    (addR_mono hnm p' hq)

/-- `addR` refines with fuel at fixed arguments. -/
theorem addR_refines (p q : KicsLean.N.L) : Refines fun n => addR n p q :=
  fun hnm => addR_mono hnm p (Approx.refl q)

/-! ## Pins -/

/-- info: 'Cleap.Bridge.PairLetF.CmpF.letF' does not depend on any axioms -/
#guard_msgs in #print axioms CmpF.letF

/-- info: 'Cleap.Bridge.PairLetF.CmpF.letDrop' does not depend on any axioms -/
#guard_msgs in #print axioms CmpF.letDrop

/-- info: 'Cleap.Bridge.PairLetF.addR_mono₂' does not depend on any axioms -/
#guard_msgs in #print axioms addR_mono₂

end PairLetF

end Cleap.Bridge
