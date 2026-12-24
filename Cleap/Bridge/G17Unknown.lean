import Cleap.Bridge.G16Guards
library_module bridge

/-!
# Cleap.Bridge.G17Unknown: an unknown that is bound behind a guard (step G17.2)

doc/TASK-G17.md E6 to E8. In `atom!(p.1 ≤ 2) &> (let x := free; r)` the unknown `x` comes into scope behind the guard.
The program allocates its identity there. The source chooses its value there, after the condition has been derived.

* **The source side.** A reader of step G16 (`RC`) keeps the valuation. Behind a guard that isn't possible: the value
  that the source chooses for `x` has to be put on `x`'s root. `RCX X` says what is kept instead: every root of `X`,
  the roots in scope in front of the term. `RCX.unknown` takes one binding off a term, with `x`'s root fresh for `X`.
  `RCX.guard` takes a guard off, whose atom reads roots of `X` only. So the condition of a guard in front stays true
  when the unknown gets its value. That is what makes the order of the two harmless, and it is proved, not assumed (E7).
* **The program side.** `Layer.unknown` (step G16's list, one more kind) says where the binding stands. It runs
  nothing, so the key equation can't tell two places apart. The source theorem can: its term has the binding behind
  the guard, and the premises of `RCX.unknown` and `RCX.guard` check that the identity is fresh there and that no
  guard in front reads it (E6).
-/

namespace Cleap.Bridge.G17Unknown

open KicsLean
open Cleap.Source (Val Ty Tm Derives Env Ctx)
open Cleap.Bridge.PairFrame
open Cleap.Bridge.PairEnv
open Cleap.Bridge.PairEnvKit
open Cleap.Bridge.G16Guards (RS RC)

/-! ## What is in scope -/

section Scope

variable {Γ : Ctx} {X : Roots}

/-- The environment reads the roots `X` only. -/
def EReads (X : Roots) (E : Valuation → Env Γ) : Prop := ∀ σ₁ σ₂, AgreeRoots X σ₁ σ₂ → E σ₁ = E σ₂

/-- A condition that reads the roots `X` only. -/
def GReads (X : Roots) (G : Valuation → Prop) : Prop := ∀ σ₁ σ₂, AgreeRoots X σ₁ σ₂ → G σ₁ → G σ₂

theorem truthR_congr {r₁ r₂ : ID → Option Nat} : ∀ ts : List (ID × Int), (∀ t, t ∈ ts → r₁ t.1 = r₂ t.1) →
    LinAtom.sumRead r₁ ts = LinAtom.sumRead r₂ ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [LinAtom.sumRead, h t (List.mem_cons_self ..),
      truthR_congr ts fun t' ht => h t' (List.mem_cons_of_mem _ ht)]

/-- **An atom reads the roots of its terms.** -/
theorem GReads.atom (a : LinAtom) (h : ∀ t, t ∈ a.terms → Cleap.Bridge.PairComplete.rootOf t.1 ∈ X) :
    GReads X fun σ => a.truth σ = true := by
  intro σ₁ σ₂ ha ht
  rw [← ht]
  unfold LinAtom.truth LinAtom.truthR
  rw [truthR_congr (r₂ := fun x => N.L.decode (σ₁ x)) a.terms fun t hm => congrArg N.L.decode (ha t.1 (h t hm)).symm]

theorem EReads.mono {E : Valuation → Env Γ} {Y : Roots} (hs : ∀ p, p ∈ X → p ∈ Y) (h : EReads X E) : EReads Y E :=
  fun σ₁ σ₂ ha => h σ₁ σ₂ (ha.mono hs)

/-- A name of what is in scope reads nothing new. -/
theorem EReads.name {a : Ty} {b : Tm Γ a} {f : Env Γ → Val a} (_ : Cleap.Bridge.DetBind.DetT b f)
    {E : Valuation → Env Γ} (h : EReads X E) :
    EReads X fun σ => .cons (f (E σ)) (E σ) :=
  fun σ₁ σ₂ ha => by show Env.cons _ _ = Env.cons _ _; rw [h σ₁ σ₂ ha]

/-- An unknown on a root of `X`. -/
theorem EReads.unknown {α' β' : Type} [Semantics α' β'] {a' : Ty} [Faithful β' a'] [HoleScalar α' β' a']
    {E : Valuation → Env Γ} (h : EReads X E) {p : List Nat} (hp : p ∈ X) : EReads X (extE α' p E) :=
  fun σ₁ σ₂ ha => by
    show Env.cons _ _ = Env.cons _ _
    rw [h σ₁ σ₂ ha]
    have e : Semantics.sem σ₁ (HoleScalar.hole (α := α') (.prog p)) =
        Semantics.sem σ₂ (HoleScalar.hole (α := α') (.prog p)) := HoleScalar.sem_hole _ _ _ (ha (.prog p) hp)
    unfold valOf
    rw [e]

end Scope

/-! ## The readers, up to the roots in scope -/

section Readers

variable {β : Type} {c : Ty} [Faithful β c] {Γ : Ctx} {S : TypingCtx} {E : Valuation → Env Γ} {X : Roots}
variable {ec : Tm Γ .bit} {e : Tm Γ c} {G : Nat → Valuation → Prop} {R : Valuation → β → Prop}

/-- **Completeness of a term's reader, keeping the roots `X`**: what the term derives, the relation says at a
valuation that agrees on every root in scope. -/
def RCX (S : TypingCtx) (X : Roots) (E : Valuation → Env Γ) (e : Tm Γ c) (R : Valuation → β → Prop) : Prop :=
  ∀ σ (w : β), OK S σ → Derives (E σ) e (Faithful.enc w) → ∃ σ', OK S σ' ∧ AgreeRoots X σ' σ ∧ R σ' w

/-- A reader that keeps the valuation keeps every root. -/
theorem RCX.of_keep (h : RC S E e R) : RCX S X E e R :=
  fun σ w hσ d => ⟨σ, hσ, AgreeRoots.refl _ _, h σ w hσ d⟩

/-- **A guard in front**: its atom reads roots in scope only, so it stays true when an unknown bound behind it gets
its value. -/
theorem RCX.guard (hr : GReads X (G 0)) (hG : ∀ n σ, OK S σ → Derives (E σ) ec .one → G n σ) (h : RCX S X E e R) :
    RCX S X E (.guard ec e) (fun σ w => G 0 σ ∧ R σ w) := by
  intro σ w hσ d
  obtain ⟨dc, de⟩ := G15Open.guard_split d
  obtain ⟨σ', hσ', ha, hr'⟩ := h σ w hσ de
  exact ⟨σ', hσ', ha, hr σ σ' ha.symm (hG 0 σ hσ dc), hr'⟩

variable {a : Ty} {b : Tm Γ a} {f : Env Γ → Val a} {t : Tm (a :: Γ) c}

/-- A name in front. -/
theorem RCX.name (d : Cleap.Bridge.DetBind.DetT b f) (h : RCX S X (fun σ => .cons (f (E σ)) (E σ)) t R) :
    RCX S X E (.let_ b t) R :=
  fun σ w hσ hd => h σ w hσ ((Cleap.Bridge.DetBind.derives_let_det d).mp hd)

variable {α' β' : Type} [Semantics α' β'] {a' : Ty} [Faithful β' a'] [HoleScalar α' β' a'] {t : Tm (a' :: Γ) c}

/-- **An unknown in front**, soundness: the source may choose the value that the valuation gives the unknown's root. -/
theorem RS.unknown (p : List Nat) (h : RS S (extE α' p E) t R) : RS S E (.let_ .free t) R :=
  fun σ w hσ hr => Derives.let_iff.mpr ⟨_, .free, h σ w hσ hr⟩

/-- **An unknown in front**, completeness: the value that the source chose is put on the unknown's root. The root is
fresh (`hp`), so no root in scope changes, and the environment, which reads those only (`hE`), is the same. -/
theorem RCX.unknown (p : List Nat) (hE : EReads X E) (hp : p ∉ X) (hS : S p = some (.data (HoleScalar.code α')))
    (h : RCX S (p :: X) (extE α' p E) t R) : RCX S X E (.let_ .free t) R := by
  intro σ₀ u h₀ d
  obtain ⟨w, -, d'⟩ := Derives.let_iff.mp d
  let g := upd (base S) p (HoleScalar.gr (α := α') (HoleScalar.top α' w))
  let σ := merge [p] (Valuation.ofRoots g) σ₀
  have hσ : OK S σ :=
    merge_ok (ok_ofRoots (rootsTyped_upd (rootsTyped_base S) hS (HoleScalar.gr_matches _))) h₀
  have hX : AgreeRoots X σ σ₀ :=
    merge_right (fun q hq hm => hp (by rw [List.mem_singleton.mp hm] at hq; exact hq)) _ _
  have hpv : σ (.prog p) = HoleScalar.gr (α := α') (HoleScalar.top α' w) := by
    show merge [p] (Valuation.ofRoots g) σ₀ (.prog p) = _
    rw [merge_left [p] _ σ₀ (.prog p) (List.mem_singleton_self p)]
    show upd _ p _ p = _
    unfold upd; rw [ite_eq_left rfl]
  have hle : Env.Le (.cons w (E σ₀)) (extE α' p E σ) := by
    refine Cleap.Source.Env.Le.cons ?_ ?_
    · rw [valOf_hole (α := α') hpv]; exact HoleScalar.le_top w
    · rw [hE σ σ₀ hX]; exact fun _ _ => Cleap.Source.Le.refl _
  obtain ⟨σ', hσ', ha, hr⟩ := h σ u hσ (d'.env_mono hle)
  exact ⟨σ', hσ', (ha.mono fun _ hq => List.mem_cons_of_mem _ hq).trans hX, hr⟩

/-! ## The rules' premises -/

variable {env : Nat → Valuation → Env Γ}

/-- **For `SourceLevelA.env_rule2`**: the first guard reads roots in scope only, so it holds where the rest does.
`k` is the fuel from which the program has its values. -/
theorem completes_scoped {G' : Nat → Valuation → Prop} (k : Nat) (hr : GReads X (G 0))
    (hk : ∀ σ, G 0 σ → G' k σ) (cG : ∀ n σ, OK S σ → Derives (E σ) ec .one → G n σ) (h : RCX S X E e R) :
    Cleap.Bridge.PairEnvJoint.Completes S (fun _ => E) ec e G' (fun _ => R) := by
  intro _ σ w hσ dc de
  obtain ⟨σ', hσ', ha, hr'⟩ := h σ w hσ de
  exact ⟨k, σ', hσ', hk σ' (hr σ σ' ha.symm (cG 0 σ hσ dc)), hr'⟩

/-- **For coverage**: what the body derives in the realisation, the program has at a valuation that agrees on the
roots in scope in front of the guard. -/
theorem late_scoped {γ : Type} [JointSem γ β] {P : Program γ} {G' : Nat → Valuation → Prop} (k : Nat)
    (hP : ∀ n σ (w : β), OK S σ → (JointSem.semA σ (P n Supply.root) = .value w ↔ G' n σ ∧ R σ w))
    (hr : GReads X (G 0)) (hk : ∀ σ, G 0 σ → G' k σ)
    (cG : ∀ n σ, OK S σ → Derives (E σ) ec .one → G n σ) (h : RCX S X E e R)
    (σ : Valuation) (w : β) (hσ : OK S σ) (d : Derives (E σ) (.guard ec e) (Faithful.enc w)) :
    ∃ m σ', OK S σ' ∧ AgreeRoots X σ' σ ∧ JointSem.semA σ' (P m Supply.root) = .value w := by
  obtain ⟨dc, de⟩ := G15Open.guard_split d
  obtain ⟨σ', hσ', ha, hr'⟩ := h σ w hσ de
  exact ⟨k, σ', hσ', ha, (hP k σ' w hσ').mpr ⟨hk σ' (hr σ σ' ha.symm (cG 0 σ hσ dc)), hr'⟩⟩

end Readers

end Cleap.Bridge.G17Unknown
