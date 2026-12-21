import Cleap.Bridge.GraphPair
library_module bridge

/-!
# Cleap.Bridge.GraphPrivs: two private binders, one simultaneous extension (step G8.3)

doc/TASK-G8.md H5, H6, C3, C4, T3; Fable's ruling on G8 (4). Step G5's extension rule
(`graphCovers_of_readers_ext`, `realises_priv`) chooses the value of **one** private binder after
the answer. A query `let x₁ := free; …; let y₁ := free; let y₂ := free; c &> e` with two private
binders allocated independently (both bound terms `free`, on distinct roots) needs both chosen at
once: the source answer fixes a pair `(y₁, y₂)` together.

* **The realisation** (`realises_privs`, H5): the source's values of `y₁` and `y₂` go on their
  roots `py₁ ≠ py₂`, both outside the interface, in **one** merge (`merge [py₁, py₂]`), composed from
  the two disjoint footprints. The three conditions are `PubExt`'s three premises, unchanged:
  agreement on the interface, the earlier (public) observations, the domain at the end.
* **C3** (`graphSound_of_readers_privs`, `graphCovers_of_readers_ext₂`): soundness and coverage of
  the open term `let y₁ := free; let y₂ := free; c &> e` over the public environment, from the joint
  readers over `extE α₂ py₂ (extE α₁ py₁ pub)`.
* **C4, the ordered bindings**: (a) the two-binding realisation of the joint readers is `extE`
  after `extE` (`real_free_free_env`, by `rfl`); (b) the simultaneous step is an instance of the
  ordered source semantics (`derives_two_lets`: two `Derives.let_iff`) and factors into two
  **sequential** extensions (`simul_factors`): the first over the public environment, the second
  over the public environment extended by the first binder. The second step's `earlier` premise is
  the one G7's regression `t2` refuses (T3, `Cleap/Bridge/G8Privs.lean`).

Not about any query; the generator (`Cleap/Bridge/GraphGenPair.lean`) instantiates it.
-/

namespace Cleap.Bridge.Graph

open KicsLean (Valuation Program Supply TermTyping BranchTerm ISchedule KeyCons LegalS BBranching
  Refining JointSem LawfulJoint)
open KicsLean.NegProjection (Interface)
open KicsLean.Graph (GraphSound GraphCovers)
open Cleap.Source (Val Derives Total Tm Env Ctx Ty)
open Cleap.Bridge.PairFrame (OK merge)
open Cleap.Bridge.PairEnvKit (HoleScalar extE upd base Real)
open Cleap.Bridge.PairEnvJoint (Keeps RealisesUpTo env_ext)

/-! ## H6: the choice between the simultaneous and the sequential extension, from the term

Fable's ruling on G8 (4) and on H6: dependence is syntactic. Two private bindings are
**independent** when they are adjacent leading `let`s whose bound terms are both literally `free`
(their roots are checked distinct by the generator, from the lifted program); a later binding
whose term reads an earlier private binder is **dependent**, and the sequential extension is
chosen. The choice is a function of the source term, so it is tested by `decide`
(`Cleap/Bridge/G8Privs.lean`). -/

/-- The de Bruijn index of a variable. -/
def varIdx : {Γ : Ctx} → {a : Ty} → Cleap.Source.Var Γ a → Nat
  | _, _, .here => 0
  | _, _, .there v => varIdx v + 1

/-- Whether a term reads a variable of de Bruijn index below `k` (in the term's own context: the
`k` innermost binders around it). -/
def readsBelow : {Γ : Ctx} → {a : Ty} → Nat → Tm Γ a → Bool
  | _, _, k, .var v => decide (varIdx v < k)
  | _, _, k, .let_ e b => readsBelow k e || readsBelow (k + 1) b
  | _, _, k, .choice e₁ e₂ => readsBelow k e₁ || readsBelow k e₂
  | _, _, _, .failed => false
  | _, _, _, .zero => false
  | _, _, _, .one => false
  | _, _, k, .pair e₁ e₂ => readsBelow k e₁ || readsBelow k e₂
  | _, _, k, .fst e => readsBelow k e
  | _, _, k, .snd e => readsBelow k e
  | _, _, k, .caseBit s e₀ e₁ => readsBelow k s || readsBelow k e₀ || readsBelow k e₁
  | _, _, _, .nzero => false
  | _, _, k, .succ e => readsBelow k e
  | _, _, k, .caseNat s z b => readsBelow k s || readsBelow k z || readsBelow (k + 1) b
  | _, _, _, .free => false
  | _, _, k, .eq e₁ e₂ => readsBelow k e₁ || readsBelow k e₂
  | _, _, k, .guard c e => readsBelow k c || readsBelow k e
  | _, _, k, .atom _ ts _ => ts.any fun t => decide (varIdx t.2 < k)
  | _, _, k, .recNat s z b => readsBelow k s || readsBelow k z || readsBelow (k + 2) b
  | _, _, k, .checked _ x y => decide (varIdx x < k) || decide (varIdx y < k)

/-- Whether a term is literally `free`. -/
def isFree : {Γ : Ctx} → {a : Ty} → Tm Γ a → Bool
  | _, _, .free => true
  | _, _, _ => false

/-- **The extension a query's private binders take** (H5, H6, H9). -/
inductive PrivChoice where
  /-- No private binder. -/
  | none
  /-- One private binder (step G5's extension). -/
  | one
  /-- Two independently allocated private binders: one simultaneous extension (H5). -/
  | simultaneous
  /-- A private binding after which a binding reads a private binder: sequential (H6). -/
  | sequential
  /-- Three or more private binders (H9). -/
  | many
  deriving DecidableEq, Repr

/-- The choice by the count of leading `free` bindings past the `m` public ones. -/
def privChoiceOfCount (m k : Nat) : PrivChoice :=
  if k ≤ m then .none else if k = m + 1 then .one else if k = m + 2 then .simultaneous else .many

/-- **The choice (H6), from the term**: walk the leading `let`s; `k` counts the `free` ones. The
first binding that is not `free` decides `sequential` when it reads a private binder (one of the
`k - m` innermost); otherwise the count decides. -/
def privChoiceGo (m : Nat) : {Γ : Ctx} → {a : Ty} → Nat → Tm Γ a → PrivChoice
  | _, _, k, .let_ e b =>
    if isFree e then privChoiceGo m (k + 1) b
    else if m < k && readsBelow (k - m) e then .sequential
    else privChoiceOfCount m k
  | _, _, k, _ => privChoiceOfCount m k

/-- The extension of a query's private binders, `m` its public binders. -/
def privChoice {a : Ty} (m : Nat) (t : Tm [] a) : PrivChoice := privChoiceGo m 0 t

/-! ## C4 (b), first half: two `free` bindings in the source, in order -/

/-- **Two `free` bindings, in order**: the source derives `v` from `let y₁ := free; let y₂ := free;
t` exactly when `t` derives it in the environment extended by some `y₁`, then some `y₂`. -/
theorem derives_two_lets {Δ : Ctx} {a₁ a₂ b : Ty} (ρ : Env Δ) (t : Tm (a₂ :: a₁ :: Δ) b)
    (v : Val b) :
    Derives ρ (.let_ .free (.let_ .free t)) v ↔ ∃ y₁ y₂, Derives (.cons y₂ (.cons y₁ ρ)) t v := by
  constructor
  · intro h
    obtain ⟨y₁, -, h₁⟩ := Derives.let_iff.mp h
    obtain ⟨y₂, -, h₂⟩ := Derives.let_iff.mp h₁
    exact ⟨y₁, y₂, h₂⟩
  · rintro ⟨y₁, y₂, h⟩
    exact Derives.let_iff.mpr ⟨y₁, .free, Derives.let_iff.mpr ⟨y₂, .free, h⟩⟩

/-! ## C4 (a): the joint readers' realisation of two `free` bindings is `extE` after `extE` -/

/-- **C4 (a)**: the realisation of two more `free` bindings on `p₁`, then `p₂`, is the earlier
realisation extended by `p₁`'s hole, then `p₂`'s (`extE ∘ extE`). By `rfl`. -/
theorem real_free_free_env {Δ : Ctx} {bs : Cleap.Bridge.PairEnv.Binds Δ} (r : Real bs)
    {α₁ β₁ α₂ β₂ : Type} [KicsLean.Semantics α₁ β₁] [KicsLean.Semantics α₂ β₂] {a₁ a₂ : Ty}
    [Faithful β₁ a₁] [Faithful β₂ a₂] [HoleScalar α₁ β₁ a₁] [HoleScalar α₂ β₂ a₂]
    (p₁ p₂ : List Nat) :
    (Real.free (α := α₂) (Real.free (α := α₁) r p₁) p₂).env = extE α₂ p₂ (extE α₁ p₁ r.env) :=
  rfl

/-! ## The simultaneous realisation (H5) -/

/-- The source environments of two private bindings over a realisation: the public part read off
`σ₀`, any two private values; `σ₀` canonical on the interface. -/
def overPrivs {Δ : Ctx} {a₁ a₂ : Ty} (X : Interface) (pub : Nat → Valuation → Env Δ) :
    Nat → Valuation → Env (a₂ :: a₁ :: Δ) → Prop :=
  fun n₀ σ₀ ρ => CanonOn X σ₀ ∧ ∃ y₁ y₂, ρ = .cons y₂ (.cons y₁ (pub n₀ σ₀))

/-- **The simultaneous valuation**: the ground terms `g₁` on `p₁` and `g₂` on `p₂`, put on `σ₀` in
one merge; everything off the two roots is `σ₀`'s. -/
def realPrivs (S : KicsLean.TypingCtx) (σ₀ : Valuation) (p₁ : List Nat) (g₁ : KicsLean.GTerm)
    (p₂ : List Nat) (g₂ : KicsLean.GTerm) : Valuation :=
  merge [p₁, p₂] (Valuation.ofRoots (upd (upd (base S) p₁ g₁) p₂ g₂)) σ₀

/-- **One private binder's valuation** (step G5's `realises_priv`, named): `g` on `p`. -/
def realPriv (S : KicsLean.TypingCtx) (σ₀ : Valuation) (p : List Nat) (g : KicsLean.GTerm) :
    Valuation :=
  merge [p] (Valuation.ofRoots (upd (base S) p g)) σ₀

section Simul

variable {S : KicsLean.TypingCtx} {σ₀ : Valuation} {p₁ p₂ : List Nat} {g₁ g₂ : KicsLean.GTerm}

theorem realPrivs_p₁ (hne : p₁ ≠ p₂) : realPrivs S σ₀ p₁ g₁ p₂ g₂ (.prog p₁) = g₁ := by
  show merge [p₁, p₂] _ σ₀ (.prog p₁) = _
  rw [Cleap.Bridge.PairFrame.merge_left [p₁, p₂] _ σ₀ (.prog p₁) (List.mem_cons_self ..)]
  show upd (upd (base S) p₁ g₁) p₂ g₂ p₁ = _
  unfold upd; rw [if_neg hne, if_pos rfl]

theorem realPrivs_p₂ : realPrivs S σ₀ p₁ g₁ p₂ g₂ (.prog p₂) = g₂ := by
  show merge [p₁, p₂] _ σ₀ (.prog p₂) = _
  rw [Cleap.Bridge.PairFrame.merge_left [p₁, p₂] _ σ₀ (.prog p₂) (List.mem_cons_of_mem _ (List.mem_singleton_self _))]
  show upd (upd (base S) p₁ g₁) p₂ g₂ p₂ = _
  unfold upd; rw [if_pos rfl]

theorem realPriv_p : realPriv S σ₀ p₁ g₁ (.prog p₁) = g₁ := by
  show merge [p₁] _ σ₀ (.prog p₁) = _
  rw [Cleap.Bridge.PairFrame.merge_left [p₁] _ σ₀ (.prog p₁) (List.mem_singleton_self _)]
  show upd (base S) p₁ g₁ p₁ = _
  unfold upd; rw [if_pos rfl]

/-- Off its roots, the simultaneous valuation is `σ₀`. -/
theorem realPrivs_agree {L : List (List Nat)} (h : ∀ q, q ∈ L → q ≠ p₁ ∧ q ≠ p₂) :
    Cleap.Bridge.PairFrame.AgreeRoots L (realPrivs S σ₀ p₁ g₁ p₂ g₂) σ₀ :=
  Cleap.Bridge.PairFrame.merge_right (fun q hq hm => by
    rcases List.mem_cons.mp hm with e | e
    · exact (h q hq).1 e
    · exact (h q hq).2 (List.mem_singleton.mp e)) _ _

theorem realPriv_agree {L : List (List Nat)} (h : ∀ q, q ∈ L → q ≠ p₁) :
    Cleap.Bridge.PairFrame.AgreeRoots L (realPriv S σ₀ p₁ g₁) σ₀ :=
  Cleap.Bridge.PairFrame.merge_right (fun q hq hm => (h q hq) (List.mem_singleton.mp hm)) _ _

theorem realPrivs_ok (h₀ : OK S σ₀) {s₁ s₂ : KicsLean.TypeCode}
    (hS₁ : S p₁ = some (.data s₁)) (hS₂ : S p₂ = some (.data s₂))
    (hg₁ : KicsLean.matchesTypeCode s₁ g₁ = true) (hg₂ : KicsLean.matchesTypeCode s₂ g₂ = true) :
    OK S (realPrivs S σ₀ p₁ g₁ p₂ g₂) :=
  Cleap.Bridge.PairFrame.merge_ok (Cleap.Bridge.PairEnvKit.ok_ofRoots
    (Cleap.Bridge.PairEnvKit.rootsTyped_upd (Cleap.Bridge.PairEnvKit.rootsTyped_upd
      (Cleap.Bridge.PairEnvKit.rootsTyped_base S) hS₁ hg₁) hS₂ hg₂)) h₀

theorem realPriv_ok (h₀ : OK S σ₀) {s₁ : KicsLean.TypeCode} (hS₁ : S p₁ = some (.data s₁))
    (hg₁ : KicsLean.matchesTypeCode s₁ g₁ = true) : OK S (realPriv S σ₀ p₁ g₁) :=
  Cleap.Bridge.PairFrame.merge_ok (Cleap.Bridge.PairEnvKit.ok_ofRoots
    (Cleap.Bridge.PairEnvKit.rootsTyped_upd (Cleap.Bridge.PairEnvKit.rootsTyped_base S) hS₁ hg₁)) h₀

end Simul

/-- Agreement on the interface, from agreement on its roots. -/
theorem agree_of_roots {X : Interface} {σ₀ σ : Valuation}
    (h : Cleap.Bridge.PairFrame.AgreeRoots X.roots σ σ₀) : X.Agree σ₀ σ :=
  fun i hi => (h i ((rootOf_eq i) ▸ hi)).symm

section Privs

variable {α₁ β₁ α₂ β₂ : Type} [KicsLean.Semantics α₁ β₁] [KicsLean.Semantics α₂ β₂] {a₁ a₂ : Ty}
  [Faithful β₁ a₁] [Faithful β₂ a₂] [HoleScalar α₁ β₁ a₁] [HoleScalar α₂ β₂ a₂]

/-- **H5, the simultaneous realisation of two private binders, keeping E2** (C3's premise): the
source's values of `y₁` and `y₂` go on their distinct roots `py₁`, `py₂`, both outside the
interface, in one merge; everything on the interface's roots is `σ₀`'s. -/
theorem realises_privs {β : Type} {c : Ty} [Faithful β c] {S : KicsLean.TypingCtx} {Δ : Ctx}
    {X : Interface} {pub : Nat → Valuation → Env Δ} (hX : EnvReads X pub) {py₁ py₂ : List Nat}
    (hne : py₁ ≠ py₂) (hp₁ : py₁ ∉ X.roots) (hp₂ : py₂ ∉ X.roots)
    (hS₁ : S py₁ = some (.data (HoleScalar.code α₁))) (hS₂ : S py₂ = some (.data (HoleScalar.code α₂)))
    (ec : Tm (a₂ :: a₁ :: Δ) .bit) (e : Tm (a₂ :: a₁ :: Δ) c) :
    RealisesUpTo (β := β) S (overPrivs X pub) (PubExt X (Dom S X) pub)
      (fun n => extE α₂ py₂ (extE α₁ py₁ (pub n))) ec e := by
  rintro n₀ σ₀ _ w h₀ ⟨hcan, y₁, y₂, rfl⟩ _ _
  let σ := realPrivs S σ₀ py₁ (HoleScalar.gr (α := α₁) (HoleScalar.top α₁ y₁))
    py₂ (HoleScalar.gr (α := α₂) (HoleScalar.top α₂ y₂))
  have hσ : OK S σ := realPrivs_ok h₀ hS₁ hS₂ (HoleScalar.gr_matches _) (HoleScalar.gr_matches _)
  have hag : X.Agree σ₀ σ := agree_of_roots (realPrivs_agree fun q hq =>
    ⟨fun e => hp₁ (e ▸ hq), fun e => hp₂ (e ▸ hq)⟩)
  have hle : Env.Le (.cons y₂ (.cons y₁ (pub n₀ σ₀)))
      (extE α₂ py₂ (extE α₁ py₁ (pub n₀)) σ) := by
    refine Cleap.Source.Env.Le.cons ?_ (Cleap.Source.Env.Le.cons ?_ ?_)
    · show y₂ ⊑ Cleap.Bridge.PairEnv.valOf σ (HoleScalar.hole (α := α₂) (.prog py₂))
      rw [Cleap.Bridge.PairEnvKit.valOf_hole (α := α₂) realPrivs_p₂]; exact HoleScalar.le_top y₂
    · show y₁ ⊑ Cleap.Bridge.PairEnv.valOf σ (HoleScalar.hole (α := α₁) (.prog py₁))
      rw [Cleap.Bridge.PairEnvKit.valOf_hole (α := α₁) (realPrivs_p₁ hne)]
      exact HoleScalar.le_top y₁
    · show Env.Le (pub n₀ σ₀) (pub n₀ σ)
      rw [hX n₀ n₀ σ₀ σ hag]; exact fun _ _ => Cleap.Source.Le.refl _
  exact ⟨n₀, σ, ⟨hag, PubExt.earlier_of_agree hX hag, hσ, canonOn_invariant X σ₀ σ hag hcan⟩,
    hσ, hle⟩

/-- **C4 (b), second half: the simultaneous step factors into two sequential extensions.** From
`σ₀`, the one-binder valuation `σ₁` (the first private value on `p₁`) extends it over the public
environment; the simultaneous valuation `σ` extends `σ₁` over the public environment **extended by
the first binder** (`extE α₁ p₁ pub`), so the second step keeps the first binder's observation. -/
theorem simul_factors {S : KicsLean.TypingCtx} {Δ : Ctx} {X : Interface}
    {pub : Nat → Valuation → Env Δ} (hX : EnvReads X pub) {p₁ p₂ : List Nat} (hne : p₁ ≠ p₂)
    (hp₁ : p₁ ∉ X.roots) (hp₂ : p₂ ∉ X.roots)
    (hS₁ : S p₁ = some (.data (HoleScalar.code α₁))) (hS₂ : S p₂ = some (.data (HoleScalar.code α₂)))
    {n : Nat} {σ₀ : Valuation} (h₀ : Dom S X σ₀) (u₁ : β₁) (u₂ : β₂) :
    PubExt X (Dom S X) pub n σ₀ n (realPriv S σ₀ p₁ (HoleScalar.gr (α := α₁) u₁)) ∧
    PubExt X (Dom S X) (fun n => extE α₁ p₁ (pub n)) n
      (realPriv S σ₀ p₁ (HoleScalar.gr (α := α₁) u₁))
      n (realPrivs S σ₀ p₁ (HoleScalar.gr (α := α₁) u₁) p₂ (HoleScalar.gr (α := α₂) u₂)) := by
  let σ₁ := realPriv S σ₀ p₁ (HoleScalar.gr (α := α₁) u₁)
  let σ := realPrivs S σ₀ p₁ (HoleScalar.gr (α := α₁) u₁) p₂ (HoleScalar.gr (α := α₂) u₂)
  have hσ₁ : OK S σ₁ := realPriv_ok h₀.1 hS₁ (HoleScalar.gr_matches _)
  have hσ : OK S σ := realPrivs_ok h₀.1 hS₁ hS₂ (HoleScalar.gr_matches _) (HoleScalar.gr_matches _)
  have hag₁ : X.Agree σ₀ σ₁ := agree_of_roots (realPriv_agree fun q hq e => hp₁ (e ▸ hq))
  have hag : X.Agree σ₀ σ := agree_of_roots (realPrivs_agree fun q hq =>
    ⟨fun e => hp₁ (e ▸ hq), fun e => hp₂ (e ▸ hq)⟩)
  have hag₁₂ : X.Agree σ₁ σ := hag₁.symm.trans hag
  refine ⟨⟨hag₁, PubExt.earlier_of_agree hX hag₁, hσ₁, canonOn_invariant X σ₀ σ₁ hag₁ h₀.2⟩,
    ⟨hag₁₂, ?_, hσ, canonOn_invariant X σ₀ σ hag h₀.2⟩⟩
  -- The first binder's observation is kept: both valuations hold `u₁`'s ground term on `p₁`.
  refine Cleap.Source.Env.Le.cons ?_ (PubExt.earlier_of_agree hX hag₁₂)
  show Cleap.Bridge.PairEnv.valOf σ₁ (HoleScalar.hole (α := α₁) (.prog p₁)) ⊑
    Cleap.Bridge.PairEnv.valOf σ (HoleScalar.hole (α := α₁) (.prog p₁))
  rw [Cleap.Bridge.PairEnvKit.valOf_hole (α := α₁) realPriv_p,
    Cleap.Bridge.PairEnvKit.valOf_hole (α := α₁) (realPrivs_p₁ hne)]
  exact Cleap.Source.Le.refl _

end Privs

section ReadersPrivs

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.ApproxOrder α]
  [KicsLean.Semantics α β] [KicsLean.Simulates α β] [TermTyping α β] [BranchTerm α β]
  [KicsLean.LawfulBProbe α] [KicsLean.LegalShape α] [KicsLean.LegalProbe α (β := β)]
  [KicsLean.DemandBound α (β := β)] [JointSem α β] [LawfulJoint α β]
  {c : Ty} [Faithful β c]
  {α₁ β₁ α₂ β₂ : Type} [KicsLean.Semantics α₁ β₁] [KicsLean.Semantics α₂ β₂] {a₁ a₂ : Ty}
  [Faithful β₁ a₁] [Faithful β₂ a₂] [HoleScalar α₁ β₁ a₁] [HoleScalar α₂ β₂ a₂]

omit [KicsLean.ApproxOrder α] [KicsLean.LawfulBProbe α] [KicsLean.LegalShape α]
  [KicsLean.LegalProbe α (β := β)] [KicsLean.DemandBound α (β := β)] in
/-- **C3, soundness with two private binders**: a represented value is in the graph of the open
term `let y₁ := free; let y₂ := free; c &> e` at its valuation; both private values are existential
in the graph. -/
theorem graphSound_of_readers_privs {S : KicsLean.TypingCtx} {Δ : Ctx} {X : Interface}
    {pub : Nat → Valuation → Env Δ} (hX : EnvReads X pub) {py₁ py₂ : List Nat}
    {ec : Tm (a₂ :: a₁ :: Δ) .bit} {e : Tm (a₂ :: a₁ :: Δ) c}
    {G : Nat → Valuation → Prop} {R : Nat → Valuation → β → Prop} {P : Program α}
    (hG : ∀ n, KicsLean.Simulates.Good [] (P n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (hP : ∀ n σ (w : β), OK S σ → (JointSem.semA σ (P n Supply.root) = .value w ↔ G n σ ∧ R n σ w))
    (sG : ∀ n σ, OK S σ → G n σ → Derives (extE α₂ py₂ (extE α₁ py₁ (pub n)) σ) ec .one)
    (sR : ∀ n σ (w : β), OK S σ → R n σ w →
      Derives (extE α₂ py₂ (extE α₁ py₁ (pub n)) σ) e (Faithful.enc w)) :
    GraphSound (envQuery X pub hX (.let_ .free (.let_ .free (.guard ec e))))
      (CandRep S P scalarView) := by
  apply graphSound_of_semA hG ht
  intro n σ b v hc hw hs hv
  have hσ : OK S σ := ⟨hc, hw⟩
  obtain ⟨hg, hr⟩ := (hP n σ b hσ).mp ((LawfulJoint.semA_eq σ _).symm.trans hs)
  cases hv
  refine ⟨Faithful.total b, ?_⟩
  rw [hX 0 n σ σ (Interface.Agree.refl _ _)]
  exact (derives_two_lets _ _ _).mpr ⟨_, _,
    Derives.guard_iff.mpr (.inr ⟨sG n σ hσ hg, sR n σ b hσ hr⟩)⟩

/-- **C3, coverage with two private binders** (H5): at every public assignment of the domain,
every value of the graph of `let y₁ := free; let y₂ := free; c &> e` is represented late at a
valuation of the domain agreeing with it on the interface: the simultaneous extension of the
domain's witness (`hext`, `PubExt`), found by `env_ext`. -/
theorem graphCovers_of_readers_ext₂ {S : KicsLean.TypingCtx} {Δ : Ctx} {X : Interface}
    {pub : Nat → Valuation → Env Δ} (hX : EnvReads X pub) {py₁ py₂ : List Nat}
    {ec : Tm (a₂ :: a₁ :: Δ) .bit} {e : Tm (a₂ :: a₁ :: Δ) c}
    {G : Nat → Valuation → Prop} {R : Nat → Valuation → β → Prop}
    (sch : ISchedule) (hR : ResourceProgress sch) (hLf : LeafProgress sch) (P : Refining α)
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KeyCons (β := β) σ (P.run n Supply.root))
    (hL : ∀ n, LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, BBranching S (P.run n Supply.root) A)
    (hP : ∀ n σ (w : β), OK S σ →
      (JointSem.semA σ (P.run n Supply.root) = .value w ↔ G n σ ∧ R n σ w))
    (hext : RealisesUpTo (β := β) S (overPrivs X pub) (PubExt X (Dom S X) pub)
      (fun n => extE α₂ py₂ (extE α₁ py₁ (pub n))) ec e)
    (hk : Keeps S (fun n => extE α₂ py₂ (extE α₁ py₁ (pub n))) ec e G R) :
    GraphCovers (Dom S X) (envQuery X pub hX (.let_ .free (.let_ .free (.guard ec e))))
      (LateRep S sch P.run scalarView) := by
  rintro ρ ⟨σ₀, ⟨hadm, hcan⟩, hag₀⟩ v ⟨hv, hd⟩
  obtain ⟨b, rfl⟩ := Faithful.onto (β := β) hv
  have hσ₀ : OK S σ₀ := hadm
  have hd₀ : Derives (pub 0 σ₀) (.let_ .free (.let_ .free (.guard ec e))) (Faithful.enc b) :=
    hX 0 0 ρ σ₀ hag₀ ▸ hd
  obtain ⟨y₁, y₂, hgd⟩ := (derives_two_lets _ _ _).mp hd₀
  rcases Derives.guard_iff.mp hgd with hbot | ⟨dc, de⟩
  · exact absurd (hbot ▸ Faithful.total b) (by intro t; cases t)
  obtain ⟨n, σ, hx, hσ, hg, hr⟩ :=
    env_ext hext hk 0 σ₀ (.cons y₂ (.cons y₁ (pub 0 σ₀))) b hσ₀ ⟨hcan, y₁, y₂, rfl⟩ dc de
  have hs : JointSem.semA σ (P.run n Supply.root) = .value b := (hP n σ b hσ).mpr ⟨hg, hr⟩
  have hs' : BranchTerm.semA σ (P.run n Supply.root) = .value b :=
    (LawfulJoint.semA_eq σ _).trans hs
  obtain ⟨d, br, t, hD, hI⟩ := KicsLean.derivation_of_semA_legal (hG n) (ht n) (hK n σ)
    (KicsLean.LegalS.refsLegal (hL n)) hσ.1 hσ.2 hs'
  have hw : scalarView σ b = some (Faithful.enc b) := rfl
  refine ⟨σ, hx.dom, hag₀.trans hx.agree, fun slice => ⟨?_, ?_⟩⟩
  · obtain ⟨J, hJ⟩ := run_witnessed_path S sch hR slice P (fun m _ => hA m) hD (fun _ => hLf)
    refine ⟨J, fun j hj => ?_⟩
    obtain ⟨k, hk', hH⟩ := hJ j hj
    exact ⟨_, hk', ⟨k, rfl⟩, hH, _, hI, hw⟩
  · obtain ⟨J, hJ⟩ := run_stream_stop_path S sch hR slice P hG ht (fun m _ => hA m) hD
      (fun _ => hLf)
    refine ⟨J, fun k hk' => ?_⟩
    rcases hJ k hk' with ⟨j, m', hj, hjk, hm'⟩ | ⟨hx', hc'⟩
    · exact .inl ⟨j, _, hj, hjk, hm', ⟨m', rfl⟩, hD.1.holds_end, _, hI, hw⟩
    · obtain ⟨c', hc'', hH, hI', m', hl⟩ := hc' _ hI
      exact .inr ⟨hx', c', hc'', ⟨m', hl⟩, hH, _, hI', hw⟩

end ReadersPrivs

end Cleap.Bridge.Graph

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.Graph.derives_two_lets' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Bridge.Graph.derives_two_lets
/-- info: 'Cleap.Bridge.Graph.realises_privs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.Graph.realises_privs
/-- info: 'Cleap.Bridge.Graph.simul_factors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.Graph.simul_factors
/-- info: 'Cleap.Bridge.Graph.graphSound_of_readers_privs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.Graph.graphSound_of_readers_privs
/-- info: 'Cleap.Bridge.Graph.graphCovers_of_readers_ext₂' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.Graph.graphCovers_of_readers_ext₂
