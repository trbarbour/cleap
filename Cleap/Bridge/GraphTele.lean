import Cleap.Bridge.GraphPrivs
import Cleap.Bridge.DetBind
library_module bridge

/-!
# Cleap.Bridge.GraphTele: the private bindings as one typed telescope (steps G9.2, G9.4)

doc/TASK-G9.md D3, D6, C2, C4; Fable's ruling on G9 (3). The bindings after a query's public binders
are an ordered telescope `Tele Δ Γ` indexed by contexts, in which each entry refers only to earlier
ones: a `free` binding realised by the hole on its root, or a **deterministic** binding realised by
its one value of the earlier realisation (`DetT`, `Cleap.Bridge.DetBind`). There is no proof per
arity: one realisation, one soundness and one coverage theorem, by induction on the telescope.

* `Tele.wrap`: the open term (the bindings as `let`s around a body); `Tele.env`: the joint readers'
  realisation (`extE` for a `free` entry, by `rfl`); `Tele.Over`: the source environments the
  bindings derive over the public one (`derives_wrap_iff`).
* **The realisation** (`realises_tele`): every `free` value on its root, in **one** merge over the
  telescope's roots (pairwise distinct, `Nodup`, and outside the interface); a deterministic entry
  needs no root (its value is computed, and monotone, so the earlier observations bound it). The
  three conditions are `PubExt`'s, unchanged.
* **C4** (`graphSound_of_readers_tele`, `graphCovers_of_readers_tele`): soundness and coverage of
  `T.wrap (c &> e)` over the public environment. Step G8.3's two-binder theorems are the instance of
  two `free` entries (`tele_two_wrap`, `tele_two_env`, by `rfl`); their statements are unchanged.
-/

namespace Cleap.Bridge.Graph

open KicsLean (Valuation Program Supply TermTyping BranchTerm ISchedule KeyCons LegalS BBranching
  Refining JointSem LawfulJoint)
open KicsLean.NegProjection (Interface)
open KicsLean.Graph (GraphSound GraphCovers)
open Cleap.Source (Val Derives Total Tm Env Ctx Ty)
open Cleap.Bridge.PairFrame (OK merge)
open Cleap.Bridge.PairEnvKit (HoleScalar extE upd base)
open Cleap.Bridge.PairEnvJoint (Keeps RealisesUpTo env_ext)
open Cleap.Bridge.DetBind (DetT derives_let_det)

/-- **The private bindings, in order** (D6): from the public context `Δ` to the body's `Γ`. -/
inductive Tele : Ctx → Ctx → Type 1 where
  | nil {Δ : Ctx} : Tele Δ Δ
  /-- A `free` binding, realised by the hole on its root `p`. -/
  | free {Δ Γ : Ctx} {α β : Type} [KicsLean.Semantics α β] {a : Ty} [Faithful β a]
      [HoleScalar α β a] (T : Tele Δ Γ) (p : List Nat) : Tele Δ (a :: Γ)
  /-- A deterministic binding (D3), realised by its value `f` of the earlier realisation. -/
  | det {Δ Γ : Ctx} {a : Ty} (T : Tele Δ Γ) (e : Tm Γ a) (f : Env Γ → Val a) (hf : DetT e f) :
      Tele Δ (a :: Γ)
  /-- Step G10.1 and G11.4 (Y1, Y2, Y6): a shared choice among deterministic alternatives, as the tree
  `A` of its binary choices, realised by the value the decisions on its roots pick
  (`Cleap.Bridge.ChoicePick.Alts.val`). Later entries and the body read the bound variable only. -/
  | tree {Δ Γ : Ctx} {a : Ty} (T : Tele Δ Γ) {e : Tm Γ a} (A : Cleap.Bridge.ChoicePick.Alts e) :
      Tele Δ (a :: Γ)

/-- Step G10.1: a shared binary choice of two deterministic alternatives, on one root: the tree of
one node. -/
@[reducible] def Tele.choice {Δ Γ : Ctx} {a : Ty} (T : Tele Δ Γ) (p : List Nat) (ea eb : Tm Γ a)
    (fa fb : Env Γ → Val a) (ha : DetT ea fa) (hb : DetT eb fb) : Tele Δ (a :: Γ) :=
  .tree T (.node p (.leaf ha) (.leaf hb))

namespace Tele

variable {Δ : Ctx}

/-- The bindings as `let`s around a body, outermost first. -/
def wrap {c : Ty} : {Γ : Ctx} → Tele Δ Γ → Tm Γ c → Tm Δ c
  | _, .nil, t => t
  | _, @free _ _ _ _ _ _ _ _ T _, t => T.wrap (.let_ .free t)
  | _, .det T e _ _, t => T.wrap (.let_ e t)
  | _, @tree _ _ _ T e _, t => T.wrap (.let_ e t)

/-- The joint readers' realisation of the bindings over the public one. -/
def env : {Γ : Ctx} → Tele Δ Γ → (Valuation → Env Δ) → Valuation → Env Γ
  | _, .nil, E => E
  | _, @free _ _ α _ _ _ _ _ T p, E => extE α p (T.env E)
  | _, .det T _ f _, E => fun σ => .cons (f (T.env E σ)) (T.env E σ)
  | _, .tree T A, E => fun σ => .cons (A.val σ (T.env E σ)) (T.env E σ)

/-- **The table of roots** (Y1): the root of each `free` entry and the roots reserved for each choice,
one per binary decision of its tree; a deterministic entry consumes none. -/
def roots : {Γ : Ctx} → Tele Δ Γ → List (List Nat)
  | _, .nil => []
  | _, @free _ _ _ _ _ _ _ _ T p => p :: T.roots
  | _, .det T _ _ _ => T.roots
  | _, .tree T A => A.roots ++ T.roots

/-- Each `free` entry's root holds its type code in `S`. Decidable on a concrete context. -/
def Typed (S : KicsLean.TypingCtx) : {Γ : Ctx} → Tele Δ Γ → Prop
  | _, .nil => True
  | _, @free _ _ α _ _ _ _ _ T p => S p = some (.data (HoleScalar.code α)) ∧ T.Typed S
  | _, .det T _ _ _ => T.Typed S
  | _, .tree T A => (∀ q ∈ A.roots, S q = some .branch) ∧ T.Typed S

instance instDecTyped (S : KicsLean.TypingCtx) : {Γ : Ctx} → (T : Tele Δ Γ) → Decidable (T.Typed S)
  | _, .nil => isTrue trivial
  | _, @free _ _ α _ _ _ _ _ T p =>
    have := instDecTyped S T
    inferInstanceAs (Decidable (S p = some (.data (HoleScalar.code α)) ∧ T.Typed S))
  | _, .det T _ _ _ => instDecTyped S T
  | _, .tree T A =>
    have := instDecTyped S T
    inferInstanceAs (Decidable ((∀ q ∈ A.roots, S q = some .branch) ∧ T.Typed S))

/-- **The source environments the bindings derive over `ρ₀`**: any value for a `free` entry, the
deterministic value for a `det` one. -/
inductive Over : {Γ : Ctx} → Tele Δ Γ → Env Δ → Env Γ → Prop
  | nil {ρ₀ : Env Δ} : Over .nil ρ₀ ρ₀
  | free {Γ : Ctx} {α β : Type} [KicsLean.Semantics α β] {a : Ty} [Faithful β a]
      [HoleScalar α β a] {T : Tele Δ Γ} {p : List Nat} {ρ₀ : Env Δ} {ρ : Env Γ} (y : Val a) :
      Over T ρ₀ ρ → Over (Tele.free (α := α) T p) ρ₀ (.cons y ρ)
  | det {Γ : Ctx} {a : Ty} {T : Tele Δ Γ} {e : Tm Γ a} {f : Env Γ → Val a} {hf : DetT e f}
      {ρ₀ : Env Δ} {ρ : Env Γ} : Over T ρ₀ ρ → Over (.det T e f hf) ρ₀ (.cons (f ρ) ρ)
  /-- Step G10.1, G11.4: a choice binds any value its term derives (`⊥` with no decision yet). -/
  | tree {Γ : Ctx} {a : Ty} {T : Tele Δ Γ} {e : Tm Γ a} {A : Cleap.Bridge.ChoicePick.Alts e}
      {ρ₀ : Env Δ} {ρ : Env Γ} {w : Val a} :
      Over T ρ₀ ρ → Derives ρ e w → Over (.tree T A) ρ₀ (.cons w ρ)

/-- **The open term, in the source** (D3, D6): `T.wrap t` derives `v` exactly when `t` derives it
in an environment the bindings derive. -/
theorem derives_wrap_iff {c : Ty} : {Γ : Ctx} → (T : Tele Δ Γ) → (t : Tm Γ c) → (ρ₀ : Env Δ) →
    (v : Val c) → (Derives ρ₀ (T.wrap t) v ↔ ∃ ρ, T.Over ρ₀ ρ ∧ Derives ρ t v)
  | _, .nil, t, ρ₀, v => by
    constructor
    · intro h; exact ⟨ρ₀, .nil, h⟩
    · rintro ⟨ρ, ho, h⟩; cases ho; exact h
  | _, @free _ _ α _ _ _ _ _ T p, t, ρ₀, v => by
    show Derives ρ₀ (T.wrap (.let_ .free t)) v ↔ _
    rw [derives_wrap_iff T _ ρ₀ v]
    constructor
    · rintro ⟨ρ, ho, h⟩
      obtain ⟨u, -, hu⟩ := Derives.let_iff.mp h
      exact ⟨_, .free (α := α) (p := p) u ho, hu⟩
    · rintro ⟨_, ho, h⟩
      cases ho with
      | free y ho => exact ⟨_, ho, Derives.let_iff.mpr ⟨y, .free, h⟩⟩
  | _, .det T e f hf, t, ρ₀, v => by
    show Derives ρ₀ (T.wrap (.let_ e t)) v ↔ _
    rw [derives_wrap_iff T _ ρ₀ v]
    constructor
    · rintro ⟨ρ, ho, h⟩
      exact ⟨_, .det ho, (derives_let_det hf).mp h⟩
    · rintro ⟨_, ho, h⟩
      cases ho with
      | det ho => exact ⟨_, ho, (derives_let_det hf).mpr h⟩
  | _, @tree _ _ _ T e A, t, ρ₀, v => by
    show Derives ρ₀ (T.wrap (.let_ e t)) v ↔ _
    rw [derives_wrap_iff T _ ρ₀ v]
    constructor
    · rintro ⟨ρ, ho, h⟩
      obtain ⟨u, du, hu⟩ := Derives.let_iff.mp h
      exact ⟨_, .tree ho du, hu⟩
    · rintro ⟨_, ho, h⟩
      cases ho with
      | tree ho du => exact ⟨_, ho, Derives.let_iff.mpr ⟨_, du, h⟩⟩

/-- The realisation is an environment the bindings derive over the public one. -/
theorem over_env : {Γ : Ctx} → (T : Tele Δ Γ) → (E : Valuation → Env Δ) → (σ : Valuation) →
    T.Over (E σ) (T.env E σ)
  | _, .nil, _, _ => .nil
  | _, @free _ _ α _ _ _ _ _ T p, E, σ => .free (α := α) (p := p) _ (over_env T E σ)
  | _, .det T _ _ _, E, σ => .det (over_env T E σ)
  | _, .tree T A, E, σ => .tree (over_env T E σ) (A.derives_val σ _)

/-- The root assignment realising `ρ`: each `free` entry's root the ground term of a total value
above its value in `ρ`. -/
def asg : {Γ : Ctx} → Tele Δ Γ → Env Γ → (List Nat → KicsLean.GTerm) → (List Nat → KicsLean.GTerm)
  | _, .nil, _, f => f
  | _, @free _ _ α _ _ _ _ _ T p, .cons w ρ, f => upd (T.asg ρ f) p (HoleScalar.gr (α := α) (HoleScalar.top α w))
  | _, .det T _ _ _, .cons _ ρ, f => T.asg ρ f
  | _, .tree T A, .cons w ρ, f => A.asg ρ w (T.asg ρ f)

theorem asg_typed {S : KicsLean.TypingCtx} : {Γ : Ctx} → (T : Tele Δ Γ) → T.Typed S → (ρ : Env Γ) →
    {f : List Nat → KicsLean.GTerm} → Cleap.Bridge.PairEnvKit.RootsTyped S f →
    Cleap.Bridge.PairEnvKit.RootsTyped S (T.asg ρ f)
  | _, .nil, _, _, _, hf => hf
  | _, @free _ _ _ _ _ _ _ _ T _, ht, .cons _ ρ, _, hf =>
    Cleap.Bridge.PairEnvKit.rootsTyped_upd (asg_typed T ht.2 ρ hf) ht.1 (HoleScalar.gr_matches _)
  | _, .det T _ _ _, ht, .cons _ ρ, _, hf => asg_typed T ht ρ hf
  | _, .tree T A, ht, .cons w ρ, _, hf =>
    Cleap.Bridge.PairEnvKit.rootsTyped_alts A ht.1 ρ w (asg_typed T ht.2 ρ hf)

/-- **The environment is below the realisation** at every valuation whose roots hold `asg`'s ground
terms, when the public part is below. A deterministic entry is bounded by monotonicity. -/
theorem le_env : {Γ : Ctx} → (T : Tele Δ Γ) → T.roots.Nodup → {ρ₀ : Env Δ} → {ρ : Env Γ} →
    T.Over ρ₀ ρ → (E : Valuation → Env Δ) → (σ : Valuation) → Env.Le ρ₀ (E σ) →
    (f : List Nat → KicsLean.GTerm) → (∀ q, q ∈ T.roots → σ (.prog q) = T.asg ρ f q) →
    Env.Le ρ (T.env E σ)
  | _, .nil, _, _, _, ho, _, _, h₀, _, _ => by cases ho; exact h₀
  | _, @free _ _ α _ _ a _ _ T p, hn, _, _, ho, E, σ, h₀, f, hg => by
    cases ho with
    | free y ho =>
      have hnd : p ∉ T.roots ∧ T.roots.Nodup := List.nodup_cons.mp hn
      have hp : σ (.prog p) = HoleScalar.gr (α := α) (HoleScalar.top α y) := by
        rw [hg p List.mem_cons_self]
        show upd _ p _ p = _
        unfold upd; rw [ite_eq_left rfl]
      refine Cleap.Source.Env.Le.cons ?_ (le_env T hnd.2 ho E σ h₀ f fun q hq => ?_)
      · show y ⊑ Cleap.Bridge.PairEnv.valOf (a := a) σ (HoleScalar.hole (α := α) (.prog p))
        rw [Cleap.Bridge.PairEnvKit.valOf_hole (α := α) hp]
        exact HoleScalar.le_top y
      · rw [hg q (List.mem_cons_of_mem _ hq)]
        show upd _ p _ q = _
        unfold upd
        rw [ite_eq_right (fun (e : q = p) => hnd.1 (e ▸ hq))]
  | _, .det T _ fd hd, hn, _, _, ho, E, σ, h₀, f, hg => by
    cases ho with
    | det ho =>
      have hρ := le_env T hn ho E σ h₀ f hg
      exact Cleap.Source.Env.Le.cons (hd.mono _ _ hρ) hρ
  | _, .tree T A, hn, _, _, ho, E, σ, h₀, f, hg => by
    cases ho with
    | @tree _ _ _ _ _ _ ρ w ho d =>
      have hs := Cleap.Bridge.ChoicePick.nodup_parts hn
      have hρ := le_env T hs.2.1 ho E σ h₀ f fun q hq => by
        rw [hg q (List.mem_append_right _ hq)]
        exact A.asg_off ρ w _ fun hm => hs.2.2 q hm hq
      exact Cleap.Source.Env.Le.cons
        (A.le_val hs.1 hρ d (T.asg ρ f) fun q hq => hg q (List.mem_append_left _ hq)) hρ

/-- **H3, one value for all reads** (step G11.4): the realisation stores the value the tree's decisions
pick once, so every read of the bound variable is that value. -/
theorem env_tree_here {Γ : Ctx} {a : Ty} (T : Tele Δ Γ) {e : Tm Γ a}
    (A : Cleap.Bridge.ChoicePick.Alts e) (E : Valuation → Env Δ) (σ : Valuation) :
    ((Tele.tree T A).env E σ).get .here = A.val σ (T.env E σ) := rfl

end Tele

/-! ## The realisation (H5 generalised: one merge over the telescope's roots) -/

/-- The source environments of the telescope over a realisation: the public part read off `σ₀`,
the bindings derived over it; `σ₀` canonical on the interface. -/
def overTele {Δ Γ : Ctx} (X : Interface) (pub : Nat → Valuation → Env Δ) (T : Tele Δ Γ) :
    Nat → Valuation → Env Γ → Prop :=
  fun n₀ σ₀ ρ => CanonOn X σ₀ ∧ T.Over (pub n₀ σ₀) ρ

/-- **The realisation of the telescope, keeping E2**: the values of its `free` entries on their
roots (pairwise distinct, outside the interface), in one merge; everything on the interface's roots
is `σ₀`'s. No premise about a guard or a result (step G11.1): the extension depends on the
telescope alone. -/
theorem realise_tele {S : KicsLean.TypingCtx} {Δ Γ : Ctx} {X : Interface}
    {pub : Nat → Valuation → Env Δ} (hX : EnvReads X pub) (T : Tele Δ Γ)
    (ht : T.Typed S) (hn : T.roots.Nodup) (hd : ∀ q, q ∈ T.roots → q ∉ X.roots)
    (n₀ : Nat) (σ₀ : Valuation) (ρ : Env Γ) (h₀ : OK S σ₀) (ho : overTele X pub T n₀ σ₀ ρ) :
    ∃ n σ, PubExt X (Dom S X) pub n₀ σ₀ n σ ∧ OK S σ ∧ Env.Le ρ (T.env (pub n) σ) := by
  obtain ⟨hcan, ho⟩ := ho
  let σ := merge T.roots (KicsLean.Valuation.ofRoots (T.asg ρ (base S))) σ₀
  have hσ : OK S σ := Cleap.Bridge.PairFrame.merge_ok (Cleap.Bridge.PairEnvKit.ok_ofRoots
    (T.asg_typed ht ρ (Cleap.Bridge.PairEnvKit.rootsTyped_base S))) h₀
  have hag : X.Agree σ₀ σ := agree_of_roots
    (Cleap.Bridge.PairFrame.merge_right (fun q hq hm => hd q hm hq) _ _)
  have hle : Env.Le ρ (T.env (pub n₀) σ) := by
    refine T.le_env hn ho (pub n₀) σ ?_ (base S) fun q hq => ?_
    · rw [hX n₀ n₀ σ₀ σ hag]; exact fun _ _ => Cleap.Source.Le.refl _
    · exact Cleap.Bridge.PairFrame.merge_left T.roots _ σ₀ (.prog q) hq
  exact ⟨n₀, σ, ⟨hag, PubExt.earlier_of_agree hX hag, hσ, canonOn_invariant X σ₀ σ hag hcan⟩,
    hσ, hle⟩

/-- The realisation, in the form the guarded rule reads (step G9.4; statement unchanged). -/
theorem realises_tele {β : Type} {c : Ty} [Faithful β c] {S : KicsLean.TypingCtx} {Δ Γ : Ctx}
    {X : Interface} {pub : Nat → Valuation → Env Δ} (hX : EnvReads X pub) (T : Tele Δ Γ)
    (ht : T.Typed S) (hn : T.roots.Nodup) (hd : ∀ q, q ∈ T.roots → q ∉ X.roots)
    (ec : Tm Γ .bit) (e : Tm Γ c) :
    RealisesUpTo (β := β) S (overTele X pub T) (PubExt X (Dom S X) pub)
      (fun n => T.env (pub n)) ec e :=
  fun n₀ σ₀ ρ _ h₀ ho _ _ => realise_tele hX T ht hn hd n₀ σ₀ ρ h₀ ho

/-! ## C4: soundness and coverage over a telescope -/

section ReadersTele

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.ApproxOrder α]
  [KicsLean.Semantics α β] [KicsLean.Simulates α β] [TermTyping α β] [BranchTerm α β]
  [KicsLean.LawfulBProbe α] [KicsLean.LegalShape α] [KicsLean.LegalProbe α (β := β)]
  [KicsLean.DemandBound α (β := β)] [JointSem α β] [LawfulJoint α β]
  {c : Ty} [Faithful β c]

omit [KicsLean.ApproxOrder α] [KicsLean.LawfulBProbe α] [KicsLean.LegalShape α]
  [KicsLean.LegalProbe α (β := β)] [KicsLean.DemandBound α (β := β)] in
/-- **Soundness over a telescope, for any body** (step G11.1, Y1): a represented value is in the
graph of `T.wrap e` at its valuation. There is no guard in the statement: a query without one is
read by its result alone, and a guarded query is the body `c &> e` (`graphSound_of_readers_tele`). -/
theorem graphSound_of_tele {S : KicsLean.TypingCtx} {Δ Γ : Ctx} {X : Interface}
    {pub : Nat → Valuation → Env Δ} (hX : EnvReads X pub) (T : Tele Δ Γ) {e : Tm Γ c}
    {R : Nat → Valuation → β → Prop} {P : Program α}
    (hG : ∀ n, KicsLean.Simulates.Good [] (P n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (hP : ∀ n σ (w : β), OK S σ → (JointSem.semA σ (P n Supply.root) = .value w ↔ R n σ w))
    (sR : ∀ n σ (w : β), OK S σ → R n σ w → Derives (T.env (pub n) σ) e (Faithful.enc w)) :
    GraphSound (envQuery X pub hX (T.wrap e)) (CandRep S P scalarView) := by
  apply graphSound_of_semA hG ht
  intro n σ b v hc hw hs hv
  have hσ : OK S σ := ⟨hc, hw⟩
  have hr := (hP n σ b hσ).mp ((LawfulJoint.semA_eq σ _).symm.trans hs)
  cases hv
  refine ⟨Faithful.total b, ?_⟩
  rw [hX 0 n σ σ (Interface.Agree.refl _ _)]
  exact (T.derives_wrap_iff _ _ _).mpr ⟨_, T.over_env (pub n) σ, sR n σ b hσ hr⟩

omit [KicsLean.ApproxOrder α] [KicsLean.LawfulBProbe α] [KicsLean.LegalShape α]
  [KicsLean.LegalProbe α (β := β)] [KicsLean.DemandBound α (β := β)] in
/-- **C4, soundness over a telescope**: a represented value is in the graph of the open term
`T.wrap (c &> e)` at its valuation; the `free` entries' values are existential in the graph. The body
`c &> e` of `graphSound_of_tele`. -/
theorem graphSound_of_readers_tele {S : KicsLean.TypingCtx} {Δ Γ : Ctx} {X : Interface}
    {pub : Nat → Valuation → Env Δ} (hX : EnvReads X pub) (T : Tele Δ Γ)
    {ec : Tm Γ .bit} {e : Tm Γ c}
    {G : Nat → Valuation → Prop} {R : Nat → Valuation → β → Prop} {P : Program α}
    (hG : ∀ n, KicsLean.Simulates.Good [] (P n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (hP : ∀ n σ (w : β), OK S σ → (JointSem.semA σ (P n Supply.root) = .value w ↔ G n σ ∧ R n σ w))
    (sG : ∀ n σ, OK S σ → G n σ → Derives (T.env (pub n) σ) ec .one)
    (sR : ∀ n σ (w : β), OK S σ → R n σ w → Derives (T.env (pub n) σ) e (Faithful.enc w)) :
    GraphSound (envQuery X pub hX (T.wrap (.guard ec e))) (CandRep S P scalarView) :=
  graphSound_of_tele hX T hG ht hP fun n σ b hσ h =>
    Derives.guard_iff.mpr (.inr ⟨sG n σ hσ h.1, sR n σ b hσ h.2⟩)

/-- **Coverage over a telescope, from a valuation that keeps the interface** (steps G15.1, G17.2): the premise asks of
an environment over the domain's witness, in which the body derives a total value, that the program has it at some fuel
and at some valuation of the domain that agrees with the witness on the interface. -/
theorem graphCovers_of_tele_agree {S : KicsLean.TypingCtx} {Δ Γ : Ctx} {X : Interface}
    {pub : Nat → Valuation → Env Δ} (hX : EnvReads X pub) (T : Tele Δ Γ)
    {e : Tm Γ c}
    (sch : ISchedule) (hR : ResourceProgress sch) (hLf : LeafProgress sch) (P : Refining α)
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KeyCons (β := β) σ (P.run n Supply.root))
    (hL : ∀ n, LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, BBranching S (P.run n Supply.root) A)
    (hk : ∀ n₀ σ₀ ρ (w : β), OK S σ₀ → overTele X pub T n₀ σ₀ ρ → Derives ρ e (Faithful.enc w) →
      ∃ m σ, X.Agree σ₀ σ ∧ Dom S X σ ∧ OK S σ ∧ JointSem.semA σ (P.run m Supply.root) = .value w) :
    GraphCovers (Dom S X) (envQuery X pub hX (T.wrap e))
      (LateRep S sch P.run scalarView) := by
  rintro ρ ⟨σ₀, ⟨hadm, hcan⟩, hag₀⟩ v ⟨hv, hd⟩
  obtain ⟨b, rfl⟩ := Faithful.onto (β := β) hv
  have hσ₀ : OK S σ₀ := hadm
  have hd₀ : Derives (pub 0 σ₀) (T.wrap e) (Faithful.enc b) := hX 0 0 ρ σ₀ hag₀ ▸ hd
  obtain ⟨ρ', ho, hgd⟩ := (T.derives_wrap_iff _ _ _).mp hd₀
  obtain ⟨n, σ, hag, hdom, hσ, hs⟩ := hk 0 σ₀ ρ' b hσ₀ ⟨hcan, ho⟩ hgd
  have hs' : BranchTerm.semA σ (P.run n Supply.root) = .value b :=
    (LawfulJoint.semA_eq σ _).trans hs
  obtain ⟨d, br, t, hD, hI⟩ := KicsLean.derivation_of_semA_legal (hG n) (ht n) (hK n σ)
    (KicsLean.LegalS.refsLegal (hL n)) hσ.1 hσ.2 hs'
  have hw : scalarView σ b = some (Faithful.enc b) := rfl
  refine ⟨σ, hdom, hag₀.trans hag, fun slice => ⟨?_, ?_⟩⟩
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

/-- **Coverage over a telescope, from a value at some fuel** (step G15.1): the premise asks of a body that
derives a total value in the realisation only that the program has it at **some** fuel, so it serves a
program that spends fuel before it posts (`graphCovers_of_tele` is the case of the same fuel). At every public assignment of the
domain, every value of the graph of `T.wrap e` is represented late at a valuation of the domain
agreeing with it on the interface: the telescope's realisation of the domain's witness
(`realise_tele`). -/
theorem graphCovers_of_tele_fuel {S : KicsLean.TypingCtx} {Δ Γ : Ctx} {X : Interface}
    {pub : Nat → Valuation → Env Δ} (hX : EnvReads X pub) (T : Tele Δ Γ)
    {e : Tm Γ c}
    (sch : ISchedule) (hR : ResourceProgress sch) (hLf : LeafProgress sch) (P : Refining α)
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KeyCons (β := β) σ (P.run n Supply.root))
    (hL : ∀ n, LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, BBranching S (P.run n Supply.root) A)
    (hext : ∀ n₀ σ₀ ρ (w : β), OK S σ₀ → overTele X pub T n₀ σ₀ ρ → Derives ρ e (Faithful.enc w) →
      ∃ n σ, PubExt X (Dom S X) pub n₀ σ₀ n σ ∧ OK S σ ∧ Env.Le ρ (T.env (pub n) σ))
    (hk : ∀ n σ (w : β), OK S σ → Derives (T.env (pub n) σ) e (Faithful.enc w) →
      ∃ m, JointSem.semA σ (P.run m Supply.root) = .value w) :
    GraphCovers (Dom S X) (envQuery X pub hX (T.wrap e))
      (LateRep S sch P.run scalarView) :=
  graphCovers_of_tele_agree hX T sch hR hLf P hG ht hK hL hA fun n₀ σ₀ ρ w h₀ ho d => by
    obtain ⟨n, σ, hx, hσ, hle⟩ := hext n₀ σ₀ ρ w h₀ ho d
    obtain ⟨m, hs⟩ := hk n σ w hσ (d.env_mono hle)
    exact ⟨m, σ, hx.agree, hx.dom, hσ, hs⟩

/-- **Coverage of a program with an unknown behind a guard** (step G17.2): the program has the value at a valuation that
agrees with the realisation on the roots `Y` in scope in front of the guard, which contain the interface. -/
theorem graphCovers_of_tele_scoped {S : KicsLean.TypingCtx} {Δ Γ : Ctx} {X : Interface}
    {pub : Nat → Valuation → Env Δ} (hX : EnvReads X pub) (T : Tele Δ Γ)
    {e : Tm Γ c}
    (sch : ISchedule) (hR : ResourceProgress sch) (hLf : LeafProgress sch) (P : Refining α)
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KeyCons (β := β) σ (P.run n Supply.root))
    (hL : ∀ n, LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, BBranching S (P.run n Supply.root) A)
    (hext : ∀ n₀ σ₀ ρ (w : β), OK S σ₀ → overTele X pub T n₀ σ₀ ρ → Derives ρ e (Faithful.enc w) →
      ∃ n σ, PubExt X (Dom S X) pub n₀ σ₀ n σ ∧ OK S σ ∧ Env.Le ρ (T.env (pub n) σ))
    {Y : Cleap.Bridge.PairFrame.Roots} (hY : ∀ q, q ∈ X.roots → q ∈ Y)
    (hk : ∀ n σ (w : β), OK S σ → Derives (T.env (pub n) σ) e (Faithful.enc w) →
      ∃ m σ', OK S σ' ∧ Cleap.Bridge.PairFrame.AgreeRoots Y σ' σ ∧ JointSem.semA σ' (P.run m Supply.root) = .value w) :
    GraphCovers (Dom S X) (envQuery X pub hX (T.wrap e))
      (LateRep S sch P.run scalarView) :=
  graphCovers_of_tele_agree hX T sch hR hLf P hG ht hK hL hA fun n₀ σ₀ ρ w h₀ ho d => by
    obtain ⟨n, σ, hx, hσ, hle⟩ := hext n₀ σ₀ ρ w h₀ ho d
    obtain ⟨m, σ', hσ', ha, hs⟩ := hk n σ w hσ (d.env_mono hle)
    have hag : X.Agree σ σ' := agree_of_roots (ha.mono hY)
    exact ⟨m, σ', hx.agree.trans hag, ⟨hσ', canonOn_invariant X σ σ' hag hx.dom.2⟩, hσ', hs⟩

/-- **Coverage over a telescope, for any body** (step G11.1, Y1): at every public assignment of the
domain, every value of the graph of `T.wrap e` is represented late at a valuation of the domain
agreeing with it on the interface: the telescope's realisation of the domain's witness
(`realise_tele`). -/
theorem graphCovers_of_tele {S : KicsLean.TypingCtx} {Δ Γ : Ctx} {X : Interface}
    {pub : Nat → Valuation → Env Δ} (hX : EnvReads X pub) (T : Tele Δ Γ)
    {e : Tm Γ c} {R : Nat → Valuation → β → Prop}
    (sch : ISchedule) (hR : ResourceProgress sch) (hLf : LeafProgress sch) (P : Refining α)
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KeyCons (β := β) σ (P.run n Supply.root))
    (hL : ∀ n, LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, BBranching S (P.run n Supply.root) A)
    (hP : ∀ n σ (w : β), OK S σ →
      (JointSem.semA σ (P.run n Supply.root) = .value w ↔ R n σ w))
    (hext : ∀ n₀ σ₀ ρ (w : β), OK S σ₀ → overTele X pub T n₀ σ₀ ρ → Derives ρ e (Faithful.enc w) →
      ∃ n σ, PubExt X (Dom S X) pub n₀ σ₀ n σ ∧ OK S σ ∧ Env.Le ρ (T.env (pub n) σ))
    (hk : ∀ n σ (w : β), OK S σ → Derives (T.env (pub n) σ) e (Faithful.enc w) → R n σ w) :
    GraphCovers (Dom S X) (envQuery X pub hX (T.wrap e))
      (LateRep S sch P.run scalarView) :=
  graphCovers_of_tele_fuel hX T sch hR hLf P hG ht hK hL hA hext
    fun n σ w hσ d => ⟨n, (hP n σ w hσ).mpr (hk n σ w hσ d)⟩

/-- **C4, coverage over a telescope**: at every public assignment of the domain, every value of the
graph of `T.wrap (c &> e)` is represented late at a valuation of the domain agreeing with it on the
interface: the telescope's realisation of the domain's witness (`realises_tele`). -/
theorem graphCovers_of_readers_tele {S : KicsLean.TypingCtx} {Δ Γ : Ctx} {X : Interface}
    {pub : Nat → Valuation → Env Δ} (hX : EnvReads X pub) (T : Tele Δ Γ)
    {ec : Tm Γ .bit} {e : Tm Γ c}
    {G : Nat → Valuation → Prop} {R : Nat → Valuation → β → Prop}
    (sch : ISchedule) (hR : ResourceProgress sch) (hLf : LeafProgress sch) (P : Refining α)
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KeyCons (β := β) σ (P.run n Supply.root))
    (hL : ∀ n, LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, BBranching S (P.run n Supply.root) A)
    (hP : ∀ n σ (w : β), OK S σ →
      (JointSem.semA σ (P.run n Supply.root) = .value w ↔ G n σ ∧ R n σ w))
    (hext : RealisesUpTo (β := β) S (overTele X pub T) (PubExt X (Dom S X) pub)
      (fun n => T.env (pub n)) ec e)
    (hk : Keeps S (fun n => T.env (pub n)) ec e G R) :
    GraphCovers (Dom S X) (envQuery X pub hX (T.wrap (.guard ec e)))
      (LateRep S sch P.run scalarView) :=
  -- A guarded body that derives a total value has derived the guard and the result.
  have split : ∀ {ρ : Env Γ} {b : β}, Derives ρ (.guard ec e) (Faithful.enc b) →
      Derives ρ ec .one ∧ Derives ρ e (Faithful.enc b) := fun {_} {b} h =>
    (Derives.guard_iff.mp h).resolve_left fun hbot =>
      absurd (hbot ▸ Faithful.total b) (by intro t; cases t)
  graphCovers_of_tele hX T sch hR hLf P hG ht hK hL hA hP
    (fun n₀ σ₀ ρ w h₀ ho d => hext n₀ σ₀ ρ w h₀ ho (split d).1 (split d).2)
    (fun n σ w hσ d => hk n σ w hσ (split d).1 (split d).2)

end ReadersTele

section NoGuard

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [TermTyping α β] [BranchTerm α β] [JointSem α β] [LawfulJoint α β]

/-- **The joint meaning of a program without a guard** (step G11.1, Y1): the same term `t` at the
root at every fuel, with no atom in it, has the value `w` exactly when `t` does. Nothing is
evaluated besides the result. -/
theorem semA_noGuard {S : KicsLean.TypingCtx} {P : Program α} {t : α}
    (h : ∀ n, P n Supply.root = t) (na : BranchTerm.NoAtom t) (n : Nat) (σ : Valuation) (w : β)
    (_ : OK S σ) :
    JointSem.semA σ (P n Supply.root) = .value w ↔ KicsLean.Instance σ t w := by
  rw [h n, ← LawfulJoint.semA_eq, BranchTerm.noAtom_semA σ na]
  unfold KicsLean.Instance
  constructor <;> intro h <;> simp_all

/-- **The joint source theorem of a program without a guard** (step G11.1, Y1): with no atom in the
program its binding and joint meanings are one, so the claims' route (`#logic_derive_claims`) takes
the same theorem as a query with a guard. -/
theorem _root_.Cleap.Bridge.SourceLevel.joint_of_noGuard {c : Ty} {S : KicsLean.TypingCtx}
    {e : Tm [] c} {enc : β → Val c} {P : Program α} {t : α}
    (h : ∀ n, P n Supply.root = t) (na : BranchTerm.NoAtom t)
    (hs : Cleap.Bridge.SourceLevel S e enc P) : Cleap.Bridge.SourceLevelA S e enc P :=
  (Cleap.Bridge.SourceLevel.iff_joint fun n σ => by
    rw [h n, ← LawfulJoint.semA_eq, BranchTerm.noAtom_semA σ na]).mp hs

end NoGuard

/-! ## G8.3's two binders as an instance (statements unchanged) -/

section Two

variable {α₁ β₁ α₂ β₂ : Type} [KicsLean.Semantics α₁ β₁] [KicsLean.Semantics α₂ β₂] {a₁ a₂ : Ty}
  [Faithful β₁ a₁] [Faithful β₂ a₂] [HoleScalar α₁ β₁ a₁] [HoleScalar α₂ β₂ a₂]

/-- Two `free` entries wrap a body as G8.3's two `let`s. -/
theorem tele_two_wrap {Δ : Ctx} {c : Ty} (p₁ p₂ : List Nat) (t : Tm (a₂ :: a₁ :: Δ) c) :
    (Tele.free (α := α₂) (Tele.free (α := α₁) (Tele.nil (Δ := Δ)) p₁) p₂).wrap t =
      .let_ .free (.let_ .free t) := rfl

/-- ... and realise them as G8.3's `extE` after `extE`. -/
theorem tele_two_env {Δ : Ctx} (p₁ p₂ : List Nat) (pub : Valuation → Env Δ) :
    (Tele.free (α := α₂) (Tele.free (α := α₁) (Tele.nil (Δ := Δ)) p₁) p₂).env pub =
      extE α₂ p₂ (extE α₁ p₁ pub) := rfl

end Two

end Cleap.Bridge.Graph

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.Graph.Tele.derives_wrap_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.Graph.Tele.derives_wrap_iff
/-- info: 'Cleap.Bridge.Graph.realises_tele' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.Graph.realises_tele
/-- info: 'Cleap.Bridge.Graph.graphSound_of_readers_tele' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.Graph.graphSound_of_readers_tele
/-- info: 'Cleap.Bridge.Graph.graphCovers_of_readers_tele' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.Graph.graphCovers_of_readers_tele
/--
info: 'Cleap.Bridge.Graph.realise_tele' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.Graph.realise_tele
/--
info: 'Cleap.Bridge.Graph.graphSound_of_tele' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.Graph.graphSound_of_tele
/--
info: 'Cleap.Bridge.Graph.graphCovers_of_tele' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms Cleap.Bridge.Graph.graphCovers_of_tele
/--
info: 'Cleap.Bridge.Graph.semA_noGuard' depends on axioms: [propext]
-/
#guard_msgs in #print axioms Cleap.Bridge.Graph.semA_noGuard
/--
info: 'Cleap.Bridge.SourceLevel.joint_of_noGuard' does not depend on any axioms
-/
#guard_msgs in #print axioms Cleap.Bridge.SourceLevel.joint_of_noGuard
