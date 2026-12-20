import Cleap.Bridge.Graph
import Cleap.Bridge.PairEnvJoint
import Cleap.Bridge.CoverJoint
import Cleap.Bridge.PairEnvKit
import Cleap.Bridge.FaithfulProd

/-!
# Cleap.Bridge.GraphPair: the graph of a guarded query read by the joint readers (step G4.1, G4.2)

doc/TASK-G4.md M1–M3; Fable's ruling on G4 (1b). Step G3's graph theorems are proved from the
number pairing (`Snd`, `CmpF`); a query whose public input is a pair is read instead by the joint
readers of step V11 (`PairEnvJoint`): a guard reader `G` and a result reader `R` over an
environment `env n σ` read off a valuation. This module states the graph of such a query at a
fixed public assignment and proves both halves from the readers:

* **The query** `envQuery X env Q`: interface `X`, graph `Total v ∧ Derives (env 0 ρ) Q v`. The
  environment must read only the interface, at every fuel (`EnvReads`); then the graph is invariant
  (Y3) and no fuel is singled out.
* **Soundness** (`graphSound_of_readers`): every candidate represents a value of the graph at its
  valuation; by the program's meaning (`graphSound_of_semA`), the readers' agreement with it (`hP`)
  and the readers' soundness (`sG`, `sR`).
* **Coverage** (`graphCovers_of_readers`): for every public assignment of the domain and every
  value of the graph there, the domain's own witness `σ₀` represents it late. The readers keep the
  valuation (`Keeps`, M1), so the rule at one valuation (`env_at`) gives the program's value at
  `σ₀` itself: agreement on the interface is by construction, and no realisation is chosen.

Not about any query; `Cleap/Bridge/G4Query.lean` instantiates it at the public pair.
-/

namespace Cleap.Bridge.Graph

open KicsLean (Valuation Program Supply TermTyping BranchTerm ISchedule Coherent
  KeyCons LegalS BBranching Refining JointSem LawfulJoint)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Graph (Query GraphSound GraphCovers)
open Cleap.Source (Val Derives Total Tm Env Ctx Ty)
open Cleap.Bridge.PairFrame (OK)
open Cleap.Bridge.PairEnvJoint (Keeps env_at)

/-- **The environment reads only the interface**, at every fuel. -/
def EnvReads {Γ : Ctx} (X : Interface) (env : Nat → Valuation → Env Γ) : Prop :=
  ∀ n m σ τ, X.Agree σ τ → env n σ = env m τ

/-- **The graph of an environment query** (X2): `v` is total, and the open term derives it in the
environment read off the public assignment. -/
def envGraph {Γ : Ctx} {a : Ty} (env : Nat → Valuation → Env Γ) (Q : Tm Γ a) (ρ : Valuation)
    (v : Val a) : Prop :=
  Total v ∧ Derives (env 0 ρ) Q v

theorem envGraph_invariant {Γ : Ctx} {a : Ty} {X : Interface} {env : Nat → Valuation → Env Γ}
    (h : EnvReads X env) (Q : Tm Γ a) (v : Val a) : X.Invariant (envGraph env Q · v) := by
  intro σ τ hag ⟨ht, hd⟩
  exact ⟨ht, h 0 0 σ τ hag ▸ hd⟩

/-- **The query of an environment**: positive polarity, interface `X`, graph `envGraph`. -/
def envQuery {Γ : Ctx} {a : Ty} (X : Interface) (env : Nat → Valuation → Env Γ)
    (h : EnvReads X env) (Q : Tm Γ a) : Query (Val a) where
  sign := true
  iface := X
  graph := envGraph env Q
  invariant := envGraph_invariant h Q

section Readers

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.ApproxOrder α]
  [KicsLean.Semantics α β] [KicsLean.Simulates α β] [TermTyping α β] [BranchTerm α β]
  [KicsLean.LawfulBProbe α] [KicsLean.LegalShape α] [KicsLean.LegalProbe α (β := β)]
  [KicsLean.DemandBound α (β := β)] [JointSem α β] [LawfulJoint α β]
  {c : Ty} [Faithful β c]

omit [KicsLean.ApproxOrder α] [KicsLean.LawfulBProbe α] [KicsLean.LegalShape α]
  [KicsLean.LegalProbe α (β := β)] [KicsLean.DemandBound α (β := β)] in
/-- **Soundness from the readers** (M3, first statement): at every valuation, a represented value
is in the graph there. -/
theorem graphSound_of_readers {S : KicsLean.TypingCtx} {Γ : Ctx} {X : Interface}
    {env : Nat → Valuation → Env Γ} (hX : EnvReads X env) {ec : Tm Γ .bit} {e : Tm Γ c}
    {G : Nat → Valuation → Prop} {R : Nat → Valuation → β → Prop} {P : Program α}
    (hG : ∀ n, KicsLean.Simulates.Good [] (P n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (hP : ∀ n σ (w : β), OK S σ → (JointSem.semA σ (P n Supply.root) = .value w ↔ G n σ ∧ R n σ w))
    (sG : ∀ n σ, OK S σ → G n σ → Derives (env n σ) ec .one)
    (sR : ∀ n σ (w : β), OK S σ → R n σ w → Derives (env n σ) e (Faithful.enc w)) :
    GraphSound (envQuery X env hX (.guard ec e)) (CandRep S P scalarView) := by
  apply graphSound_of_semA hG ht
  intro n σ b v hc hw hs hv
  have hσ : OK S σ := ⟨hc, hw⟩
  obtain ⟨hg, hr⟩ := (hP n σ b hσ).mp ((LawfulJoint.semA_eq σ _).symm.trans hs)
  cases hv
  refine ⟨Faithful.total b, ?_⟩
  rw [hX 0 n σ σ (Interface.Agree.refl _ _)]
  exact Derives.guard_iff.mpr (.inr ⟨sG n σ hσ hg, sR n σ b hσ hr⟩)

/-- **Coverage from the readers** (M3, second statement; M1): at every public assignment of the
domain, every value of the graph is represented late (every fee slice, late rounds and the stopping
runs) at a valuation of the domain that agrees with it on the interface, at any schedule with
resource growth and progress of its solver along a leaf. -/
theorem graphCovers_of_readers {S : KicsLean.TypingCtx} {Γ : Ctx} {X : Interface}
    {env : Nat → Valuation → Env Γ} (hX : EnvReads X env) {ec : Tm Γ .bit} {e : Tm Γ c}
    {G : Nat → Valuation → Prop} {R : Nat → Valuation → β → Prop}
    (sch : ISchedule) (hR : ResourceProgress sch) (hLf : LeafProgress sch) (P : Refining α)
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KeyCons (β := β) σ (P.run n Supply.root))
    (hL : ∀ n, LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, BBranching S (P.run n Supply.root) A)
    (hP : ∀ n σ (w : β), OK S σ →
      (JointSem.semA σ (P.run n Supply.root) = .value w ↔ G n σ ∧ R n σ w))
    (sG : ∀ n σ, OK S σ → G n σ → Derives (env n σ) ec .one)
    (sR : ∀ n σ (w : β), OK S σ → R n σ w → Derives (env n σ) e (Faithful.enc w))
    (hk : Keeps S env ec e G R) :
    GraphCovers (Dom S X) (envQuery X env hX (.guard ec e)) (LateRep S sch P.run scalarView) := by
  rintro ρ ⟨σ₀, ⟨hadm, hcan⟩, hag₀⟩ v ⟨hv, hd⟩
  obtain ⟨b, rfl⟩ := Faithful.onto (β := β) hv
  have hσ : OK S σ₀ := hadm
  have hd₀ : Derives (env 0 σ₀) (.guard ec e) (Faithful.enc b) := hX 0 0 ρ σ₀ hag₀ ▸ hd
  have hs : JointSem.semA σ₀ (P.run 0 Supply.root) = .value b :=
    (hP 0 σ₀ b hσ).mpr ((env_at sG sR hk hσ b).mp hd₀)
  have hs' : BranchTerm.semA σ₀ (P.run 0 Supply.root) = .value b :=
    (LawfulJoint.semA_eq σ₀ _).trans hs
  obtain ⟨d, br, t, hD, hI⟩ := KicsLean.derivation_of_semA_legal (hG 0) (ht 0) (hK 0 σ₀)
    (KicsLean.LegalS.refsLegal (hL 0)) hσ.1 hσ.2 hs'
  have hw : scalarView σ₀ b = some (Faithful.enc b) := rfl
  refine ⟨σ₀, ⟨hadm, hcan⟩, hag₀, fun slice => ⟨?_, ?_⟩⟩
  · obtain ⟨J, hJ⟩ := run_witnessed_path S sch hR slice P (fun m _ => hA m) hD (fun _ => hLf)
    refine ⟨J, fun j hj => ?_⟩
    obtain ⟨k, hk', hH⟩ := hJ j hj
    exact ⟨_, hk', ⟨k, rfl⟩, hH, _, hI, hw⟩
  · obtain ⟨J, hJ⟩ := run_stream_stop_path S sch hR slice P hG ht (fun m _ => hA m) hD
      (fun _ => hLf)
    refine ⟨J, fun k hk' => ?_⟩
    rcases hJ k hk' with ⟨j, m', hj, hjk, hm'⟩ | ⟨hx, hc'⟩
    · exact .inl ⟨j, _, hj, hjk, hm', ⟨m', rfl⟩, hD.1.holds_end, _, hI, hw⟩
    · obtain ⟨c', hc'', hH, hI', m', hl⟩ := hc' _ hI
      exact .inr ⟨hx, c', hc'', ⟨m', hl⟩, hH, _, hI', hw⟩

end Readers

/-! ## A realisation of the bindings, canonical everywhere (Fable's ruling 1d)

`Real.realise` builds its valuation from root terms (`Valuation.ofRoots`), which is `val` of those
terms: canonical on every interface. So the domain `Dom` has, for every environment the bindings
derive, a valuation that realises it; no `NatOnly` context is needed. -/

theorem ofRoots_eq_val (r : List Nat → KicsLean.GTerm) :
    ∀ i, Valuation.ofRoots r i = Cleap.Tests.AtomSurface.val r i
  | .prog _ => rfl
  | .arg t i => by
    show ((Valuation.ofRoots r i).args[t]?).getD _ = ((Cleap.Tests.AtomSurface.val r i).args[t]?).getD _
    rw [ofRoots_eq_val r i]; rfl

theorem canonOn_ofRoots (X : Interface) (r : List Nat → KicsLean.GTerm) :
    CanonOn X (Valuation.ofRoots r) := by
  intro i _
  rw [ofRoots_eq_val]
  show Cleap.Tests.AtomSurface.val r i = Cleap.Tests.AtomSurface.val (fun c => Valuation.ofRoots r (.prog c)) i
  rfl

open Cleap.Bridge.PairEnv (Binds lets DerivesB) in
open Cleap.Bridge.PairEnvKit (Real) in
/-- **The canonical realisation**: every environment the shared bindings derive is below the
realisation at an OK valuation that is canonical on every interface. -/
theorem realise_canon {S : KicsLean.TypingCtx} {Γ : Ctx} {bs : Binds Γ} (r : Real bs)
    (ht : r.Typed S) (hn : r.roots.Nodup) (X : Interface) (ρ : Env Γ) (hb : DerivesB bs ρ) :
    ∃ σ, OK S σ ∧ CanonOn X σ ∧ Env.Le ρ (r.env σ) :=
  ⟨_, Cleap.Bridge.PairEnvKit.ok_ofRoots (r.asg_typed ht ρ (Cleap.Bridge.PairEnvKit.rootsTyped_base S)),
    canonOn_ofRoots X _, r.le_env hn ρ hb (Cleap.Bridge.PairEnvKit.base S) _ fun _ _ => rfl⟩

open Cleap.Bridge.PairEnvKit (Real) in
/-- The realisation reads only its roots; with the roots in the interface, it reads only the
interface, at every fuel. -/
theorem envReads_real {Γ : Ctx} {bs : Cleap.Bridge.PairEnv.Binds Γ} (r : Real bs) {X : Interface}
    (hX : ∀ p, p ∈ r.roots → p ∈ X.roots) : EnvReads X (fun _ => r.env) :=
  fun _ _ _ _ hag => r.reads hX fun i hi => hag i ((rootOf_eq i).symm ▸ hi)

/-! ## The closed claims, by hiding the input (M4) -/

section Closed

open Cleap.Bridge.PairEnv (Binds lets DerivesB)
open Cleap.Bridge.PairEnvKit (Real)

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [TermTyping α β] [BranchTerm α β] {c : Ty} [Faithful β c]

/-- **M4, soundness**: the graph's soundness gives the closed source soundness of the source term
`lets bs (ec &> e)`, whose environment the realisation is. -/
theorem sourceSound_of_graphSound_real {S : KicsLean.TypingCtx} {Γ : Ctx} {bs : Binds Γ}
    (r : Real bs) {X : Interface} (hX : EnvReads X (fun _ => r.env)) {ec : Tm Γ .bit} {e : Tm Γ c}
    {P : Program α}
    (h : GraphSound (envQuery X (fun _ => r.env) hX (.guard ec e)) (CandRep S P scalarView)) :
    SourceSound S (lets bs (.guard ec e)) scalarView P := by
  intro slice sch j cd hc σ b v hH hI hv
  obtain ⟨ht, hd⟩ := h σ σ v (Interface.Agree.refl _ σ) ⟨slice, sch, j, cd, b, hc, hH, hI, hv⟩
  exact ⟨ht, (Cleap.Bridge.PairEnv.derives_lets_iff bs _ v).mpr ⟨r.env σ, r.derivesB σ, hd⟩⟩

/-- **M4, coverage**: the graph's coverage gives the closed coverage of the source term; an
observation has a canonical realisation (`realise_canon`), a public assignment of the domain. -/
theorem covered_of_graphCovers_real {S : KicsLean.TypingCtx} {Γ : Ctx} {bs : Binds Γ}
    (r : Real bs) (ht : r.Typed S) (hn : r.roots.Nodup) {X : Interface}
    (hX : EnvReads X (fun _ => r.env)) {ec : Tm Γ .bit} {e : Tm Γ c} {sch : ISchedule}
    {P : Program α}
    (h : GraphCovers (Dom S X) (envQuery X (fun _ => r.env) hX (.guard ec e))
      (LateRep S sch P scalarView)) :
    Covered S sch (lets bs (.guard ec e)) scalarView P := by
  intro v hv
  obtain ⟨tv, ρ, hb, dc, de⟩ := (Cleap.Bridge.PairEnvJoint.obs_lets_guard_iff bs ec e v).mp hv
  obtain ⟨σ, hσ, hcan, hle⟩ := realise_canon r ht hn X ρ hb
  have hg : envGraph (fun _ => r.env) (.guard ec e) σ v :=
    ⟨tv, Derives.guard_iff.mpr (.inr ⟨dc.env_mono hle, de.env_mono hle⟩)⟩
  obtain ⟨τ, -, -, hr⟩ := h σ (KicsLean.NegProjection.public_of_mem X ⟨hσ, hcan⟩) v hg
  exact hr.coversObs

end Closed

/-! ## The user's statements over a decoded input (M2, M3)

At a selection `s` whose public environment is read off a valuation by `dec` (for the public pair,
the pair the program's own hole reads at its root), the graph is the user's `selGraph` at
`dec σ`. -/

section User

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [TermTyping α β] [BranchTerm α β] {c : Ty} [Faithful β c]

/-- **M3, soundness, as the user reads it**: wherever the input decodes to `u`, a represented value
is in the user's graph at `u`. -/
theorem soundAt_env {S : KicsLean.TypingCtx} {s : Sel} {X : Interface}
    {env : Nat → Valuation → Env (Sel.ctx s [])} (hX : EnvReads X env) {Q : Tm (Sel.ctx s []) c}
    {dec : Valuation → Sel.PEnv s} (henv : ∀ σ, env 0 σ = Sel.extend s (dec σ) .nil) {P : Program α}
    (h : GraphSound (envQuery X env hX Q) (CandRep S P scalarView)) :
    ∀ u σ v, dec σ = u → CandRep S P scalarView σ v → selGraph s Q u v := by
  intro u σ v hu hr
  obtain ⟨ht, hd⟩ := h σ σ v (Interface.Agree.refl _ σ) hr
  exact ⟨ht, hu ▸ henv σ ▸ hd⟩

/-- **M3, coverage, as the user reads it**: at every input of the domain (`hdom`), every value of
the user's graph is represented late at a valuation of the domain whose input decodes to it. -/
theorem coversAt_env {S : KicsLean.TypingCtx} {s : Sel} {X : Interface}
    {env : Nat → Valuation → Env (Sel.ctx s [])} (hX : EnvReads X env) {Q : Tm (Sel.ctx s []) c}
    {dec : Valuation → Sel.PEnv s} (henv : ∀ σ, env 0 σ = Sel.extend s (dec σ) .nil)
    (hdec : ∀ σ τ, X.Agree σ τ → dec σ = dec τ) {sch : ISchedule} {P : Program α}
    (h : GraphCovers (Dom S X) (envQuery X env hX Q) (LateRep S sch P scalarView))
    {u : Sel.PEnv s} (hdom : ∃ σ, Dom S X σ ∧ dec σ = u) :
    ∀ v, selGraph s Q u v →
      ∃ σ, Dom S X σ ∧ dec σ = u ∧ LateRep S sch P scalarView σ v := by
  intro v ⟨ht, hd⟩
  obtain ⟨σ₀, hD, hu⟩ := hdom
  obtain ⟨σ, hσ, hag, hr⟩ := h σ₀ (KicsLean.NegProjection.public_of_mem X hD) v ⟨ht, henv σ₀ ▸ hu ▸ hd⟩
  exact ⟨σ, hσ, (hdec σ₀ σ hag).symm.trans hu, hr⟩

end User

/-! ## One public binder (the public pair) -/

/-- **The pair the program reads at a root**: the meaning of the pair hole there, encoded (the head
of the realisation of a `free` pair binding at that root). -/
def pairAt (σ : Valuation) (p : List Nat) : Val (.pair .nat .nat) :=
  Cleap.Bridge.PairEnv.valOf (a := .pair .nat .nat) σ
    (KicsLean.NonDet.hole (.prog p) : Prod.L Cleap.Tests.N.L Cleap.Tests.N.L)

/-- With one public binder, the input read off agreeing valuations is the same. -/
theorem dec_agree {t : Ty} {X : Interface} {env : Nat → Valuation → Env [t]} (hX : EnvReads X env)
    (dec : Valuation → Val t) (henv : ∀ σ, env 0 σ = .cons (dec σ) .nil) :
    ∀ σ τ, X.Agree σ τ → ((dec σ, ()) : Val t × Unit) = (dec τ, ()) := by
  intro σ τ h
  have e := hX 0 0 σ τ h
  rw [henv, henv] at e
  have h : dec σ = dec τ := congrArg (fun ρ : Env [t] => ρ.get .here) e
  rw [h]

open Cleap.Bridge.PairEnv (Binds) in
open Cleap.Bridge.PairEnvKit (Real) in
/-- **Every total input is in the domain** (Fable's ruling 1d): one `free` binding, realised
canonically at the input. -/
theorem dom_of_total {S : KicsLean.TypingCtx} {t : Ty} (r : Real (Binds.nil.snoc (.free : Tm [] t)))
    (ht : r.Typed S) (hn : r.roots.Nodup) (X : Interface) (dec : Valuation → Val t)
    (henv : ∀ σ, r.env σ = .cons (dec σ) .nil) {u : Val t} (hu : Total u) :
    ∃ σ, Dom S X σ ∧ ((dec σ, ()) : Val t × Unit) = (u, ()) := by
  obtain ⟨σ, hσ, hcan, hle⟩ := realise_canon r ht hn X (.cons u .nil) ⟨trivial, Derives.free⟩
  refine ⟨σ, ⟨hσ, hcan⟩, ?_⟩
  have h := hle t .here
  rw [henv σ] at h
  rw [hu.le_eq h]
  rfl

/-! ## Axioms (acceptance criterion 1) -/

/-- info: 'Cleap.Bridge.Graph.graphSound_of_readers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms graphSound_of_readers
/-- info: 'Cleap.Bridge.Graph.graphCovers_of_readers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms graphCovers_of_readers

end Cleap.Bridge.Graph
