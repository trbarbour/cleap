import KicsLean.Graph
import Cleap.Bridge.PairRouteAt
import Cleap.Source.Renaming

/-!
# Cleap.Bridge.Graph: the public graph of a number query, and its two theorems (step G1)

doc/TASK-G1.md (G1.1–G1.3; X1–X6, X9; Y1–Y3). `KicsLean/Graph.lean` states the graph abstractly;
this module reads it from the source and proves X3 for the search, in the fragment of step V5, for a
query with one public number root.

* **The query** (X1). A source term `let x := free; body`, whose first unknown is public: its root
  `p` is the interface (`iface p`). Every other unknown and every choice of `body` is private.
* **The graph** (X2, X9), defined from the source reading alone, never from the answers:
  `srcGraph body p ρ v` when `v` is total and `body` derives `v` with `x` bound to the value `ρ`
  gives the public root (`pval ρ (hole p)`). It reads `ρ` only at the public root (Y3, X4:
  `srcGraph_invariant`).
* **The domain** (X6). Coverage at a public assignment `ρ` produces a valuation that agrees with
  `ρ` on the whole public subtree, holes past a constructor's arity included (NEG2's `Agree`). A run
  never reads those holes, but no statement here can know that, so the domain asks `ρ` to be
  canonical on the interface (`CanonOn`): its public subtree is the one its root determines. The
  domain `Dom S X` is admissibility and canonicity; both are invariant under agreement and closed
  under gluing (`closedUnderGlue_dom`).
* **Y1, the two statements of X3**, from the two halves of the pairing at the public environment:
  `graphSound_of_sndAt` (soundness: `Snd` of `body` under the environment that binds `x` to the
  public root's value) and `graphCovers_of_cmpAt` (coverage: `CmpF` of `body` under the bound term
  `hole p`, reading `[p]`, with the discovery evidence of V5 and the schedule's two facts). The
  representations are `CandRep` (a candidate of a round, as `SourceSound` quantifies) and
  `LateRep` (every late round and the stopping run, as `CoversObs` asks), each at one valuation,
  shared by every reader of the success (X7).
* **Y2 (G1.2).** The closed relation of the graph over the domain is the source's observations
  (`closed_iff_obs`), so the existing closed claims follow by hiding `ρ`
  (`sourceSound_of_graphSound`, `covered_of_graphCovers`).

The generated evidence and the graph theorem for one query are in `Cleap/Bridge/GraphGen.lean`
(`#logic_graph`) and `Cleap/Bridge/G1Query.lean`.
-/

namespace Cleap.Bridge.Graph

open KicsLean (Valuation Coherent ID GTerm Instance roundI Program Supply TermTyping BranchTerm
  TypingCtx Admissible WellTypedValuation)
open KicsLean.NegProjection (Interface Public)
open KicsLean.Graph (Query GraphSound GraphCovers closed ClosedUnderGlue)
open Cleap.Source (Obs Val Derives Total Tm Env Le)
open Cleap.Tests (N)
open Cleap.Tests.AtomSurface (val gn)
open Cleap.Bridge.PVal (pval gval)
open Cleap.Bridge.PairComplete (TEnv Supp SuppEnv RootsOK NatOnly AgreeOn upd envOf)
open Cleap.Bridge.PairSound (Snd)
open Cleap.Bridge.PairCompleteF (CmpF)

/-! ## The interface and the graph (G1.1; X1, X2, X4, X9; Y3) -/

/-- The interface of one public root (X1). -/
def iface (p : List Nat) : Interface := ⟨[p]⟩

/-- The root of an ID is the same under NEG2's and the pairing's definitions. -/
theorem rootOf_eq : ∀ i : ID, KicsLean.NegProjection.rootOf i = PairComplete.rootOf i
  | .prog _ => rfl
  | .arg _ i => rootOf_eq i

theorem mem_iface_prog (p : List Nat) : KicsLean.NegProjection.rootOf (.prog p) ∈ (iface p).roots :=
  List.Mem.head _

/-- **The source graph** (X2, X9): `v` is total, and `body` derives it with its one free variable
bound to the value of the public root under `ρ`. Defined from the source reading; no answer, run or
candidate occurs in it. -/
def srcGraph (body : Tm [.nat] .nat) (p : List Nat) (ρ : Valuation) (v : Val .nat) : Prop :=
  Total v ∧ Derives (.cons (pval ρ (.hole (.prog p))) .nil) body v

/-- **Y3 (X4).** The source graph reads only the public root. -/
theorem srcGraph_invariant (body : Tm [.nat] .nat) (p : List Nat) (v : Val .nat) :
    (iface p).Invariant (srcGraph body p · v) := by
  intro σ τ hag ⟨ht, hd⟩
  refine ⟨ht, ?_⟩
  have h : σ (.prog p) = τ (.prog p) := hag _ (mem_iface_prog p)
  show Derives (.cons (gval (τ (.prog p))) .nil) body v
  rw [← h]
  exact hd

/-- **The query** (G1.1): positive polarity, one public root, the source graph. -/
def query (body : Tm [.nat] .nat) (p : List Nat) : Query (Val .nat) where
  sign := true
  iface := iface p
  graph := srcGraph body p
  invariant := srcGraph_invariant body p

/-! ## The domain (X6) -/

/-- The root assignment of a valuation. -/
def roots (σ : Valuation) : List Nat → GTerm := fun c => σ (.prog c)

/-- **Canonical on the interface**: every ID of a public subtree is what its root determines (holes
past a constructor's arity read `gn 0`, as `val` does). -/
def CanonOn (X : Interface) (σ : Valuation) : Prop :=
  ∀ i, KicsLean.NegProjection.rootOf i ∈ X.roots → σ i = val (roots σ) i

/-- **The domain** (X6): admissible in `S`, and canonical on the interface. -/
def Dom (S : TypingCtx) (X : Interface) (σ : Valuation) : Prop := Admissible S σ ∧ CanonOn X σ

theorem canonOn_invariant (X : Interface) : X.Invariant (CanonOn X) := by
  intro σ τ hag hc i hi
  rw [← hag i hi, hc i hi]
  apply PairComplete.val_agree
  show σ (.prog _) = τ (.prog _)
  rw [← rootOf_eq] at *
  exact hag _ (by rw [rootOf_eq]; exact (rootOf_eq i) ▸ hi)

/-- Canonicity is closed under gluing (X6): a public subtree comes from one side, with its root. -/
theorem closedUnderGlue_canonOn (X : Interface) : ClosedUnderGlue X (CanonOn X) := by
  intro σ τ hσ _ i hi
  rw [X.glue_public σ τ hi, hσ i hi]
  apply PairComplete.val_agree
  show σ (.prog _) = X.glue σ τ (.prog _)
  have hr : KicsLean.NegProjection.rootOf (.prog (PairComplete.rootOf i)) ∈ X.roots := by
    show PairComplete.rootOf i ∈ X.roots
    rw [← rootOf_eq]; exact hi
  rw [X.glue_public σ τ hr]

/-- **X6, the closure proof for the domain**: admissibility (NEG2's `glue_admissible`) and
canonicity. -/
theorem closedUnderGlue_dom (S : TypingCtx) (X : Interface) : ClosedUnderGlue X (Dom S X) :=
  (KicsLean.Graph.closedUnderGlue_admissible X S).inter (closedUnderGlue_canonOn X)

/-- A valuation of the form `val r` is canonical everywhere. -/
theorem canonOn_val (X : Interface) (r : List Nat → GTerm) : CanonOn X (val r) := fun _ _ => rfl

/-- A well-typed number is a numeral. -/
theorem gn_of_matches : ∀ g : GTerm, KicsLean.matchesTypeCode .nat g = true → ∃ m, g = gn m
  | .app 0 [], _ => ⟨0, rfl⟩
  | .app 1 [g], h => by
    obtain ⟨m, hm⟩ := gn_of_matches g h
    exact ⟨m + 1, by rw [hm]; rfl⟩
  | .app 0 (_ :: _), h => nomatch h
  | .app 1 [], h => nomatch h
  | .app 1 (_ :: _ :: _), h => nomatch h
  | .app (_ + 2) _, h => nomatch h

/-- The public root of an admissible valuation, typed as a number, is a numeral. -/
theorem numeral_of_admissible {S : TypingCtx} {p : List Nat} (hp : S p = some (.data .nat))
    {σ : Valuation} (h : Admissible S σ) : ∃ m, σ (.prog p) = gn m := by
  apply gn_of_matches
  apply h.2 (.prog p) .nat
  show (match S p with | some (.data s) => some s | _ => none) = some .nat
  rw [hp]

/-! ## Representations (X3, X7) -/

section Rep

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [TermTyping α β] [KicsLean.BranchTerm α β]

/-- **Represented by a candidate** (X3, soundness side): some candidate of some round, at some
schedule and fee slice, whose branch holds at `σ` and which has an instance that `σ` reads as `v`.
The branch, the instance and the view share the one valuation (X7). -/
def CandRep {a : Cleap.Source.Ty} (S : TypingCtx) (P : Program α)
    (view : Valuation → β → Option (Val a)) (σ : Valuation) (v : Val a) : Prop :=
  ∃ (slice : Nat) (sch : KicsLean.ISchedule) (j : Nat) (c : KicsLean.Candidate α) (b : β),
    c ∈ (roundI S slice sch P j).candidates ∧ c.answer.branch.Holds S σ ∧
      Instance σ c.answer.value b ∧ view σ b = some v

/-- **Represented late** (X3, coverage side): at every fee slice, every round from some index on
has a witnessed candidate covering `v` at `σ`, and so does every stopping run (`CoversObs`, with the
valuation fixed before the slice). -/
def LateRep {a : Cleap.Source.Ty} (S : TypingCtx) (sch : KicsLean.ISchedule) (P : Program α)
    (view : Valuation → β → Option (Val a)) (σ : Valuation) (v : Val a) : Prop :=
  ∀ slice, RoundsCover S slice sch P σ (fun b => view σ b = some v) ∧
    StopCovers S slice sch P σ (fun b => view σ b = some v)

theorem LateRep.coversObs {a : Cleap.Source.Ty} {S : TypingCtx} {sch : KicsLean.ISchedule}
    {P : Program α} {view : Valuation → β → Option (Val a)} {σ : Valuation} {v : Val a}
    (h : LateRep S sch P view σ v) : CoversObs S sch P view v :=
  fun slice => ⟨σ, (h slice).1, (h slice).2⟩

end Rep

/-! ## Y1: the two statements for the search -/

/-- **Y1, soundness** (X3). From the soundness half at the public environment, goodness and typing:
every value a candidate represents at a valuation agreeing with `ρ` on the public root is in the
graph at `ρ`. -/
theorem graphSound_of_sndAt {S : TypingCtx} {body : Tm [.nat] .nat} {p : List Nat}
    {P : Program N.L} (hG : ∀ n, KicsLean.Simulates.Good [] (P n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (hs : ∀ n σ, Coherent σ → Snd σ (.cons (pval σ (.hole (.prog p))) .nil) body
      (P n Supply.root).toRef) :
    GraphSound (query body p) (CandRep S P scalarView) := by
  apply KicsLean.Graph.graphSound_of_self
  rintro σ v ⟨slice, sch, j, c, w, hc, hH, hI, hv⟩
  have hsem := KicsLean.searchP_sound _ (hG _) (ht _) hc hH hI
  obtain ⟨b, hb, rfl⟩ := PairRoute.value_toRef hsem
  cases hv
  rw [PairRoute.enc_ofVal]
  refine ⟨Cleap.Source.Total.ofNat b, ?_⟩
  have h := hs (sch.stage j).fuel σ hH.coherent
  unfold Snd at h
  rw [(PVal.pval_iff σ _ b).mp hb] at h
  exact h

/-- **Y1, coverage** (X3). From the completeness half at the public environment (the bound term
`hole p`, reading `[p]`), `NatOnly`, the typing of the public root, and the discovery evidence and
schedule facts of V5: for every public assignment of the domain and every value in the graph there,
one valuation that agrees with it on the public subtree represents the value late. No schedule fact
beyond the closed route's is needed. -/
theorem graphCovers_of_cmpAt {S : TypingCtx} {body : Tm [.nat] .nat} {p : List Nat}
    {sch : KicsLean.ISchedule} (hR : ResourceProgress sch) (hP : LeafProgress sch)
    (P : KicsLean.Refining N.L)
    (hc : CmpF S [p] (.cons (.hole (.prog p)) .nil) body fun n => (P.run n Supply.root).toRef)
    (hS : NatOnly S) (hp : S p = some (.data .nat))
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KicsLean.KeyCons (β := N) σ (P.run n Supply.root))
    (hL : ∀ n, KicsLean.LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, KicsLean.BBranching S (P.run n Supply.root) A) :
    GraphCovers (Dom S (iface p)) (query body p) (LateRep S sch P.run scalarView) := by
  rintro ρ ⟨σ₀, ⟨hadm, hcan⟩, hag₀⟩ v ⟨hv, hd⟩
  obtain ⟨m, hm⟩ := numeral_of_admissible hp hadm
  have hρp : ρ (.prog p) = gn m := (hag₀ _ (mem_iface_prog p)).trans hm
  let r := upd (fun _ => gn 0) p (gn m)
  have hr : RootsOK S r := (PairComplete.rootsOK_zero hS).upd_data hp m
  have hτ : SuppEnv [p] (TEnv.cons (.hole (.prog p)) .nil) :=
    ⟨Supp.hole (List.Mem.head _), trivial⟩
  have hle : Cleap.Source.Env.Le (.cons (pval ρ (.hole (.prog p))) .nil)
      (envOf (val r) (TEnv.cons (.hole (.prog p)) .nil)) := by
    have he : pval ρ (.hole (.prog p)) = pval (val r) (.hole (.prog p)) := by
      show gval (ρ (.prog p)) = gval (upd (fun _ => gn 0) p (gn m) p)
      rw [hρp, PairComplete.upd_self]
    rw [he]
    exact Cleap.Source.Env.Le.cons (Le.refl _) (fun _ x => nomatch x)
  obtain ⟨n, r', hr', hag', hle'⟩ := hc hτ r _ v hr hle hd
  obtain ⟨b, rfl⟩ := Cleap.Source.Total.exists_ofNat hv
  have hpv : pval (val r') (P.run n Supply.root).toRef = Val.ofNat b :=
    (hv.le_eq hle').symm
  have hs' : BranchTerm.semA (val r') (P.run n Supply.root) = .value (N.L.ofVal b) := by
    show (BranchTerm.semA (val r') (P.run n Supply.root).toRef).map _ = _
    have h' : BranchTerm.semA (val r') (P.run n Supply.root).toRef = .value b :=
      (PVal.pval_iff _ _ b).mpr hpv
    rw [h']
    rfl
  obtain ⟨d, br, t, hD, hI⟩ := KicsLean.derivation_of_semA_legal (hG n) (ht n) (hK n (val r'))
    (KicsLean.LegalS.refsLegal (hL n)) (AtomPaired.coherent_val r') (PairComplete.wellTyped_val hr') hs'
  have hw : scalarView (val r') (N.L.ofVal b) = some (Val.ofNat b) := by
    show some _ = some _; rw [PairRoute.enc_ofVal]
  refine ⟨val r', ⟨⟨AtomPaired.coherent_val r', PairComplete.wellTyped_val hr'⟩, canonOn_val _ r'⟩,
    ?_, fun slice => ⟨?_, ?_⟩⟩
  · -- Agreement on the public subtree: `ρ` is canonical there, and `r'` keeps the public root.
    intro i hi
    have hi' : PairComplete.rootOf i = p := by
      rw [← rootOf_eq]; exact List.mem_singleton.mp hi
    rw [hag₀ i hi, hcan i hi]
    apply PairComplete.val_agree
    rw [hi']
    show σ₀ (.prog p) = r' p
    rw [hm, ← hag' p (List.Mem.head _)]
    exact (PairComplete.upd_self _ p _).symm
  · obtain ⟨J, hJ⟩ := run_witnessed_path S sch hR slice P (fun m _ => hA m) hD (fun _ => hP)
    refine ⟨J, fun j hj => ?_⟩
    obtain ⟨k, hk, hH⟩ := hJ j hj
    exact ⟨_, hk, ⟨k, rfl⟩, hH, _, hI, hw⟩
  · obtain ⟨J, hJ⟩ := run_stream_stop_path S sch hR slice P hG ht (fun m _ => hA m) hD (fun _ => hP)
    refine ⟨J, fun k hk => ?_⟩
    rcases hJ k hk with ⟨j, m', hj, hjk, hm'⟩ | ⟨hx, hc'⟩
    · exact .inl ⟨j, _, hj, hjk, hm', ⟨m', rfl⟩, hD.1.holds_end, _, hI, hw⟩
    · obtain ⟨c, hc'', hH, hI', m', hl⟩ := hc' _ hI
      exact .inr ⟨hx, c, hc'', ⟨m', hl⟩, hH, _, hI', hw⟩

/-! ## Y2 (G1.2): the closed statements, by hiding the public assignment (X5) -/

/-- Every value of the graph at some valuation is an observation of the closed source term. -/
theorem obs_of_srcGraph {body : Tm [.nat] .nat} {p : List Nat} {ρ : Valuation} {v : Val .nat}
    (h : srcGraph body p ρ v) : Obs (.let_ .free body) v :=
  ⟨h.1, Derives.let_ Derives.free h.2⟩

/-- **The closed relation is the source's** (X5). Over the domain, hiding the public assignment
of the graph gives exactly the observations of `let x := free; body`. -/
theorem closed_iff_obs {S : TypingCtx} {body : Tm [.nat] .nat} {p : List Nat} (hS : NatOnly S)
    (hp : S p = some (.data .nat)) (v : Val .nat) :
    closed (Dom S (iface p)) (query body p) v ↔ Obs (.let_ .free body) v := by
  constructor
  · rintro ⟨ρ, -, hg⟩
    exact obs_of_srcGraph hg
  · rintro ⟨hv, hd⟩
    obtain ⟨u, -, hu⟩ := Cleap.Source.Derives.let_iff.mp hd
    let r := upd (fun _ => gn 0) p (gn (PairComplete.totN u))
    have hr : RootsOK S r := (PairComplete.rootsOK_zero hS).upd_data hp _
    refine ⟨val r, ⟨⟨AtomPaired.coherent_val r, PairComplete.wellTyped_val hr⟩, canonOn_val _ r⟩,
      hv, hu.env_mono ?_⟩
    have he : pval (val r) (.hole (.prog p)) = gval (gn (PairComplete.totN u)) := by
      show gval (upd (fun _ => gn 0) p (gn (PairComplete.totN u)) p) = _
      rw [PairComplete.upd_self]
    rw [he]
    exact Cleap.Source.Env.Le.cons (PairComplete.le_totN u) (fun _ x => nomatch x)

/-- **Y2, soundness.** Graph soundness gives the existing closed claim `SourceSound` of the closed
term, at the registered view. -/
theorem sourceSound_of_graphSound {S : TypingCtx} {body : Tm [.nat] .nat} {p : List Nat}
    {P : Program N.L} (h : GraphSound (query body p) (CandRep S P scalarView)) :
    SourceSound S (.let_ .free body) scalarView P := by
  intro slice sch j c hc σ b v hH hI hv
  exact obs_of_srcGraph (h σ σ v (Interface.Agree.refl _ σ) ⟨slice, sch, j, c, b, hc, hH, hI, hv⟩)

/-- **Y2, coverage.** Graph coverage gives the existing closed claim `Covered` of the closed term:
an observation has a public assignment in the domain (`closed_iff_obs`), whose coverage is kept and
whose agreement is forgotten. -/
theorem covered_of_graphCovers {S : TypingCtx} {body : Tm [.nat] .nat} {p : List Nat}
    {sch : KicsLean.ISchedule} {P : Program N.L} (hS : NatOnly S) (hp : S p = some (.data .nat))
    (h : GraphCovers (Dom S (iface p)) (query body p) (LateRep S sch P scalarView)) :
    Covered S sch (.let_ .free body) scalarView P := by
  intro v hv
  obtain ⟨σ, -, hr⟩ := KicsLean.Graph.GraphCovers.closed h ((closed_iff_obs hS hp v).mpr hv)
  exact hr.coversObs

/-! ## Soundness from the semantics, at any lifted type (for G1.4) -/

section Generic

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [TermTyping α β] [KicsLean.BranchTerm α β]

/-- **Graph soundness from the program's meaning** (the route of `SourceSound.of_semA`, at a fixed
public assignment): goodness, typing, and the graph at every coherent, well-typed valuation of every
successful run's value. For a query whose pairing is not generated (G1.4's Boolean pair). -/
theorem graphSound_of_semA {a : Cleap.Source.Ty} {S : TypingCtx} {P : Program α}
    {view : Valuation → β → Option (Val a)} {q : Query (Val a)}
    (hG : ∀ n, KicsLean.Simulates.Good [] (P n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (hs : ∀ n σ b v, Coherent σ → WellTypedValuation S σ →
      BranchTerm.semA σ (P n Supply.root) = .value b → view σ b = some v → q.graph σ v) :
    GraphSound q (CandRep S P view) := by
  apply KicsLean.Graph.graphSound_of_self
  rintro σ v ⟨slice, sch, j, c, b, hc, hH, hI, hv⟩
  exact hs _ σ b v hH.coherent hH.wellTyped (KicsLean.searchP_sound _ (hG _) (ht _) hc hH hI) hv

/-! ## G1.5 for the search: the results of a positive run (X7, X8, Y4) -/

/-- The gap of a candidate's label (X8): a witnessed candidate is a full answer; an unresolved one
is gapped. -/
def gapOf : KicsLean.BLabel → Option KicsLean.Graph.Gap
  | .witnessed _ => none
  | .unresolved => some .unresolved

/-- **The results of a positive run** (G1.5): for each candidate of each round at the schedule
`sch` and each observed value `v`, one result at the round's index (X7), whose models are the
valuations at which the branch holds with an instance read as `v` (one valuation for every reader,
X7), with the gap of its label (X8). -/
def candResults {a : Cleap.Source.Ty} (S : TypingCtx) (sch : KicsLean.ISchedule) (P : Program α)
    (view : Valuation → β → Option (Val a)) (r : KicsLean.Graph.Result (Val a)) : Prop :=
  ∃ (slice : Nat) (c : KicsLean.Candidate α), c ∈ (roundI S slice sch P r.stage).candidates ∧
    r.gap = gapOf c.label ∧
    r.sat = fun σ => c.answer.branch.Holds S σ ∧ ∃ b, Instance σ c.answer.value b ∧ view σ b = some r.value

/-- **Y4, soundness of the run's answers** (X9): graph soundness makes every full result sound
against the graph, at every valuation. -/
theorem resultsSound_of_graphSound {a : Cleap.Source.Ty} {S : TypingCtx}
    {sch : KicsLean.ISchedule} {P : Program α} {view : Valuation → β → Option (Val a)}
    {q : Query (Val a)} (hq : q.sign = true) (h : GraphSound q (CandRep S P view))
    (A : Valuation → Prop) : KicsLean.Graph.ResultsSound A q (candResults S sch P view) := by
  apply KicsLean.Graph.ResultsSound.of_each
  rintro r ⟨slice, c, hc, -, hsat⟩ - σ - hs
  rw [hsat] at hs
  obtain ⟨hH, b, hI, hv⟩ := hs
  rw [hq]
  exact h σ σ r.value (Interface.Agree.refl _ σ) ⟨slice, sch, r.stage, c, b, hc, hH, hI, hv⟩

/-- **Y4, positive coverage of the run** against the graph (X9): graph coverage gives, at every
public valuation where the graph holds at `v`, a full positive answer of the run that holds there
projected. The witnessed candidate of the first late round of fee slice 0 is that answer.

**What this drops** (A10 of doc/TASK-G2.md): `LateRep` holds at every fee slice, from some round
on, and for every stopping run; this conclusion keeps one witnessed candidate of one round of slice
0, so the schedule guarantee cannot be recovered from it. The user's coverage `coversAt_of_graphCovers`
keeps `LateRep` whole. -/
theorem posCovers_of_graphCovers {a : Cleap.Source.Ty} {S : TypingCtx}
    {sch : KicsLean.ISchedule} {P : Program α} {view : Valuation → β → Option (Val a)}
    {q : Query (Val a)} {A : Valuation → Prop} (hq : q.sign = true)
    (h : GraphCovers A q (LateRep S sch P view)) (v : Val a) : KicsLean.Graph.PosCovers A q (candResults S sch P view) v := by
  intro ρ hρ hg
  obtain ⟨σ, hA, hag, hr⟩ := h ρ hρ v hg
  obtain ⟨J, hJ⟩ := (hr 0).1
  obtain ⟨c, hc, ⟨m, hm⟩, hH, b, hI, hv⟩ := hJ J (Nat.le_refl _)
  let r : KicsLean.Graph.Result (Val a) := ⟨v, J, fun σ => c.answer.branch.Holds S σ ∧
    ∃ b, Instance σ c.answer.value b ∧ view σ b = some v, none⟩
  refine ⟨⟨q.sign, r.sat⟩, ⟨r, ⟨0, c, hc, by rw [hm]; rfl, rfl⟩, rfl, rfl, rfl⟩, hq, σ, hA, hag,
    hH, b, hI, hv⟩

end Generic

/-! ## G2.2: the open term of a named public binder (A4, A5; B2)

Step G2 names the public binder instead of taking the first unknown. The named binder is one of
the leading unknowns `let x := free` of the query; the graph is read from the **open term**, the
query with that binder removed and its variable read from the one outer position (`OpenAt`). For
the first unknown the open term is the body, as in G1; for a later one, each private unknown in
front of it is kept, in order, and the body is renamed so that the public variable is outermost.
The source term of the query is never changed: `OpenAt` relates it to its open term, with
`OpenAt.derives_iff` as the semantic content. -/

open Cleap.Source (Ctx Ty Ren Var Obs)

/-- The exchange of the two innermost variables. -/
def swapRen {a b : Ty} {Γ : Ctx} : Ren (a :: b :: Γ) (b :: a :: Γ) := fun _ x =>
  match x with
  | .here => .there .here
  | .there .here => .here
  | .there (.there y) => .there (.there y)

/-- The environments that the exchange relates. -/
theorem agree_swap {a b : Ty} {Γ : Ctx} (u : Val a) (w : Val b) (ρ : Env Γ) :
    Cleap.Source.Env.Agree swapRen (.cons u (.cons w ρ)) (.cons w (.cons u ρ)) := by
  intro c x
  match x with
  | .here => rfl
  | .there .here => rfl
  | .there (.there _) => rfl

/-- **The open term of a public binder** (G2.2). `OpenAt e Q`: the public unknown is one of the
leading unknowns of `e`, and `Q` is `e` without that binder, the public variable read from the
outermost position of `Q`'s context. -/
inductive OpenAt : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm (.nat :: Γ) a → Prop
  /-- The public unknown is the first one: the open term is the body. -/
  | here {Γ : Ctx} {a : Ty} (b : Tm (.nat :: Γ) a) : OpenAt (.let_ .free b) b
  /-- A private unknown in front of the public one: kept, in front, with the body renamed so that
  the public variable stays outermost. -/
  | there {Γ : Ctx} {a : Ty} {b : Tm (.nat :: Γ) a} {Q : Tm (.nat :: .nat :: Γ) a} :
      OpenAt b Q → OpenAt (.let_ .free b) (.let_ .free (Q.rename swapRen))

/-- A derivation of the open term at any value of the public variable is one of the query. -/
theorem OpenAt.derives_of {Γ : Ctx} {a : Ty} {e : Tm Γ a} {Q : Tm (.nat :: Γ) a}
    (h : OpenAt e Q) : ∀ {ρ : Env Γ} {u : Val .nat} {v : Val a},
      Derives (.cons u ρ) Q v → Derives ρ e v := by
  induction h with
  | here b => intro ρ u v hd; exact Derives.let_ Derives.free hd
  | there _ ih =>
    intro ρ u v hd
    obtain ⟨w, -, hw⟩ := Cleap.Source.Derives.let_iff.mp hd
    exact Derives.let_ Derives.free
      (ih ((Cleap.Source.Derives.rename_iff _ (agree_swap u w ρ)).mp hw))

/-- A derivation of the query is one of the open term at some value of the public variable. -/
theorem OpenAt.exists_of {Γ : Ctx} {a : Ty} {e : Tm Γ a} {Q : Tm (.nat :: Γ) a}
    (h : OpenAt e Q) : ∀ {ρ : Env Γ} {v : Val a},
      Derives ρ e v → ∃ u : Val .nat, Derives (.cons u ρ) Q v := by
  induction h with
  | here b =>
    intro ρ v hd
    obtain ⟨u, -, hu⟩ := Cleap.Source.Derives.let_iff.mp hd
    exact ⟨u, hu⟩
  | there _ ih =>
    intro ρ v hd
    obtain ⟨w, -, hw⟩ := Cleap.Source.Derives.let_iff.mp hd
    obtain ⟨u, hu⟩ := ih hw
    exact ⟨u, Derives.let_ Derives.free
      ((Cleap.Source.Derives.rename_iff _ (agree_swap u w ρ)).mpr hu)⟩

/-- **The semantic content of `OpenAt`**: the query derives exactly what its open term derives at
some value of the public variable. -/
theorem OpenAt.derives_iff {Γ : Ctx} {a : Ty} {e : Tm Γ a} {Q : Tm (.nat :: Γ) a}
    (h : OpenAt e Q) {ρ : Env Γ} {v : Val a} :
    Derives ρ e v ↔ ∃ u : Val .nat, Derives (.cons u ρ) Q v :=
  ⟨h.exists_of, fun ⟨_, hu⟩ => h.derives_of hu⟩

/-- The observations of a query are those of its open term with the public binder put first. -/
theorem OpenAt.obs_iff {e : Tm [] .nat} {Q : Tm [.nat] .nat} (h : OpenAt e Q) (v : Val .nat) :
    Obs e v ↔ Obs (.let_ .free Q) v := by
  refine and_congr_right fun _ => ?_
  rw [h.derives_iff, (OpenAt.here Q).derives_iff]

/-! ### B2: the graph does not depend on the names or the order of the private unknowns

A source term has no binder names (de Bruijn indices; `Cleap/Source/Syntax.lean`), so renaming a
binder changes nothing. Every reordering of the leading unknowns is a sequence of exchanges of two
adjacent ones; each exchange preserves the open term's derivations, whether both unknowns are
private (`derives_swap_iff`, under the public variable) or one is the public one
(`open_public_swap_iff`: putting the public binder first or second gives open terms with the
same derivations). The graph reads the open term only through its derivations
(`srcGraph_congr`). -/

/-- **Exchange of two adjacent unknowns** preserves derivations, in any environment. -/
theorem derives_swap_iff {Γ : Ctx} {a : Ty} {b : Tm (.nat :: .nat :: Γ) a} {ρ : Env Γ}
    {v : Val a} :
    Derives ρ (.let_ .free (.let_ .free (b.rename swapRen))) v ↔
      Derives ρ (.let_ .free (.let_ .free b)) v := by
  simp only [Cleap.Source.Derives.let_iff]
  constructor
  · rintro ⟨u, -, w, -, h⟩
    exact ⟨w, Derives.free, u, Derives.free,
      (Cleap.Source.Derives.rename_iff _ (agree_swap u w ρ)).mp h⟩
  · rintro ⟨u, -, w, -, h⟩
    exact ⟨w, Derives.free, u, Derives.free,
      (Cleap.Source.Derives.rename_iff _ (agree_swap w u ρ)).mpr h⟩

/-- **The public binder first or second.** For `let x := free; let y := free; b` with `x` public
the open term is `let y := free; b`; for the same program written `let y := free; let x := free;
b'` (`b'` the exchange of `b`) it is `let y := free; b'` renamed back. Both derive the same. -/
theorem open_public_swap_iff {Γ : Ctx} {a : Ty} {b : Tm (.nat :: .nat :: Γ) a} {ρ : Env Γ}
    {u : Val .nat} {v : Val a} :
    Derives (.cons u ρ) (.let_ .free ((b.rename swapRen).rename swapRen)) v ↔
      Derives (.cons u ρ) (.let_ .free b) v := by
  simp only [Cleap.Source.Derives.let_iff]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [Cleap.Source.Derives.rename_iff _ (agree_swap u w ρ),
    Cleap.Source.Derives.rename_iff _ (agree_swap w u ρ)]

/-- **The graph reads the open term only through its derivations.** -/
theorem srcGraph_congr {body body' : Tm [.nat] .nat} {p : List Nat}
    (h : ∀ u v, Derives (.cons u .nil) body v ↔ Derives (.cons u .nil) body' v)
    (ρ : Valuation) (v : Val .nat) : srcGraph body p ρ v ↔ srcGraph body' p ρ v :=
  and_congr_right fun _ => h _ v

/-! ## G2.1: the user's theorem, over decoded values (A2, A3; B1)

G1's statements quantify over valuations that agree on the whole public subtree (`Agree`, kept as
internal vocabulary, A1). What a user reads is a relation between the input numeral `x` and the
observed value `v`: `numGraph body x v`. Soundness: every value a candidate represents at a
valuation that decodes the public root to `x` is in it. Coverage: every value in it is
represented, late in every fee slice and by every stopping run (`LateRep`, A10), at a valuation
of the domain whose public root is the numeral `x`. Nothing is said about the IDs past the root's
arity (A3). -/

/-- The numeral of `m` decodes to `m`. -/
theorem gval_numeral : ∀ m : Nat, gval (gn m) = Val.ofNat m
  | 0 => rfl
  | m + 1 => congrArg Val.succ (gval_numeral m)

/-- **The user's graph** (A2): `v` is total, and the open term derives it with the public input
bound to the numeral `x`. Stated on values: no valuation, root or ID occurs in it. -/
def numGraph (body : Tm [.nat] .nat) (x : Nat) (v : Val .nat) : Prop :=
  Total v ∧ Derives (.cons (Val.ofNat x) .nil) body v

/-- The source graph at a valuation is the user's graph at the numeral its public root decodes
to. -/
theorem srcGraph_iff_numGraph {body : Tm [.nat] .nat} {p : List Nat} {ρ : Valuation} {x : Nat}
    (h : gval (ρ (.prog p)) = Val.ofNat x) (v : Val .nat) :
    srcGraph body p ρ v ↔ numGraph body x v := by
  show (Total v ∧ Derives (.cons (gval (ρ (.prog p))) .nil) body v) ↔ _
  rw [h]
  rfl

/-- **A3.** The source graph at two valuations whose public roots hold the same term is the same,
whatever else they hold, including the IDs below the root past its arity. -/
theorem srcGraph_root {body : Tm [.nat] .nat} {p : List Nat} {σ τ : Valuation}
    (h : σ (.prog p) = τ (.prog p)) (v : Val .nat) : srcGraph body p σ v ↔ srcGraph body p τ v := by
  show (Total v ∧ Derives (.cons (gval (σ (.prog p))) .nil) body v) ↔
    (Total v ∧ Derives (.cons (gval (τ (.prog p))) .nil) body v)
  rw [h]

/-- The canonical valuation of the numeral `x` at the public root (the other roots `0`). -/
def canonAt (p : List Nat) (x : Nat) : Valuation := val (upd (fun _ => gn 0) p (gn x))

theorem canonAt_root (p : List Nat) (x : Nat) : canonAt p x (.prog p) = gn x :=
  show upd (fun _ => gn 0) p (gn x) p = gn x from PairComplete.upd_self _ p _

/-- The canonical valuation of a numeral is in the domain. -/
theorem canonAt_dom {S : TypingCtx} {p : List Nat} (hS : NatOnly S) (hp : S p = some (.data .nat))
    (X : Interface) (x : Nat) : Dom S X (canonAt p x) :=
  ⟨⟨AtomPaired.coherent_val _, PairComplete.wellTyped_val ((PairComplete.rootsOK_zero hS).upd_data hp x)⟩,
    canonOn_val _ _⟩

section User

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [TermTyping α β] [KicsLean.BranchTerm α β]

/-- **B1, soundness** (A2). Every value a candidate represents at a valuation that decodes the
public root to the numeral `x` is in the user's graph at `x`. -/
theorem soundAt_of_graphSound {S : TypingCtx} {body : Tm [.nat] .nat} {p : List Nat}
    {P : Program α} {view : Valuation → β → Option (Val .nat)}
    (h : GraphSound (query body p) (CandRep S P view)) {x : Nat} {σ : Valuation} {v : Val .nat}
    (hx : gval (σ (.prog p)) = Val.ofNat x) (hr : CandRep S P view σ v) : numGraph body x v :=
  (srcGraph_iff_numGraph hx v).mp (h σ σ v (Interface.Agree.refl _ σ) hr)

/-- **B1, coverage** (A2, A10). For each input numeral `x` and each total `v` the open term
derives at `x`, a valuation of the domain whose public root is the numeral `x` represents `v`
late: from some round on in every fee slice, and in every stopping run (`LateRep`, kept whole).
Proved by choosing the canonical valuation of `x` (`canonAt`) and applying graph coverage. -/
theorem coversAt_of_graphCovers {S : TypingCtx} {body : Tm [.nat] .nat} {p : List Nat}
    {sch : KicsLean.ISchedule} {P : Program α} {view : Valuation → β → Option (Val .nat)}
    (hS : NatOnly S) (hp : S p = some (.data .nat))
    (h : GraphCovers (Dom S (iface p)) (query body p) (LateRep S sch P view)) {x : Nat}
    {v : Val .nat} (hg : numGraph body x v) :
    ∃ σ, Dom S (iface p) σ ∧ σ (.prog p) = gn x ∧ LateRep S sch P view σ v := by
  have hρ := canonAt_dom hS hp (iface p) x
  have hgr : srcGraph body p (canonAt p x) v :=
    (srcGraph_iff_numGraph (by rw [canonAt_root, gval_numeral]) v).mpr hg
  obtain ⟨σ, hA, hag, hr⟩ := h _ ⟨_, hρ, Interface.Agree.refl _ _⟩ v hgr
  exact ⟨σ, hA, (hag _ (mem_iface_prog p)).symm.trans (canonAt_root p x), hr⟩

end User

/-! ## G2.4: the closed capabilities from the open ones (A7, A8, A9; B3)

For a query with a named public binder the pairing is generated once, at the public environment
(`q.sndAt`, `q.cmpAt`, on the open term); the closed halves that `#logic_derive_claims` consumes
(`q.snd`, `q.cmpF`) follow by the `let` rule, generalised to `OpenAt`. Soundness needs nothing
more. Completeness completes the public variable's value, which the closed derivation may leave
approximate (with `⊥` inside), to a total one the typing admits, and uses monotonicity of the open
term in its environment (the source semantics' `env_mono`, part of `CmpF` itself). **The
realisation premise** `Realizes` (A9) names the first; for a number root it is discharged
(`realizes_nat`). A later public type must discharge it or be refused. -/

/-- **A9, the realisation premise**: every approximate value of the public variable is below a
value that a root assignment admitted by the typing can give the public root, from any admitted
one. -/
def Realizes (S : TypingCtx) (p : List Nat) : Prop :=
  ∀ (r : List Nat → GTerm) (u : Val .nat), RootsOK S r → ∃ g, RootsOK S (upd r p g) ∧ u ⊑ gval g

/-- **A9 for numbers**: an approximate number is completed by `totN`. -/
theorem realizes_nat {S : TypingCtx} {p : List Nat} (hp : S p = some (.data .nat)) :
    Realizes S p :=
  fun _ u hr => ⟨gn (PairComplete.totN u), hr.upd_data hp _, PairComplete.le_totN u⟩

/-- **The closed soundness half from the open one** (A7). -/
theorem snd_of_open {e : Tm [] .nat} {Q : Tm [.nat] .nat} (ho : OpenAt e Q) {p : List Nat}
    {T : Nat → KicsLean.N.L}
    (h : ∀ n σ, Coherent σ → Snd σ (.cons (pval σ (.hole (.prog p))) .nil) Q (T n)) :
    ∀ n σ, Coherent σ → Snd σ .nil e (T n) :=
  fun n σ hσ => ho.derives_of (h n σ hσ)

/-- **The closed completeness half from the open one** (A7, A9). -/
theorem cmpF_of_open {S : TypingCtx} {e : Tm [] .nat} {Q : Tm [.nat] .nat} (ho : OpenAt e Q)
    {p : List Nat} {T : Nat → KicsLean.N.L} (hR : Realizes S p)
    (h : CmpF S [p] (.cons (.hole (.prog p)) .nil) Q T) : CmpF S [] .nil e T := by
  intro _ r ρ v hr _ hd
  cases ρ
  obtain ⟨u, hu⟩ := ho.exists_of hd
  obtain ⟨g, hg, hle⟩ := hR r u hr
  have hτ : SuppEnv [p] (TEnv.cons (.hole (.prog p)) .nil) :=
    ⟨Supp.hole (List.Mem.head _), trivial⟩
  have hle' : Cleap.Source.Env.Le (.cons u .nil)
      (envOf (val (upd r p g)) (TEnv.cons (.hole (.prog p)) .nil)) := by
    refine Cleap.Source.Env.Le.cons ?_ (fun _ x => nomatch x)
    show u ⊑ gval (upd r p g p)
    rw [PairComplete.upd_self]
    exact hle
  obtain ⟨n, r', hr', -, hv⟩ := h hτ (upd r p g) _ v hg hle' hu
  exact ⟨n, r', hr', (show AgreeOn [] r r' from fun _ hq => by cases hq), hv⟩

/-- **Y2 for an open query**: the closed relation of the graph over the domain is the query's
observations. -/
theorem closed_iff_obs_open {S : TypingCtx} {e : Tm [] .nat} {Q : Tm [.nat] .nat}
    (ho : OpenAt e Q) {p : List Nat} (hS : NatOnly S) (hp : S p = some (.data .nat))
    (v : Val .nat) : closed (Dom S (iface p)) (query Q p) v ↔ Obs e v :=
  (closed_iff_obs hS hp v).trans (ho.obs_iff v).symm

/-- **Y2, soundness, for an open query**: graph soundness gives source soundness of the query. -/
theorem sourceSound_of_graphSound_open {S : TypingCtx} {e : Tm [] .nat} {Q : Tm [.nat] .nat}
    (ho : OpenAt e Q) {p : List Nat} {P : Program N.L}
    (h : GraphSound (query Q p) (CandRep S P scalarView)) : SourceSound S e scalarView P := by
  intro slice sch j c hc σ b v hH hI hv
  exact (ho.obs_iff v).mpr (sourceSound_of_graphSound h slice sch j c hc σ b v hH hI hv)

/-- **Y2, coverage, for an open query**: graph coverage gives coverage of the query. -/
theorem covered_of_graphCovers_open {S : TypingCtx} {e : Tm [] .nat} {Q : Tm [.nat] .nat}
    (ho : OpenAt e Q) {p : List Nat} {sch : KicsLean.ISchedule} {P : Program N.L}
    (hS : NatOnly S) (hp : S p = some (.data .nat))
    (h : GraphCovers (Dom S (iface p)) (query Q p) (LateRep S sch P scalarView)) :
    Covered S sch e scalarView P :=
  fun v hv => covered_of_graphCovers hS hp h v ((ho.obs_iff v).mp hv)

/-! ## G2.5 for the search: the cuts of a round (A11; B4)

The round already records its cuts as flags (`Flags.narrowingCut`, `Flags.budgetCut`); its result
type is not changed. A cut is read off as an event with its cause and the round's index; the
visit has the cut branch at hand (`pvisit`'s `cut` case) but does not keep it, so the location
is `none` (A11: a round-level flag is enough until a client needs branch locations). -/

open KicsLean.Graph (CutCause CutEvent RoundReport)

/-- **The cuts of a round** at index `j`, from its flags: one event for a fuel cut, one for a
budget cut. -/
def roundCuts {α : Type} (j : Nat) (r : KicsLean.PSearchResult α) : List CutEvent :=
  (if r.flags.narrowingCut then [⟨.fuel, j, none⟩] else []) ++
    (if r.flags.budgetCut then [⟨.budget, j, none⟩] else [])

/-- **B4, the event is carried**: a round that ran out of fuel reports a fuel cut. -/
theorem fuel_mem_roundCuts {α : Type} {j : Nat} {r : KicsLean.PSearchResult α}
    (h : r.flags.narrowingCut = true) : ⟨.fuel, j, none⟩ ∈ roundCuts j r := by
  simp [roundCuts, h]

/-- **B4, the event is carried**: a round that ran out of nodes reports a budget cut. -/
theorem budget_mem_roundCuts {α : Type} {j : Nat} {r : KicsLean.PSearchResult α}
    (h : r.flags.budgetCut = true) : ⟨.budget, j, none⟩ ∈ roundCuts j r := by
  simp [roundCuts, h]

/-- Every reported cut has the round's index and a cause the round's flags record. -/
theorem roundCuts_spec {α : Type} {j : Nat} {r : KicsLean.PSearchResult α} {e : CutEvent}
    (h : e ∈ roundCuts j r) : e.stage = j ∧ e.loc = none ∧
      ((e.cause = .fuel ∧ r.flags.narrowingCut = true) ∨
        (e.cause = .budget ∧ r.flags.budgetCut = true)) := by
  unfold roundCuts at h
  cases hn : r.flags.narrowingCut <;> cases hb : r.flags.budgetCut <;>
    simp only [hn, hb, if_true, if_false, Bool.false_eq_true] at h <;> simp at h <;>
    (try rcases h with rfl | rfl) <;> (try subst h) <;> simp_all

/-- **B4, a cut establishes no absence.** A round that reports a cut is not exhaustive. Every
theorem that concludes absence from a round (`searchP_exhaustive`, the K4 coverage of an
exhaustive search, capsules) takes `exhaustive = true` as a premise, so none applies. -/
theorem not_exhaustive_of_cut {α : Type} {j : Nat} {r : KicsLean.PSearchResult α} {e : CutEvent}
    (h : e ∈ roundCuts j r) : r.exhaustive = false := by
  obtain ⟨-, -, hc⟩ := roundCuts_spec h
  unfold KicsLean.PSearchResult.exhaustive KicsLean.Flags.exhaustive
  rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩ <;> simp [hc]

section Report

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [TermTyping α β] [KicsLean.BranchTerm α β]

/-- **The report of one round** (A11) at fee slice `slice` and index `j`: the results of its
candidates (as `candResults`, at that round alone) and its cuts. -/
def roundReport {a : Cleap.Source.Ty} (S : TypingCtx) (slice : Nat) (sch : KicsLean.ISchedule)
    (P : Program α) (view : Valuation → β → Option (Val a)) (j : Nat) : RoundReport (Val a) where
  results r := r.stage = j ∧ ∃ c ∈ (roundI S slice sch P j).candidates, r.gap = gapOf c.label ∧
    r.sat = fun σ => c.answer.branch.Holds S σ ∧ ∃ b, Instance σ c.answer.value b ∧ view σ b = some r.value
  cuts := roundCuts j (roundI S slice sch P j)

/-- The results of one round are results of the run: soundness against the graph transfers. -/
theorem roundReport_results {a : Cleap.Source.Ty} {S : TypingCtx} {slice : Nat}
    {sch : KicsLean.ISchedule} {P : Program α} {view : Valuation → β → Option (Val a)} {j : Nat}
    {r : KicsLean.Graph.Result (Val a)} (h : (roundReport S slice sch P view j).results r) :
    candResults S sch P view r := by
  obtain ⟨rfl, c, hc, hg, hs⟩ := h
  exact ⟨slice, c, hc, hg, hs⟩

/-- A witnessed candidate of a round is a full answer of its report, cut or not (B4, T5). -/
theorem roundReport_witness {a : Cleap.Source.Ty} {S : TypingCtx} {slice : Nat}
    {sch : KicsLean.ISchedule} {P : Program α} {view : Valuation → β → Option (Val a)} {j : Nat}
    {c : KicsLean.Candidate α} (hc : c ∈ (roundI S slice sch P j).candidates)
    {m : List Int} (hl : c.label = .witnessed m) (v : Val a) :
    KicsLean.Graph.answersAt true (roundReport S slice sch P view j).results v
      ⟨true, fun σ => c.answer.branch.Holds S σ ∧ ∃ b, Instance σ c.answer.value b ∧ view σ b = some v⟩ :=
  ⟨⟨v, j, _, none⟩, ⟨rfl, c, hc, by rw [hl]; rfl, rfl⟩, rfl, rfl, rfl⟩

end Report

/-! ## Axioms (acceptance criterion 2: at most `propext` and `Quot.sound`) -/

/-- info: 'Cleap.Bridge.Graph.srcGraph_invariant' does not depend on any axioms -/
#guard_msgs in #print axioms srcGraph_invariant
/-- info: 'Cleap.Bridge.Graph.closedUnderGlue_dom' does not depend on any axioms -/
#guard_msgs in #print axioms closedUnderGlue_dom
/-- info: 'Cleap.Bridge.Graph.graphSound_of_sndAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms graphSound_of_sndAt
/-- info: 'Cleap.Bridge.Graph.graphCovers_of_cmpAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms graphCovers_of_cmpAt
/-- info: 'Cleap.Bridge.Graph.closed_iff_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms closed_iff_obs
/-- info: 'Cleap.Bridge.Graph.sourceSound_of_graphSound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sourceSound_of_graphSound
/-- info: 'Cleap.Bridge.Graph.covered_of_graphCovers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms covered_of_graphCovers

/-- info: 'Cleap.Bridge.Graph.graphSound_of_semA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms graphSound_of_semA
/-- info: 'Cleap.Bridge.Graph.resultsSound_of_graphSound' does not depend on any axioms -/
#guard_msgs in #print axioms resultsSound_of_graphSound
/-- info: 'Cleap.Bridge.Graph.posCovers_of_graphCovers' does not depend on any axioms -/
#guard_msgs in #print axioms posCovers_of_graphCovers

end Cleap.Bridge.Graph
