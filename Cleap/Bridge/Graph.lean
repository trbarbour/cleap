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

/-! ## G2.2, G3.1: the open term of a selection of public binders (S1, S2; A1)

Step G2 named one public binder; step G3 makes the choice data. A **selection** (`Sel`) lists the
public binders among the query's leading unknowns `let x := free`, in source order, each with its
type; every other leading unknown is a private witness. The graph is read from the **open term**:
the query with the public binders removed and their variables read from the outer positions of
its context, in source order (the last public binder innermost). Each private unknown in front of
a public one is kept, in order, with the body renamed (`Sel.pull`) so that the public variables
stay outermost. `OpenAt s e Q` takes the selection as an index, so the proposition records which
binders are public (S1); nothing reads a binder's position off a proof (S2).

The source term of the query is never changed. Two semantic facts carry everything: the open term
at a public environment derives exactly what the query derives with its public binders fixed to
that environment (`OpenAt.fixed_iff`, with `Fixed` read from the source term alone), and the open
term is a function of the selection (`OpenAt.unique`). -/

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

/-- Agreement along two renamings in turn is agreement along their composite. -/
theorem agree_comp {Γ Δ Ε : Ctx} {r₁ : Ren Γ Δ} {r₂ : Ren Δ Ε} {ρ₁ : Env Γ} {ρ₂ : Env Δ}
    {ρ₃ : Env Ε} (h₁ : Cleap.Source.Env.Agree r₁ ρ₁ ρ₂) (h₂ : Cleap.Source.Env.Agree r₂ ρ₂ ρ₃) :
    Cleap.Source.Env.Agree (fun a x => r₂ a (r₁ a x)) ρ₁ ρ₃ :=
  fun a x => (h₂ a (r₁ a x)).trans (h₁ a x)

/-- **One public binder of a selection** (S1): the number of private leading unknowns between it
and the previous public binder (or the start of the query), and its type. -/
structure Pick where
  gap : Nat
  ty : Ty
  deriving DecidableEq, Repr

/-- **The selection** (S1): the public binders among the leading unknowns, in source order. The
gap encoding makes every list a valid selection: positions increase by construction. -/
abbrev Sel := List Pick

/-- The positions of the public binders, counting leading unknowns from `k`. -/
def Sel.positionsFrom : Nat → Sel → List Nat
  | _, [] => []
  | k, p :: s => (k + p.gap) :: Sel.positionsFrom (k + p.gap + 1) s

/-- The positions of the public binders among the leading unknowns (the outermost is `0`). -/
def Sel.positions (s : Sel) : List Nat := Sel.positionsFrom 0 s

/-- The context of the open term over `Γ`: the public binders' types pushed in source order. -/
def Sel.ctx : Sel → Ctx → Ctx
  | [], Γ => Γ
  | p :: s, Γ => Sel.ctx s (p.ty :: Γ)

/-- **The public environment** (S5): one value per public binder, in source order. -/
def Sel.PEnv : Sel → Type
  | [] => Unit
  | p :: s => Val p.ty × Sel.PEnv s

/-- The environment of the open term: the public values pushed in source order over `ρ`. -/
def Sel.extend : (s : Sel) → {Γ : Ctx} → Sel.PEnv s → Env Γ → Env (Sel.ctx s Γ)
  | [], _, _, ρ => ρ
  | _ :: s, _, (u, us), ρ => Sel.extend s us (.cons u ρ)

/-- A renaming of the context below the public variables, lifted past them. -/
def Sel.liftRen : (s : Sel) → {Γ Δ : Ctx} → Ren Γ Δ → Ren (Sel.ctx s Γ) (Sel.ctx s Δ)
  | [], _, _, r => r
  | _ :: s, _, _, r => Sel.liftRen s r.lift

/-- Moves a private variable from below the public variables to the innermost position. -/
def Sel.pull : (s : Sel) → {Γ : Ctx} → {c : Ty} → Ren (Sel.ctx s (c :: Γ)) (c :: Sel.ctx s Γ)
  | [], _, _ => fun _ x => x
  | p :: s, Γ, _ => fun a x => Sel.pull s (Γ := p.ty :: Γ) a (Sel.liftRen s swapRen a x)

theorem Sel.agree_liftRen : ∀ (s : Sel) {Γ Δ : Ctx} {r : Ren Γ Δ} {ρ : Env Γ} {ρ' : Env Δ}
    (_ : Cleap.Source.Env.Agree r ρ ρ') (us : Sel.PEnv s),
    Cleap.Source.Env.Agree (Sel.liftRen s r) (Sel.extend s us ρ) (Sel.extend s us ρ')
  | [], _, _, _, _, _, h, _ => h
  | _ :: s, _, _, _, _, _, h, (u, us) => Sel.agree_liftRen s (h.lift u) us

/-- `Sel.pull` relates the environment with a private value below the public ones to the one
with that value innermost. -/
theorem Sel.agree_pull : ∀ (s : Sel) {Γ : Ctx} {c : Ty} (us : Sel.PEnv s) (w : Val c) (ρ : Env Γ),
    Cleap.Source.Env.Agree (Sel.pull s) (Sel.extend s us (.cons w ρ)) (.cons w (Sel.extend s us ρ))
  | [], _, _, _, _, _ => fun _ _ => rfl
  | p :: s, Γ, _, (u, us), w, ρ => by
    show Cleap.Source.Env.Agree
      (fun a x => Sel.pull s (Γ := p.ty :: Γ) a (Sel.liftRen s swapRen a x)) _ _
    exact agree_comp (Sel.agree_liftRen s (agree_swap u w ρ) us) (Sel.agree_pull s us w (.cons u ρ))

/-- **The open term of a selection** (S1; A1). `OpenAt s e Q`: the leading unknowns of `e` that
`s` selects are removed, their variables read from the outer positions of `Q`'s context in
source order; each private unknown in front of a public one is kept, in order. The private
unknowns after the last public one stay in the remainder. -/
inductive OpenAt : (s : Sel) → {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm (Sel.ctx s Γ) a → Prop
  /-- No public binder left: the rest of the query is the open term. -/
  | done {Γ : Ctx} {a : Ty} (e : Tm Γ a) : OpenAt [] e e
  /-- The next leading unknown is public: removed, its variable pushed. -/
  | pub {Γ : Ctx} {a t : Ty} {s : Sel} {b : Tm (t :: Γ) a} {Q : Tm (Sel.ctx s (t :: Γ)) a} :
      OpenAt s b Q → OpenAt (⟨0, t⟩ :: s) (.let_ .free b) Q
  /-- The next leading unknown is private, in front of a public one: kept, with the body renamed
  so that the public variables stay outermost. -/
  | priv {Γ : Ctx} {a c t : Ty} {k : Nat} {s : Sel} {b : Tm (c :: Γ) a}
      {Q : Tm (Sel.ctx (⟨k, t⟩ :: s) (c :: Γ)) a} :
      OpenAt (⟨k, t⟩ :: s) b Q →
        OpenAt (⟨k + 1, t⟩ :: s) (.let_ .free b) (.let_ .free (Q.rename (Sel.pull (⟨k, t⟩ :: s))))

/-- **The query with its public binders fixed** (S5, S6, S7), read from the source term alone:
the selected leading unknowns take the values of the public environment, in source order; each
private one takes any value. -/
inductive Fixed : (s : Sel) → {Γ : Ctx} → {a : Ty} → Sel.PEnv s → Env Γ → Tm Γ a → Val a → Prop
  /-- No public binder left: an ordinary derivation. -/
  | done {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} :
      Derives ρ e v → Fixed [] () ρ e v
  /-- A public binder takes the next public value. -/
  | pub {Γ : Ctx} {a t : Ty} {s : Sel} {u : Val t} {us : Sel.PEnv s} {ρ : Env Γ}
      {b : Tm (t :: Γ) a} {v : Val a} :
      Fixed s us (.cons u ρ) b v → Fixed (⟨0, t⟩ :: s) (u, us) ρ (.let_ .free b) v
  /-- A private binder in front of a public one takes any value. -/
  | priv {Γ : Ctx} {a c t : Ty} {k : Nat} {s : Sel} {us : Val t × Sel.PEnv s} {w : Val c}
      {ρ : Env Γ} {b : Tm (c :: Γ) a} {v : Val a} :
      Fixed (⟨k, t⟩ :: s) us (.cons w ρ) b v → Fixed (⟨k + 1, t⟩ :: s) us ρ (.let_ .free b) v

theorem Fixed.done_iff {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a} {u : Sel.PEnv []} :
    Fixed [] u ρ e v ↔ Derives ρ e v :=
  ⟨fun h => by cases h; assumption, fun h => .done h⟩

theorem Fixed.pub_iff {Γ : Ctx} {a t : Ty} {s : Sel} {u : Val t} {us : Sel.PEnv s} {ρ : Env Γ}
    {b : Tm (t :: Γ) a} {v : Val a} :
    Fixed (⟨0, t⟩ :: s) (u, us) ρ (.let_ .free b) v ↔ Fixed s us (.cons u ρ) b v :=
  ⟨fun h => by cases h; assumption, fun h => .pub h⟩

theorem Fixed.priv_iff {Γ : Ctx} {a c t : Ty} {k : Nat} {s : Sel} {us : Val t × Sel.PEnv s}
    {ρ : Env Γ} {b : Tm (c :: Γ) a} {v : Val a} :
    Fixed (⟨k + 1, t⟩ :: s) us ρ (.let_ .free b) v ↔
      ∃ w : Val c, Fixed (⟨k, t⟩ :: s) us (.cons w ρ) b v :=
  ⟨fun h => by cases h; exact ⟨_, ‹_›⟩, fun ⟨_, h⟩ => .priv h⟩

/-- **The semantic content of `OpenAt`** (A1): the open term at a public environment derives
exactly what the query derives with its public binders fixed to that environment. -/
theorem OpenAt.fixed_iff {s : Sel} {Γ : Ctx} {a : Ty} {e : Tm Γ a} {Q : Tm (Sel.ctx s Γ) a}
    (h : OpenAt s e Q) : ∀ {us : Sel.PEnv s} {ρ : Env Γ} {v : Val a},
      Derives (Sel.extend s us ρ) Q v ↔ Fixed s us ρ e v := by
  induction h with
  | done e => intro us ρ v; exact Fixed.done_iff.symm
  | pub _ ih =>
    intro us ρ v
    obtain ⟨u, us⟩ := us
    exact (ih (us := us) (ρ := .cons u ρ)).trans Fixed.pub_iff.symm
  | @priv Γ a c t k s b Q _ ih =>
    intro us ρ v
    rw [Fixed.priv_iff, Cleap.Source.Derives.let_iff]
    refine exists_congr fun w => ?_
    have hr := Cleap.Source.Derives.rename_iff Q (v := v) (Sel.agree_pull (⟨k, t⟩ :: s) us w ρ)
    rw [← ih]
    exact ⟨fun h => hr.mp h.2, fun h => ⟨Derives.free, hr.mpr h⟩⟩

/-- Every derivation of the query is one with its public binders fixed to some environment. -/
theorem OpenAt.exists_fixed_iff {s : Sel} {Γ : Ctx} {a : Ty} {e : Tm Γ a}
    {Q : Tm (Sel.ctx s Γ) a} (h : OpenAt s e Q) : ∀ {ρ : Env Γ} {v : Val a},
      Derives ρ e v ↔ ∃ us : Sel.PEnv s, Fixed s us ρ e v := by
  induction h with
  | done e => intro ρ v; exact ⟨fun h => ⟨(), .done h⟩, fun ⟨_, h⟩ => Fixed.done_iff.mp h⟩
  | pub _ ih =>
    intro ρ v
    rw [Cleap.Source.Derives.let_iff]
    constructor
    · rintro ⟨u, -, hb⟩
      obtain ⟨us, hus⟩ := ih.mp hb
      exact ⟨(u, us), .pub hus⟩
    · rintro ⟨⟨u, us⟩, hf⟩
      exact ⟨u, Derives.free, ih.mpr ⟨us, Fixed.pub_iff.mp hf⟩⟩
  | priv _ ih =>
    intro ρ v
    rw [Cleap.Source.Derives.let_iff]
    constructor
    · rintro ⟨w, -, hb⟩
      obtain ⟨us, hus⟩ := ih.mp hb
      exact ⟨us, .priv hus⟩
    · rintro ⟨us, hf⟩
      obtain ⟨w, hw⟩ := Fixed.priv_iff.mp hf
      exact ⟨w, Derives.free, ih.mpr ⟨us, hw⟩⟩

/-- The query derives exactly what its open term derives at some public environment. -/
theorem OpenAt.derives_iff {s : Sel} {Γ : Ctx} {a : Ty} {e : Tm Γ a} {Q : Tm (Sel.ctx s Γ) a}
    (h : OpenAt s e Q) {ρ : Env Γ} {v : Val a} :
    Derives ρ e v ↔ ∃ us : Sel.PEnv s, Derives (Sel.extend s us ρ) Q v := by
  rw [h.exists_fixed_iff]
  exact exists_congr fun _ => h.fixed_iff.symm

/-- **The open term is a function of the selection** (S1). -/
theorem OpenAt.unique {s : Sel} {Γ : Ctx} {a : Ty} {e : Tm Γ a} {Q : Tm (Sel.ctx s Γ) a}
    (h : OpenAt s e Q) : ∀ {Q' : Tm (Sel.ctx s Γ) a}, OpenAt s e Q' → Q = Q' := by
  induction h with
  | done e => intro Q' h'; cases h'; rfl
  | pub _ ih => intro Q' h'; cases h'; exact ih ‹_›
  | priv _ ih => intro Q' h'; cases h'; rw [ih ‹_›]

/-- The open term of one public number binder (G2): the public variable is the only one. -/
theorem OpenAt.here {Γ : Ctx} {a : Ty} (b : Tm (.nat :: Γ) a) :
    OpenAt [⟨0, .nat⟩] (.let_ .free b) b :=
  .pub (.done b)

/-- The observations of a query with one public number binder are those of its open term with
the public binder put first (G2's form, derived). -/
theorem OpenAt.obs_iff {k : Nat} {e : Tm [] .nat} {Q : Tm [.nat] .nat}
    (h : OpenAt [⟨k, .nat⟩] e Q) (v : Val .nat) : Obs e v ↔ Obs (.let_ .free Q) v := by
  refine and_congr_right fun _ => ?_
  rw [h.derives_iff, (OpenAt.here Q).derives_iff]
  exact ⟨fun ⟨us, hu⟩ => ⟨us, hu⟩, fun ⟨us, hu⟩ => ⟨us, hu⟩⟩

/-! ### B2, S6, S7: reordering the leading unknowns

A source term has no binder names (de Bruijn indices; `Cleap/Source/Syntax.lean`), so renaming a
binder changes nothing. Every reordering of the leading unknowns is a sequence of exchanges of two
adjacent ones. An exchange of the first two is `Fixed.exch_iff`: at the exchanged selection
(`Sel.exch`) and environment (`Sel.exchEnv`) the derivations are the same; the environment is
permuted exactly when both unknowns are public (S7), and is otherwise the same (S6). An exchange
further in lifts through the binders in front of it (`Fixed.pub_congr`, `Fixed.priv_congr`), and
the open terms follow by `OpenAt.fixed_iff`. -/

/-- **A renaming below the binders**, against agreeing environments, preserves the query with its
public binders fixed. -/
theorem Fixed.rename_iff : ∀ (s : Sel) {Γ Δ : Ctx} {a : Ty} (e : Tm Γ a) {r : Ren Γ Δ}
    {ρ : Env Γ} {ρ' : Env Δ} {us : Sel.PEnv s} {v : Val a}, Cleap.Source.Env.Agree r ρ ρ' →
    (Fixed s us ρ' (e.rename r) v ↔ Fixed s us ρ e v)
  | [], _, _, _, e, _, _, _, _, _, h => by
    rw [Fixed.done_iff, Fixed.done_iff]; exact Cleap.Source.Derives.rename_iff e h
  | ⟨g, t⟩ :: s, _, _, _, e, r, ρ, ρ', us, v, h => by
    cases e with
    | let_ e₁ b =>
      cases e₁ with
      | free =>
        cases g with
        | zero =>
          obtain ⟨u, us⟩ := us
          constructor
          · intro hf; cases hf with
            | pub hb => exact .pub ((Fixed.rename_iff s _ (h.lift u)).mp hb)
          · intro hf; cases hf with
            | pub hb => exact .pub ((Fixed.rename_iff s _ (h.lift u)).mpr hb)
        | succ k =>
          constructor
          · intro hf; cases hf with
            | priv hb => exact .priv ((Fixed.rename_iff _ b (h.lift _)).mp hb)
          · intro hf; cases hf with
            | priv hb => exact .priv ((Fixed.rename_iff _ _ (h.lift _)).mpr hb)
      | _ => constructor <;> intro hf <;> cases hf
    | _ => constructor <;> intro hf <;> cases hf

/-- Exchange of two adjacent unknowns of any types preserves derivations. -/
theorem derives_exch_iff {Γ : Ctx} {a c₁ c₂ : Ty} {b : Tm (c₂ :: c₁ :: Γ) a} {ρ : Env Γ}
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

/-- **Exchange of two adjacent unknowns** (G2's B2, at numbers) preserves derivations. -/
theorem derives_swap_iff {Γ : Ctx} {a : Ty} {b : Tm (.nat :: .nat :: Γ) a} {ρ : Env Γ}
    {v : Val a} :
    Derives ρ (.let_ .free (.let_ .free (b.rename swapRen))) v ↔
      Derives ρ (.let_ .free (.let_ .free b)) v :=
  derives_exch_iff

/-- **The public binder first or second** (G2's B2). For `let x := free; let y := free; b` with
`x` public the open term is `let y := free; b`; for the same program written `let y := free; let
x := free; b'` (`b'` the exchange of `b`) it is `let y := free; b'` renamed back. Both derive the
same. -/
theorem open_public_swap_iff {Γ : Ctx} {a : Ty} {b : Tm (.nat :: .nat :: Γ) a} {ρ : Env Γ}
    {u : Val .nat} {v : Val a} :
    Derives (.cons u ρ) (.let_ .free ((b.rename swapRen).rename swapRen)) v ↔
      Derives (.cons u ρ) (.let_ .free b) v := by
  simp only [Cleap.Source.Derives.let_iff]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [Cleap.Source.Derives.rename_iff _ (agree_swap u w ρ),
    Cleap.Source.Derives.rename_iff _ (agree_swap w u ρ)]

/-- One more private unknown in front of a selection's first public binder. -/
def Sel.bump : Sel → Sel
  | [] => []
  | ⟨g, t⟩ :: s => ⟨g + 1, t⟩ :: s

/-- The public environment is unchanged by `Sel.bump`. -/
def Sel.bumpEnv : (s : Sel) → Sel.PEnv s → Sel.PEnv (Sel.bump s)
  | [], u => u
  | _ :: _, u => u

/-- **The selection after exchanging the first two leading unknowns.** -/
def Sel.exch : Sel → Sel
  | [] => []
  | [⟨0, t⟩] => [⟨1, t⟩]
  | ⟨0, t⟩ :: ⟨0, t'⟩ :: s => ⟨0, t'⟩ :: ⟨0, t⟩ :: s
  | ⟨0, t⟩ :: ⟨g + 1, t'⟩ :: s => ⟨1, t⟩ :: ⟨g, t'⟩ :: s
  | ⟨1, t⟩ :: s => ⟨0, t⟩ :: Sel.bump s
  | ⟨k + 2, t⟩ :: s => ⟨k + 2, t⟩ :: s

/-- **The public environment after the exchange**: the two values swapped when both unknowns are
public (S7), unchanged otherwise (S6). -/
def Sel.exchEnv : (s : Sel) → Sel.PEnv s → Sel.PEnv (Sel.exch s)
  | [], u => u
  | [⟨0, _⟩], u => u
  | ⟨0, _⟩ :: ⟨0, _⟩ :: _, (u, u', us) => (u', u, us)
  | ⟨0, _⟩ :: ⟨_ + 1, _⟩ :: _, u => u
  | ⟨1, _⟩ :: s, (u, us) => (u, Sel.bumpEnv s us)
  | ⟨_ + 2, _⟩ :: _, u => u

theorem Fixed.bump_iff : ∀ {s : Sel} {Γ : Ctx} {a c : Ty} {us : Sel.PEnv s} {ρ : Env Γ}
    {b : Tm (c :: Γ) a} {v : Val a},
    Fixed (Sel.bump s) (Sel.bumpEnv s us) ρ (.let_ .free b) v ↔
      ∃ w : Val c, Fixed s us (.cons w ρ) b v
  | [], _, _, _, us, ρ, b, v => by
    show Fixed [] us ρ _ v ↔ _
    rw [Fixed.done_iff, Cleap.Source.Derives.let_iff]
    exact ⟨fun ⟨w, _, h⟩ => ⟨w, .done h⟩, fun ⟨w, h⟩ => ⟨w, Derives.free, Fixed.done_iff.mp h⟩⟩
  | ⟨_, _⟩ :: _, _, _, _, _, _, _, _ => Fixed.priv_iff

/-- **S6 and S7: exchanging the first two leading unknowns.** The query with its first two
unknowns exchanged (its body renamed by `swapRen`) has, at the exchanged selection and public
environment, exactly the derivations of the original. When both unknowns are public the
environment's two values are swapped (S7: a proved permutation, never a silent swap of
coordinates); otherwise it is the same environment (S6). -/
theorem Fixed.exch_iff : ∀ (s : Sel) {Γ : Ctx} {a c₁ c₂ : Ty} (us : Sel.PEnv s) (ρ : Env Γ)
    (b : Tm (c₂ :: c₁ :: Γ) a) (v : Val a),
    Fixed (Sel.exch s) (Sel.exchEnv s us) ρ (.let_ .free (.let_ .free (b.rename swapRen))) v ↔
      Fixed s us ρ (.let_ .free (.let_ .free b)) v
  | [], _, _, _, _, us, ρ, b, v => by
    show Fixed [] us ρ _ v ↔ _
    rw [Fixed.done_iff, Fixed.done_iff]; exact derives_exch_iff
  | [⟨0, t⟩], _, _, _, _, u, ρ, b, v => by
    obtain ⟨u, ⟨⟩⟩ := u
    show Fixed [⟨1, t⟩] (u, ()) ρ _ v ↔ Fixed [⟨0, t⟩] (u, ()) ρ _ v
    constructor
    · intro h
      cases h with
      | priv h =>
        cases h with
        | pub h =>
          rw [Fixed.done_iff] at h
          refine .pub (.done ?_)
          rw [Cleap.Source.Derives.let_iff]
          exact ⟨_, Derives.free, (Cleap.Source.Derives.rename_iff b (agree_swap _ _ ρ)).mp h⟩
    · intro h
      cases h with
      | pub h =>
        rw [Fixed.done_iff, Cleap.Source.Derives.let_iff] at h
        obtain ⟨w, -, hw⟩ := h
        exact .priv (.pub (.done ((Cleap.Source.Derives.rename_iff b (agree_swap _ _ ρ)).mpr hw)))
  | ⟨0, t⟩ :: ⟨0, t'⟩ :: s, _, _, _, _, us, ρ, b, v => by
    obtain ⟨u, u', us⟩ := us
    show Fixed (⟨0, t'⟩ :: ⟨0, t⟩ :: s) (u', u, us) ρ _ v ↔
      Fixed (⟨0, t⟩ :: ⟨0, t'⟩ :: s) (u, u', us) ρ _ v
    constructor
    · intro h
      cases h with
      | pub h => cases h with
        | pub h => exact .pub (.pub ((Fixed.rename_iff s b (agree_swap u' u ρ)).mp h))
    · intro h
      cases h with
      | pub h => cases h with
        | pub h => exact .pub (.pub ((Fixed.rename_iff s _ (agree_swap u' u ρ)).mpr h))
  | ⟨0, t⟩ :: ⟨g + 1, t'⟩ :: s, _, _, _, _, us, ρ, b, v => by
    obtain ⟨u, us⟩ := us
    show Fixed (⟨1, t⟩ :: ⟨g, t'⟩ :: s) (u, us) ρ _ v ↔
      Fixed (⟨0, t⟩ :: ⟨g + 1, t'⟩ :: s) (u, us) ρ _ v
    constructor
    · intro h
      cases h with
      | priv h => cases h with
        | pub h => exact .pub (.priv ((Fixed.rename_iff _ b (agree_swap _ _ ρ)).mp h))
    · intro h
      cases h with
      | pub h => cases h with
        | priv h => exact .priv (.pub ((Fixed.rename_iff _ _ (agree_swap _ _ ρ)).mpr h))
  | ⟨1, t⟩ :: s, _, _, _, _, us, ρ, b, v => by
    obtain ⟨u, us⟩ := us
    show Fixed (⟨0, t⟩ :: Sel.bump s) (u, Sel.bumpEnv s us) ρ _ v ↔
      Fixed (⟨1, t⟩ :: s) (u, us) ρ _ v
    constructor
    · intro h
      cases h with
      | pub h =>
        obtain ⟨w, hw⟩ := Fixed.bump_iff.mp h
        exact .priv (.pub ((Fixed.rename_iff s b (agree_swap _ _ ρ)).mp hw))
    · intro h
      cases h with
      | priv h => cases h with
        | pub h =>
          exact .pub (Fixed.bump_iff.mpr ⟨_, (Fixed.rename_iff s _ (agree_swap _ _ ρ)).mpr h⟩)
  | ⟨k + 2, t⟩ :: s, _, _, _, _, us, ρ, b, v => by
    show Fixed (⟨k + 2, t⟩ :: s) us ρ _ v ↔ Fixed (⟨k + 2, t⟩ :: s) us ρ _ v
    constructor
    · intro h
      cases h with
      | priv h => cases h with
        | priv h => exact .priv (.priv ((Fixed.rename_iff _ b (agree_swap _ _ ρ)).mp h))
    · intro h
      cases h with
      | priv h => cases h with
        | priv h => exact .priv (.priv ((Fixed.rename_iff _ _ (agree_swap _ _ ρ)).mpr h))

/-- **An exchange under a public binder.** -/
theorem Fixed.pub_congr {s s' : Sel} {Γ : Ctx} {a t : Ty} {us : Sel.PEnv s} {us' : Sel.PEnv s'}
    {b b' : Tm (t :: Γ) a} {u : Val t} {ρ : Env Γ} {v : Val a}
    (h : Fixed s' us' (.cons u ρ) b' v ↔ Fixed s us (.cons u ρ) b v) :
    Fixed (⟨0, t⟩ :: s') (u, us') ρ (.let_ .free b') v ↔
      Fixed (⟨0, t⟩ :: s) (u, us) ρ (.let_ .free b) v := by
  rw [Fixed.pub_iff, Fixed.pub_iff]; exact h

/-- **An exchange under a private binder.** -/
theorem Fixed.priv_congr {k k' : Nat} {t t' : Ty} {s s' : Sel} {Γ : Ctx} {a c : Ty}
    {us : Val t × Sel.PEnv s} {us' : Val t' × Sel.PEnv s'} {b b' : Tm (c :: Γ) a} {ρ : Env Γ}
    {v : Val a}
    (h : ∀ w : Val c,
      Fixed (⟨k', t'⟩ :: s') us' (.cons w ρ) b' v ↔ Fixed (⟨k, t⟩ :: s) us (.cons w ρ) b v) :
    Fixed (⟨k' + 1, t'⟩ :: s') us' ρ (.let_ .free b') v ↔
      Fixed (⟨k + 1, t⟩ :: s) us ρ (.let_ .free b) v := by
  rw [Fixed.priv_iff, Fixed.priv_iff]; exact exists_congr h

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

/-! ## G3.2: several public number inputs (A2; S5)

A **number selection** (`NumSel`) is a selection whose public binders are numbers, each with the
root the translation allocated to it (`NumPub`). Its projection `NumSel.sel` is the selection
`OpenAt` is indexed by; its roots form the interface (`ifaceN`). The public environment of the open
term is read off a valuation at those roots (`NumSel.decode`), and the user's graph (`selGraph`)
takes the public environment in source order (S5). Every theorem of G1 and G2 for one input has its
form here for several (`graphSound_of_sndAtN`, `graphCovers_of_cmpAtN`, the closed halves, the
user's `soundAtN` and `coversAtN`); G2's statements are these at one input. -/

/-- One public number binder: its gap (as in `Pick`), its root, and its source name (S3). The name
is not part of any proposition about the graph: it is what the evidence requests check against the
skeleton (a selection whose index moved while its name stayed is refused there, T2). -/
structure NumPub where
  gap : Nat
  root : List Nat
  name : String
  deriving DecidableEq, Repr

/-- **A number selection**: the public binders, numbers, in source order, with their roots. -/
abbrev NumSel := List NumPub

/-- The selection of a number selection (S1): positions and types. -/
def NumSel.sel (ns : NumSel) : Sel := ns.map fun n => ⟨n.gap, .nat⟩

/-- The public roots, in source order. -/
def NumSel.roots (ns : NumSel) : List (List Nat) := ns.map NumPub.root

/-- The bound terms of the public variables: the holes at their roots, pushed in source order. -/
def NumSel.holes : (ns : NumSel) → {Γ : Ctx} → TEnv Γ → TEnv (Sel.ctx (NumSel.sel ns) Γ)
  | [], _, τ => τ
  | n :: ns, _, τ => NumSel.holes ns (.cons (.hole (.prog n.root)) τ)

/-- The public environment a valuation gives: the value of each public root. -/
def NumSel.decode : (ns : NumSel) → Valuation → Sel.PEnv (NumSel.sel ns)
  | [], _ => ()
  | n :: ns, σ => (pval σ (.hole (.prog n.root)), NumSel.decode ns σ)

theorem NumSel.envOf_holes (σ : Valuation) : ∀ (ns : NumSel) {Γ : Ctx} (τ : TEnv Γ),
    envOf σ (NumSel.holes ns τ) = Sel.extend (NumSel.sel ns) (NumSel.decode ns σ) (envOf σ τ)
  | [], _, _ => rfl
  | n :: ns, _, τ => NumSel.envOf_holes σ ns (.cons (.hole (.prog n.root)) τ)

theorem NumSel.envOf_holes_congr {σ τ : Valuation} : ∀ (ns : NumSel) {Γ : Ctx} (T : TEnv Γ),
    (∀ p ∈ NumSel.roots ns, σ (.prog p) = τ (.prog p)) → envOf σ T = envOf τ T →
    envOf σ (NumSel.holes ns T) = envOf τ (NumSel.holes ns T)
  | [], _, _, _, h => h
  | n :: ns, _, T, hr, h => by
    apply NumSel.envOf_holes_congr ns _ (fun p hp => hr p (List.mem_cons_of_mem _ hp))
    show Env.cons (gval (σ (.prog n.root))) (envOf σ T) = Env.cons (gval (τ (.prog n.root))) (envOf τ T)
    rw [hr n.root (List.mem_cons_self ..), h]

theorem NumSel.suppEnv_holes {R : List (List Nat)} : ∀ (ns : NumSel) {Γ : Ctx} {T : TEnv Γ},
    (∀ p ∈ NumSel.roots ns, p ∈ R) → SuppEnv R T → SuppEnv R (NumSel.holes ns T)
  | [], _, _, _, h => h
  | n :: ns, _, _, hr, h =>
    NumSel.suppEnv_holes ns (fun p hp => hr p (List.mem_cons_of_mem _ hp))
      ⟨Supp.hole (by rw [PairComplete.rootOf]; exact hr n.root (List.mem_cons_self ..)), h⟩

/-- **The interface of a number selection**: its roots. -/
def ifaceN (ns : NumSel) : Interface := ⟨NumSel.roots ns⟩

theorem mem_ifaceN {ns : NumSel} {p : List Nat} (h : p ∈ NumSel.roots ns) :
    KicsLean.NegProjection.rootOf (.prog p) ∈ (ifaceN ns).roots := h

/-- **The source graph of a number selection** (X2): `v` is total, and the open term derives it
with the public variables bound to the values of the public roots. -/
def srcGraphN (ns : NumSel) (Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat) (ρ : Valuation)
    (v : Val .nat) : Prop :=
  Total v ∧ Derives (envOf ρ (NumSel.holes ns .nil)) Q v

/-- The source graph of a number selection reads only the public roots (X4). -/
theorem srcGraphN_invariant (ns : NumSel) (Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat)
    (v : Val .nat) : (ifaceN ns).Invariant (srcGraphN ns Q · v) := by
  intro σ τ hag ⟨ht, hd⟩
  refine ⟨ht, ?_⟩
  rw [← NumSel.envOf_holes_congr ns .nil (fun p hp => hag _ (mem_ifaceN hp)) rfl]
  exact hd

/-- **The query of a number selection**: positive polarity, its roots, its source graph. At one
input it is `query` (`queryN_one`). -/
def queryN (ns : NumSel) (Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat) : Query (Val .nat) where
  sign := true
  iface := ifaceN ns
  graph := srcGraphN ns Q
  invariant := srcGraphN_invariant ns Q

theorem queryN_one (k : Nat) (p : List Nat) (n : String) (Q : Tm [.nat] .nat) :
    queryN [⟨k, p, n⟩] Q = query Q p := rfl

/-- **The user's graph at a public environment** (A2, S5): `v` is total, and the open term
derives it with the public variables bound to `u`, in source order. No valuation, root or ID
occurs in it. At one input it is `numGraph`. -/
def selGraph (s : Sel) {a : Ty} (Q : Tm (Sel.ctx s []) a) (u : Sel.PEnv s) (v : Val a) : Prop :=
  Total v ∧ Derives (Sel.extend s u .nil) Q v

/-- The user's graph is the query with its public binders fixed (`Fixed`), read from the source
term. -/
theorem selGraph_iff_fixed {s : Sel} {a : Ty} {e : Tm [] a} {Q : Tm (Sel.ctx s []) a}
    (ho : OpenAt s e Q) (u : Sel.PEnv s) (v : Val a) :
    selGraph s Q u v ↔ Total v ∧ Fixed s u .nil e v :=
  and_congr_right fun _ => ho.fixed_iff

theorem srcGraphN_iff (ns : NumSel) (Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat) (ρ : Valuation)
    (v : Val .nat) : srcGraphN ns Q ρ v ↔ selGraph (NumSel.sel ns) Q (NumSel.decode ns ρ) v := by
  unfold srcGraphN selGraph
  rw [NumSel.envOf_holes]
  rfl

/-- **A2, soundness for the search**, at several inputs: from the soundness half at the public
environment. -/
theorem graphSound_of_sndAtN {S : TypingCtx} {ns : NumSel}
    {Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat} {P : Program N.L}
    (hG : ∀ n, KicsLean.Simulates.Good [] (P n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (hs : ∀ n σ, Coherent σ → Snd σ (envOf σ (NumSel.holes ns .nil)) Q (P n Supply.root).toRef) :
    GraphSound (queryN ns Q) (CandRep S P scalarView) := by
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

/-! ### Setting the public roots -/

/-- Each public root set to the completion of its value in `us` (A9 for several numbers). -/
def NumSel.updAll (r : List Nat → GTerm) : (ns : NumSel) → Sel.PEnv (NumSel.sel ns) →
    List Nat → GTerm
  | [], _ => r
  | n :: ns, (u, us) => upd (NumSel.updAll r ns us) n.root (gn (PairComplete.totN u))

/-- Each value of `us` is below what `r` gives its root. -/
def NumSel.AllLe : (ns : NumSel) → Sel.PEnv (NumSel.sel ns) → (List Nat → GTerm) → Prop
  | [], _, _ => True
  | n :: ns, (u, us), r => u ⊑ gval (r n.root) ∧ NumSel.AllLe ns us r

theorem NumSel.AllLe.congr {r r' : List Nat → GTerm} : ∀ {ns : NumSel}
    {us : Sel.PEnv (NumSel.sel ns)},
    NumSel.AllLe ns us r → (∀ p ∈ NumSel.roots ns, r p = r' p) → NumSel.AllLe ns us r'
  | [], _, _, _ => trivial
  | n :: _, (_, _), ⟨h, hs⟩, hr => by
    refine ⟨?_, NumSel.AllLe.congr hs (fun p hp => hr p (List.mem_cons_of_mem _ hp))⟩
    rw [← hr n.root (List.mem_cons_self ..)]; exact h

theorem NumSel.rootsOK_updAll {S : TypingCtx} {r : List Nat → GTerm} (hr : RootsOK S r) :
    ∀ {ns : NumSel} (us : Sel.PEnv (NumSel.sel ns)),
      (∀ p ∈ NumSel.roots ns, S p = some (.data .nat)) → RootsOK S (NumSel.updAll r ns us)
  | [], _, _ => hr
  | n :: _, (_, us), hp =>
    (NumSel.rootsOK_updAll hr us (fun p hq => hp p (List.mem_cons_of_mem _ hq))).upd_data
      (hp n.root (List.mem_cons_self ..)) _

theorem NumSel.allLe_updAll (r : List Nat → GTerm) : ∀ {ns : NumSel}
    (us : Sel.PEnv (NumSel.sel ns)), (NumSel.roots ns).Nodup →
      NumSel.AllLe ns us (NumSel.updAll r ns us)
  | [], _, _ => trivial
  | n :: _, (u, us), hnd => by
    have hnd' := List.nodup_cons.mp hnd
    refine ⟨?_, NumSel.AllLe.congr (NumSel.allLe_updAll r us hnd'.2) fun p hp => ?_⟩
    · show u ⊑ gval (upd _ n.root _ n.root)
      rw [PairComplete.upd_self]; exact PairComplete.le_totN u
    · exact PairComplete.upd_agree hnd'.1 _ _ p hp

theorem NumSel.le_holes {r : List Nat → GTerm} : ∀ (ns : NumSel) {Γ : Ctx}
    (us : Sel.PEnv (NumSel.sel ns)) {ρ : Env Γ} {τ : TEnv Γ}, NumSel.AllLe ns us r →
    Env.Le ρ (envOf (val r) τ) →
    Env.Le (Sel.extend (NumSel.sel ns) us ρ) (envOf (val r) (NumSel.holes ns τ))
  | [], _, _, _, _, _, h => h
  | _ :: ns, _, (_, us), _, _, ⟨hu, hs⟩, h => NumSel.le_holes ns us hs (Env.Le.cons hu h)

/-! ### Coverage at several inputs (A2, S9) -/

/-- **A2, coverage for the search**, at several inputs, with the solver's progress asked only
along a leaf whose log is non-empty (S9: the open completeness half `hc` is used apart from the
schedule step `hP`). -/
theorem graphCovers_of_cmpAtN_run {S : TypingCtx} {ns : NumSel}
    {Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat} {sch : KicsLean.ISchedule}
    (hR : ResourceProgress sch) (P : KicsLean.Refining N.L)
    (hc : CmpF S (NumSel.roots ns) (NumSel.holes ns .nil) Q fun n => (P.run n Supply.root).toRef)
    (hS : NatOnly S) (hp : ∀ p ∈ NumSel.roots ns, S p = some (.data .nat))
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KicsLean.KeyCons (β := N) σ (P.run n Supply.root))
    (hL : ∀ n, KicsLean.LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, KicsLean.BBranching S (P.run n Supply.root) A)
    (hP : ∀ n σ d br t, KicsLean.JDerivation S (P.run n Supply.root) σ d br t →
      br.log.isEmpty = false → LeafProgress sch) :
    GraphCovers (Dom S (ifaceN ns)) (queryN ns Q) (LateRep S sch P.run scalarView) := by
  rintro ρ ⟨σ₀, ⟨hadm, hcan⟩, hag₀⟩ v ⟨hv, hd⟩
  let r : List Nat → GTerm := fun c => if c ∈ NumSel.roots ns then ρ (.prog c) else gn 0
  have hr : RootsOK S r := by
    intro c s hc'
    refine ⟨hS c s hc', ?_⟩
    by_cases hm : c ∈ NumSel.roots ns
    · obtain ⟨m, hm'⟩ := numeral_of_admissible (hp c hm) hadm
      refine ⟨m, ?_⟩
      show (if c ∈ NumSel.roots ns then ρ (.prog c) else gn 0) = gn m
      rw [if_pos hm, hag₀ _ (mem_ifaceN hm), hm']
    · exact ⟨0, by show (if c ∈ NumSel.roots ns then ρ (.prog c) else gn 0) = gn 0; rw [if_neg hm]⟩
  have hτ : SuppEnv (NumSel.roots ns) (NumSel.holes ns .nil) :=
    NumSel.suppEnv_holes ns (fun _ h => h) trivial
  have hle : Env.Le (envOf ρ (NumSel.holes ns .nil)) (envOf (val r) (NumSel.holes ns .nil)) := by
    have heq := NumSel.envOf_holes_congr (σ := ρ) (τ := val r) ns .nil (fun p hp => by
      show ρ (.prog p) = if p ∈ NumSel.roots ns then ρ (.prog p) else gn 0
      rw [if_pos hp]) rfl
    rw [heq]
    exact fun _ _ => Le.refl _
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
    (KicsLean.LegalS.refsLegal (hL n)) (AtomPaired.coherent_val r') (PairComplete.wellTyped_val hr')
    hs'
  have hw : scalarView (val r') (N.L.ofVal b) = some (Val.ofNat b) := by
    show some _ = some _; rw [PairRoute.enc_ofVal]
  refine ⟨val r', ⟨⟨AtomPaired.coherent_val r', PairComplete.wellTyped_val hr'⟩, canonOn_val _ r'⟩,
    ?_, fun slice => ⟨?_, ?_⟩⟩
  · -- Agreement on the public subtrees: `ρ` is canonical there, and `r'` keeps the public roots.
    intro i hi
    have hm : PairComplete.rootOf i ∈ NumSel.roots ns := by
      rw [← rootOf_eq]; exact hi
    rw [hag₀ i hi, hcan i hi]
    apply PairComplete.val_agree
    show σ₀ (.prog _) = r' _
    rw [← hag' _ hm]
    show σ₀ (.prog _) = if _ ∈ NumSel.roots ns then ρ (.prog _) else gn 0
    rw [if_pos hm, hag₀ _ (mem_ifaceN hm)]
  · obtain ⟨J, hJ⟩ := run_witnessed_path S sch hR slice P (fun m _ => hA m) hD
      (hP n (val r') d br t hD)
    refine ⟨J, fun j hj => ?_⟩
    obtain ⟨k, hk, hH⟩ := hJ j hj
    exact ⟨_, hk, ⟨k, rfl⟩, hH, _, hI, hw⟩
  · obtain ⟨J, hJ⟩ := run_stream_stop_path S sch hR slice P hG ht (fun m _ => hA m) hD
      (hP n (val r') d br t hD)
    refine ⟨J, fun k hk => ?_⟩
    rcases hJ k hk with ⟨j, m', hj, hjk, hm'⟩ | ⟨hx, hc'⟩
    · exact .inl ⟨j, _, hj, hjk, hm', ⟨m', rfl⟩, hD.1.holds_end, _, hI, hw⟩
    · obtain ⟨c, hc'', hH, hI', m', hl⟩ := hc' _ hI
      exact .inr ⟨hx, c, hc'', ⟨m', hl⟩, hH, _, hI', hw⟩

/-- **A2, coverage**, at a schedule with both facts. -/
theorem graphCovers_of_cmpAtN {S : TypingCtx} {ns : NumSel}
    {Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat} {sch : KicsLean.ISchedule}
    (hR : ResourceProgress sch) (hP : LeafProgress sch) (P : KicsLean.Refining N.L)
    (hc : CmpF S (NumSel.roots ns) (NumSel.holes ns .nil) Q fun n => (P.run n Supply.root).toRef)
    (hS : NatOnly S) (hp : ∀ p ∈ NumSel.roots ns, S p = some (.data .nat))
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KicsLean.KeyCons (β := N) σ (P.run n Supply.root))
    (hL : ∀ n, KicsLean.LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, KicsLean.BBranching S (P.run n Supply.root) A) :
    GraphCovers (Dom S (ifaceN ns)) (queryN ns Q) (LateRep S sch P.run scalarView) :=
  graphCovers_of_cmpAtN_run hR P hc hS hp hG ht hK hL hA fun _ _ _ _ _ _ _ => hP

/-- **A5, S9: coverage with no solver premise** for a program without atoms at every fuel: every
successful path has an empty log, so the schedule's progress of its solver is never asked. -/
theorem graphCovers_of_cmpAtN_noAtom {S : TypingCtx} {ns : NumSel}
    {Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat} {sch : KicsLean.ISchedule}
    (hR : ResourceProgress sch) (P : KicsLean.Refining N.L)
    (hN : ∀ n, BranchTerm.NoAtom (P.run n Supply.root))
    (hc : CmpF S (NumSel.roots ns) (NumSel.holes ns .nil) Q fun n => (P.run n Supply.root).toRef)
    (hS : NatOnly S) (hp : ∀ p ∈ NumSel.roots ns, S p = some (.data .nat))
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KicsLean.KeyCons (β := N) σ (P.run n Supply.root))
    (hL : ∀ n, KicsLean.LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, KicsLean.BBranching S (P.run n Supply.root) A) :
    GraphCovers (Dom S (ifaceN ns)) (queryN ns Q) (LateRep S sch P.run scalarView) :=
  graphCovers_of_cmpAtN_run hR P hc hS hp hG ht hK hL hA fun n _ _ _ _ hD he =>
    absurd ((JDerivation.log_noAtom S (hN n) hD).symm.trans he) Bool.noConfusion

/-! ### The closed halves and claims from the open ones (A7, A9 at several inputs) -/

/-- **The closed soundness half from the open one.** -/
theorem snd_of_openN {e : Tm [] .nat} {ns : NumSel} {Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat}
    (ho : OpenAt (NumSel.sel ns) e Q) {T : Nat → KicsLean.N.L}
    (h : ∀ n σ, Coherent σ → Snd σ (envOf σ (NumSel.holes ns .nil)) Q (T n)) :
    ∀ n σ, Coherent σ → Snd σ .nil e (T n) := by
  intro n σ hσ
  have h' := h n σ hσ
  unfold Snd at h' ⊢
  rw [NumSel.envOf_holes] at h'
  exact ho.derives_iff.mpr ⟨_, h'⟩

/-- **The closed completeness half from the open one**: each public value, which the closed
derivation may leave approximate, is completed by `totN` at its own root; the roots must be
distinct and typed as numbers. -/
theorem cmpF_of_openN {S : TypingCtx} {e : Tm [] .nat} {ns : NumSel}
    {Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat} (ho : OpenAt (NumSel.sel ns) e Q)
    (hnd : (NumSel.roots ns).Nodup) (hp : ∀ p ∈ NumSel.roots ns, S p = some (.data .nat))
    {T : Nat → KicsLean.N.L} (h : CmpF S (NumSel.roots ns) (NumSel.holes ns .nil) Q T) :
    CmpF S [] .nil e T := by
  intro _ r ρ v hr _ hd
  cases ρ
  obtain ⟨us, hu⟩ := ho.derives_iff.mp hd
  have hle := NumSel.le_holes (r := NumSel.updAll r ns us) ns us (ρ := .nil) (τ := .nil)
    (NumSel.allLe_updAll r us hnd) (fun _ x => nomatch x)
  obtain ⟨n, r', hr', -, hv⟩ := h (NumSel.suppEnv_holes ns (fun _ h => h) trivial)
    (NumSel.updAll r ns us) _ v (NumSel.rootsOK_updAll hr us hp) hle hu
  exact ⟨n, r', hr', (show AgreeOn [] r r' from fun _ hq => by cases hq), hv⟩

/-- **Y2 at several inputs**: the closed relation of the graph over the domain is the query's
observations. -/
theorem closed_iff_obs_openN {S : TypingCtx} {e : Tm [] .nat} {ns : NumSel}
    {Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat} (ho : OpenAt (NumSel.sel ns) e Q) (hS : NatOnly S)
    (hnd : (NumSel.roots ns).Nodup) (hp : ∀ p ∈ NumSel.roots ns, S p = some (.data .nat))
    (v : Val .nat) : closed (Dom S (ifaceN ns)) (queryN ns Q) v ↔ Obs e v := by
  constructor
  · rintro ⟨ρ, -, hv, hd⟩
    rw [NumSel.envOf_holes] at hd
    exact ⟨hv, ho.derives_iff.mpr ⟨_, hd⟩⟩
  · rintro ⟨hv, hd⟩
    obtain ⟨us, hu⟩ := ho.derives_iff.mp hd
    let r := NumSel.updAll (fun _ => gn 0) ns us
    have hr : RootsOK S r := NumSel.rootsOK_updAll (PairComplete.rootsOK_zero hS) us hp
    refine ⟨val r, ⟨⟨AtomPaired.coherent_val r, PairComplete.wellTyped_val hr⟩, canonOn_val _ r⟩,
      hv, hu.env_mono ?_⟩
    exact NumSel.le_holes ns us (NumSel.allLe_updAll _ us hnd) (fun _ x => nomatch x)

/-- **Y2, soundness, at several inputs.** -/
theorem sourceSound_of_graphSound_openN {S : TypingCtx} {e : Tm [] .nat} {ns : NumSel}
    {Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat} (ho : OpenAt (NumSel.sel ns) e Q)
    {P : Program N.L} (h : GraphSound (queryN ns Q) (CandRep S P scalarView)) :
    SourceSound S e scalarView P := by
  intro slice sch j c hc σ b v hH hI hv
  obtain ⟨ht, hd⟩ := h σ σ v (Interface.Agree.refl _ σ) ⟨slice, sch, j, c, b, hc, hH, hI, hv⟩
  rw [NumSel.envOf_holes] at hd
  exact ⟨ht, ho.derives_iff.mpr ⟨_, hd⟩⟩

/-- **Y2, coverage, at several inputs.** -/
theorem covered_of_graphCovers_openN {S : TypingCtx} {e : Tm [] .nat} {ns : NumSel}
    {Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat} (ho : OpenAt (NumSel.sel ns) e Q)
    {sch : KicsLean.ISchedule} {P : Program N.L} (hS : NatOnly S)
    (hnd : (NumSel.roots ns).Nodup) (hp : ∀ p ∈ NumSel.roots ns, S p = some (.data .nat))
    (h : GraphCovers (Dom S (ifaceN ns)) (queryN ns Q) (LateRep S sch P scalarView)) :
    Covered S sch e scalarView P := by
  intro v hv
  obtain ⟨σ, -, hr⟩ := KicsLean.Graph.GraphCovers.closed h
    ((closed_iff_obs_openN ho hS hnd hp v).mpr hv)
  exact hr.coversObs

/-! ### The user's statements over input numerals (A2, S5) -/

/-- The input numerals of a number selection, in source order. -/
def NumSel.Nats : NumSel → Type
  | [] => Unit
  | _ :: ns => Nat × NumSel.Nats ns

/-- The public environment of input numerals. -/
def NumSel.vals : (ns : NumSel) → NumSel.Nats ns → Sel.PEnv (NumSel.sel ns)
  | [], _ => ()
  | _ :: ns, (x, xs) => (Val.ofNat x, NumSel.vals ns xs)

/-- Each public root of `σ` decodes to its input numeral. -/
def NumSel.DecodesTo : (ns : NumSel) → Valuation → NumSel.Nats ns → Prop
  | [], _, _ => True
  | n :: ns, σ, (x, xs) => gval (σ (.prog n.root)) = Val.ofNat x ∧ NumSel.DecodesTo ns σ xs

/-- Each public root of `σ` is its input numeral. -/
def NumSel.RootsAre : (ns : NumSel) → Valuation → NumSel.Nats ns → Prop
  | [], _, _ => True
  | n :: ns, σ, (x, xs) => σ (.prog n.root) = gn x ∧ NumSel.RootsAre ns σ xs

/-- `r` with each public root set to its input numeral. -/
def NumSel.setNats (r : List Nat → GTerm) : (ns : NumSel) → NumSel.Nats ns → List Nat → GTerm
  | [], _ => r
  | n :: ns, (x, xs) => upd (NumSel.setNats r ns xs) n.root (gn x)

theorem NumSel.decode_eq : ∀ {ns : NumSel} {σ : Valuation} {xs : NumSel.Nats ns},
    NumSel.DecodesTo ns σ xs → NumSel.decode ns σ = NumSel.vals ns xs
  | [], _, _, _ => rfl
  | _ :: _, _, (_, _), ⟨h, hs⟩ => by
    show (_, _) = (_, _)
    rw [NumSel.decode_eq hs]
    exact congrArg (·, _) h

theorem NumSel.decodesTo_of_rootsAre : ∀ {ns : NumSel} {σ : Valuation} {xs : NumSel.Nats ns},
    NumSel.RootsAre ns σ xs → NumSel.DecodesTo ns σ xs
  | [], _, _, _ => trivial
  | _ :: _, _, (x, _), ⟨h, hs⟩ =>
    ⟨by rw [h]; exact gval_numeral x, NumSel.decodesTo_of_rootsAre hs⟩

theorem NumSel.RootsAre.congr {σ τ : Valuation} : ∀ {ns : NumSel} {xs : NumSel.Nats ns},
    NumSel.RootsAre ns σ xs → (∀ p ∈ NumSel.roots ns, σ (.prog p) = τ (.prog p)) →
      NumSel.RootsAre ns τ xs
  | [], _, _, _ => trivial
  | n :: _, (_, _), ⟨h, hs⟩, hr =>
    ⟨(hr n.root (List.mem_cons_self ..)).symm.trans h,
      NumSel.RootsAre.congr hs fun p hp => hr p (List.mem_cons_of_mem _ hp)⟩

theorem NumSel.rootsOK_setNats {S : TypingCtx} {r : List Nat → GTerm} (hr : RootsOK S r) :
    ∀ {ns : NumSel} (xs : NumSel.Nats ns), (∀ p ∈ NumSel.roots ns, S p = some (.data .nat)) →
      RootsOK S (NumSel.setNats r ns xs)
  | [], _, _ => hr
  | n :: _, (_, xs), hp =>
    (NumSel.rootsOK_setNats hr xs (fun p hq => hp p (List.mem_cons_of_mem _ hq))).upd_data
      (hp n.root (List.mem_cons_self ..)) _

theorem NumSel.rootsAre_setNats (r : List Nat → GTerm) : ∀ {ns : NumSel} (xs : NumSel.Nats ns),
    (NumSel.roots ns).Nodup → NumSel.RootsAre ns (val (NumSel.setNats r ns xs)) xs
  | [], _, _ => trivial
  | n :: _, (_, xs), hnd => by
    have hnd' := List.nodup_cons.mp hnd
    refine ⟨PairComplete.upd_self _ _ _, NumSel.RootsAre.congr
      (NumSel.rootsAre_setNats r xs hnd'.2) fun p hp => ?_⟩
    exact PairComplete.upd_agree hnd'.1 _ _ p hp

section UserN

variable {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [TermTyping α β] [KicsLean.BranchTerm α β]

/-- **A2, the user's soundness at several inputs**: every value a candidate represents at a
valuation whose public roots decode to the input numerals `xs` is in the user's graph there. -/
theorem soundAtN {S : TypingCtx} {ns : NumSel} {Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat}
    {P : Program α} {view : Valuation → β → Option (Val .nat)}
    (h : GraphSound (queryN ns Q) (CandRep S P view)) {xs : NumSel.Nats ns} {σ : Valuation}
    {v : Val .nat} (hx : NumSel.DecodesTo ns σ xs) (hr : CandRep S P view σ v) :
    selGraph (NumSel.sel ns) Q (NumSel.vals ns xs) v := by
  rw [← NumSel.decode_eq hx, ← srcGraphN_iff]
  exact h σ σ v (Interface.Agree.refl _ σ) hr

/-- **A2, the user's coverage at several inputs**: every value of the user's graph at the input
numerals `xs` is represented late (`LateRep`, kept whole) at a valuation of the domain whose public
roots are those numerals. -/
theorem coversAtN {S : TypingCtx} {ns : NumSel} {Q : Tm (Sel.ctx (NumSel.sel ns) []) .nat}
    {sch : KicsLean.ISchedule} {P : Program α} {view : Valuation → β → Option (Val .nat)}
    (hS : NatOnly S) (hnd : (NumSel.roots ns).Nodup)
    (hp : ∀ p ∈ NumSel.roots ns, S p = some (.data .nat))
    (h : GraphCovers (Dom S (ifaceN ns)) (queryN ns Q) (LateRep S sch P view))
    (xs : NumSel.Nats ns) {v : Val .nat} (hg : selGraph (NumSel.sel ns) Q (NumSel.vals ns xs) v) :
    ∃ σ, Dom S (ifaceN ns) σ ∧ NumSel.RootsAre ns σ xs ∧ LateRep S sch P view σ v := by
  let r := NumSel.setNats (fun _ => gn 0) ns xs
  have hr : RootsOK S r := NumSel.rootsOK_setNats (PairComplete.rootsOK_zero hS) xs hp
  have hD : Dom S (ifaceN ns) (val r) :=
    ⟨⟨AtomPaired.coherent_val r, PairComplete.wellTyped_val hr⟩, canonOn_val _ r⟩
  have hR := NumSel.rootsAre_setNats (fun _ => gn 0) xs hnd
  have hgr : srcGraphN ns Q (val r) v := by
    rw [srcGraphN_iff, NumSel.decode_eq (NumSel.decodesTo_of_rootsAre hR)]
    exact hg
  obtain ⟨σ, hA, hag, hrep⟩ := h _ ⟨_, hD, Interface.Agree.refl _ _⟩ v hgr
  exact ⟨σ, hA, hR.congr fun p hp => hag _ (mem_ifaceN hp), hrep⟩

end UserN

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
theorem snd_of_open {k : Nat} {e : Tm [] .nat} {Q : Tm [.nat] .nat} (ho : OpenAt [⟨k, .nat⟩] e Q)
    {p : List Nat} {T : Nat → KicsLean.N.L}
    (h : ∀ n σ, Coherent σ → Snd σ (.cons (pval σ (.hole (.prog p))) .nil) Q (T n)) :
    ∀ n σ, Coherent σ → Snd σ .nil e (T n) :=
  snd_of_openN (ns := [⟨k, p, ""⟩]) ho h

/-- **The closed completeness half from the open one** (A7, A9). -/
theorem cmpF_of_open {S : TypingCtx} {k : Nat} {e : Tm [] .nat} {Q : Tm [.nat] .nat}
    (ho : OpenAt [⟨k, .nat⟩] e Q) {p : List Nat} {T : Nat → KicsLean.N.L} (hR : Realizes S p)
    (h : CmpF S [p] (.cons (.hole (.prog p)) .nil) Q T) : CmpF S [] .nil e T := by
  intro _ r ρ v hr _ hd
  cases ρ
  obtain ⟨⟨u, ⟨⟩⟩, hu⟩ := ho.derives_iff.mp hd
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
theorem closed_iff_obs_open {S : TypingCtx} {k : Nat} {e : Tm [] .nat} {Q : Tm [.nat] .nat}
    (ho : OpenAt [⟨k, .nat⟩] e Q) {p : List Nat} (hS : NatOnly S) (hp : S p = some (.data .nat))
    (v : Val .nat) : closed (Dom S (iface p)) (query Q p) v ↔ Obs e v :=
  (closed_iff_obs hS hp v).trans (ho.obs_iff v).symm

/-- **Y2, soundness, for an open query**: graph soundness gives source soundness of the query. -/
theorem sourceSound_of_graphSound_open {S : TypingCtx} {k : Nat} {e : Tm [] .nat}
    {Q : Tm [.nat] .nat} (ho : OpenAt [⟨k, .nat⟩] e Q) {p : List Nat} {P : Program N.L}
    (h : GraphSound (query Q p) (CandRep S P scalarView)) : SourceSound S e scalarView P := by
  intro slice sch j c hc σ b v hH hI hv
  exact (ho.obs_iff v).mpr (sourceSound_of_graphSound h slice sch j c hc σ b v hH hI hv)

/-- **Y2, coverage, for an open query**: graph coverage gives coverage of the query. -/
theorem covered_of_graphCovers_open {S : TypingCtx} {k : Nat} {e : Tm [] .nat}
    {Q : Tm [.nat] .nat} (ho : OpenAt [⟨k, .nat⟩] e Q) {p : List Nat} {sch : KicsLean.ISchedule} {P : Program N.L}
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

-- Step G3 (doc/TASK-G3.md, acceptance criterion 1).
/-- info: 'Cleap.Bridge.Graph.OpenAt.fixed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenAt.fixed_iff
/-- info: 'Cleap.Bridge.Graph.OpenAt.unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms OpenAt.unique
/-- info: 'Cleap.Bridge.Graph.OpenAt.derives_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpenAt.derives_iff
/-- info: 'Cleap.Bridge.Graph.Fixed.rename_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fixed.rename_iff
/-- info: 'Cleap.Bridge.Graph.Fixed.exch_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fixed.exch_iff
/-- info: 'Cleap.Bridge.Graph.Fixed.bump_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Fixed.bump_iff
/-- info: 'Cleap.Bridge.Graph.selGraph_iff_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms selGraph_iff_fixed
/-- info: 'Cleap.Bridge.Graph.srcGraphN_invariant' does not depend on any axioms -/
#guard_msgs in #print axioms srcGraphN_invariant
/-- info: 'Cleap.Bridge.Graph.graphSound_of_sndAtN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms graphSound_of_sndAtN
/-- info: 'Cleap.Bridge.Graph.graphCovers_of_cmpAtN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms graphCovers_of_cmpAtN
/-- info: 'Cleap.Bridge.Graph.graphCovers_of_cmpAtN_noAtom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms graphCovers_of_cmpAtN_noAtom
/-- info: 'Cleap.Bridge.Graph.snd_of_openN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms snd_of_openN
/-- info: 'Cleap.Bridge.Graph.cmpF_of_openN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cmpF_of_openN
/-- info: 'Cleap.Bridge.Graph.closed_iff_obs_openN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms closed_iff_obs_openN
/-- info: 'Cleap.Bridge.Graph.sourceSound_of_graphSound_openN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sourceSound_of_graphSound_openN
/-- info: 'Cleap.Bridge.Graph.covered_of_graphCovers_openN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms covered_of_graphCovers_openN
/-- info: 'Cleap.Bridge.Graph.soundAtN' depends on axioms: [propext] -/
#guard_msgs in #print axioms soundAtN
/-- info: 'Cleap.Bridge.Graph.coversAtN' depends on axioms: [propext] -/
#guard_msgs in #print axioms coversAtN
/-- info: 'Cleap.Bridge.Graph.snd_of_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms snd_of_open
/-- info: 'Cleap.Bridge.Graph.cmpF_of_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cmpF_of_open

end Cleap.Bridge.Graph
