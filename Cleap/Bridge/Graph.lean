import KicsLean.Graph
import Cleap.Bridge.PairRouteAt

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
projected. The witnessed candidate of the first late round of fee slice 0 is that answer. -/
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
