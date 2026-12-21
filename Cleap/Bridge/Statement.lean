import Cleap.Bridge.Faithful
import Cleap.Source.Semantics
import KicsLean.Answers
import KicsLean.StoreBuilt
import KicsLean.SolverProgress
import KicsLean.AtomGuard
import KicsLean.IntervalCloser
import Cleap.Category
library_module bridge

/-!
# Cleap.Bridge.Statement: the statement of the capability `source` (steps E1 and S3)

doc/TASK-E1.md, E1.0; doc/TASK-S3.md, G1 and G3. `SourceLevel S e enc P` says that the source
term `e` observes exactly the encoded answers of the program `P` under the typing context `S`:
its answers over coherent valuations well-typed in `S` (S2's V3; step N2, doc/REVIEW-63-79.md §1).
`SourceLevelRaw e enc P` is the same over all coherent valuations (`KicsLean.answersRaw`); the
two agree when `P` is typed by a context of numbers and Booleans (`SourceLevel.of_raw`).

**What `source` certifies (G1).** Registration (`Cleap.Meta.statementOf`) fixes every argument:
`S` is `q.ctx`, the generated typing context of `q` (step N1), `e` is `source% q`, the term the
reader extracts from `q`'s declaration, and `enc` is `Faithful.enc` of the registered encoding
of `q`'s result type. A theorem about another term or
another encoding registers only as `paired` (with a supplied specification), and
`#logic_capabilities` prints the term and the encoding.

**The explicit route (G3).** A hand-proved equivalence `∀ v, Obs e v ↔ Obs (source% q) v`
turns a pairing with `e` and the registered encoding into the fixed statement
(`SourceLevel.of_obs_iff`); the result then registers as `source`.

This module imports only the source layer and the runtime's meaning (`KicsLean.Answers`), so
both the bit-valued queries of `Cleap.Bridge.Target` and the open queries of the tests can use
it.
-/

namespace Cleap.Bridge

open Cleap.Source (Obs Val Ty Tm)

/-- **Capability `source`** (step N2). `e` observes exactly the encoded answers of `P` under
the typing context `S`. -/
def SourceLevel {α β : Type} [KicsLean.Semantics α β] {a : Ty} (S : KicsLean.TypingCtx)
    (e : Tm [] a) (enc : β → Val a) (P : KicsLean.Program α) : Prop :=
  ∀ b, Obs e (enc b) ↔ KicsLean.answers S P b

/-- **The raw pairing.** `e` observes exactly the encoded answers of `P` over all coherent
valuations (the statement of `source` before step N2; the capability `paired`). -/
def SourceLevelRaw {α β : Type} [KicsLean.Semantics α β] {a : Ty} (e : Tm [] a)
    (enc : β → Val a) (P : KicsLean.Program α) : Prop :=
  ∀ b, Obs e (enc b) ↔ KicsLean.answersRaw P b

/-- **Capability `source`, joint** (step C3d; R5 of doc/TASK-B1.md). `e` observes exactly the
encoded answers of `P` under the joint meaning, where a theory atom is read by its truth, over
valuations well-typed in `S`. The statement of `source` for a query whose program can post an
atom. -/
def SourceLevelA {α β : Type} [KicsLean.JointSem α β] {a : Ty} (S : KicsLean.TypingCtx)
    (e : Tm [] a) (enc : β → Val a) (P : KicsLean.Program α) : Prop :=
  ∀ b, Obs e (enc b) ↔ KicsLean.answersA S P b

/-- **Q3, for the statement**: where the joint and binding meanings agree on every run, the
binding and joint statements are the same claim. -/
theorem SourceLevel.iff_joint {α β : Type} [KicsLean.Semantics α β] [KicsLean.JointSem α β]
    {a : Ty} {S : KicsLean.TypingCtx} {e : Tm [] a} {enc : β → Val a} {P : KicsLean.Program α}
    (h : ∀ n σ, KicsLean.JointSem.semA σ (P n KicsLean.Supply.root) =
      KicsLean.Semantics.sem σ (P n KicsLean.Supply.root)) :
    SourceLevel S e enc P ↔ SourceLevelA S e enc P :=
  ⟨fun hp b => (hp b).trans (KicsLean.answers_iff_answersA_of h),
   fun hp b => (hp b).trans (KicsLean.answers_iff_answersA_of h).symm⟩

/-- Two source terms with the same observations pair jointly with the same programs. -/
theorem SourceLevelA.of_obs_iff {α β : Type} [KicsLean.JointSem α β] {a : Ty}
    {S : KicsLean.TypingCtx} {e e' : Tm [] a} {enc : β → Val a} {P : KicsLean.Program α}
    (h : ∀ v, Obs e v ↔ Obs e' v) (hp : SourceLevelA S e enc P) : SourceLevelA S e' enc P :=
  fun b => (h (enc b)).symm.trans (hp b)

/-- A raw pairing gives the well-typed one when the two relations agree. -/
theorem SourceLevel.of_raw {α β : Type} [KicsLean.Semantics α β] {a : Ty} {S : KicsLean.TypingCtx}
    {e : Tm [] a} {enc : β → Val a} {P : KicsLean.Program α}
    (hS : ∀ b, KicsLean.answers S P b ↔ KicsLean.answersRaw P b) (h : SourceLevelRaw e enc P) :
    SourceLevel S e enc P :=
  fun b => (h b).trans (hS b).symm

/-- **G3, the explicit route.** Two source terms with the same observations pair with the same
programs. -/
theorem SourceLevel.of_obs_iff {α β : Type} [KicsLean.Semantics α β] {a : Ty}
    {S : KicsLean.TypingCtx} {e e' : Tm [] a} {enc : β → Val a} {P : KicsLean.Program α}
    (h : ∀ v, Obs e v ↔ Obs e' v) (hp : SourceLevel S e enc P) : SourceLevel S e' enc P :=
  fun b => (h (enc b)).symm.trans (hp b)

/-- G3 for the raw pairing. -/
theorem SourceLevelRaw.of_obs_iff {α β : Type} [KicsLean.Semantics α β] {a : Ty} {e e' : Tm [] a}
    {enc : β → Val a} {P : KicsLean.Program α} (h : ∀ v, Obs e v ↔ Obs e' v)
    (hp : SourceLevelRaw e enc P) : SourceLevelRaw e' enc P :=
  fun b => (h (enc b)).symm.trans (hp b)

/-- With a faithful encoding, `SourceLevel` determines every observation: a total source value
is an observation iff it encodes an answer. -/
theorem SourceLevel.obs_iff {α β : Type} [KicsLean.Semantics α β] {a : Ty} [inst : Faithful β a]
    {S : KicsLean.TypingCtx} {e : Tm [] a} {P : KicsLean.Program α}
    (h : SourceLevel S e Faithful.enc P) (v : Val a) :
    Obs e v ↔ ∃ b, Faithful.enc b = v ∧ KicsLean.answers S P b := by
  constructor
  · intro hv
    obtain ⟨b, rfl⟩ := inst.onto hv.1
    exact ⟨b, rfl, (h b).mp hv⟩
  · rintro ⟨b, rfl, hb⟩
    exact (h b).mpr hb

/-- `SourceLevel.obs_iff` for the raw pairing. -/
theorem SourceLevelRaw.obs_iff {α β : Type} [KicsLean.Semantics α β] {a : Ty}
    [inst : Faithful β a] {e : Tm [] a} {P : KicsLean.Program α}
    (h : SourceLevelRaw e Faithful.enc P) (v : Val a) :
    Obs e v ↔ ∃ b, Faithful.enc b = v ∧ KicsLean.answersRaw P b := by
  constructor
  · intro hv
    obtain ⟨b, rfl⟩ := inst.onto hv.1
    exact ⟨b, rfl, (h b).mp hv⟩
  · rintro ⟨b, rfl, hb⟩
    exact (h b).mpr hb

/-! ## Certification and coverage (step B3, D41)

doc/TASK-B3.md B3.1. A run makes two public claims, each a fixed statement about the program `P`
of a query under its typing context `S`.

* **Certification** (`Certified`, N1): every entry of the witness stream with a witnessed label,
  for **every** indexed schedule, every list of indices, either stopping mode and every fee slice,
  has one valuation under which its branch holds, its value has an instance that is the program's
  joint meaning at the entry's fuel, and that certifies the returned model on the log's columns.
  The conclusion of `KicsLean.searchIStages_cert`; its evidence is goodness and typing at every
  fuel (`Certified.of_good_typed`). No solver law is needed, so a solver without `Progress` keeps it.
* **Coverage** (`Covered`, `CoveredOn`, N2, N3): for every observation `v` of a specification
  `e` (all of them, or those of a named finite list), one valuation `σ` such that from some index on
  every round of the stated schedule has a witnessed candidate whose branch holds under `σ` and
  whose value has an instance `b` that `σ` reads as `v` (`view σ b = some v`); and, with stopping
  on, every run from that index on has such an entry in its stream or ended at an exhaustive
  snapshot that has such a candidate. The threshold depends on the observation. The schedule is a
  parameter; the registered default is `defaultSchedule`.
* **The view** reads an instance and a valuation as an observation of the specification. For a
  scalar query it is the registered encoding, `fun _ b => some (Faithful.enc b)` (`scalarView`);
  for an observation of several values it is supplied with the specification (N4), and reported.

The statements quantify over late stages. A finite table of rounds proves neither (W3).
-/

section Claims

open KicsLean

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β] [TermTyping α β]
  [BranchTerm α β]

/-- **Certification** (N1): one valuation for each witnessed stream entry, at every schedule. -/
def Certified (S : TypingCtx) (P : Program α) : Prop :=
  ∀ (slice : Nat) (sch : ISchedule) (stop : Bool) (js : List Nat) (j n : Nat) (c : Candidate α)
    (m : List Int), (j, n, c) ∈ (searchIStages S slice sch stop P js IRounds.start).witnesses →
    c.label = .witnessed m →
    ∃ (σ : Valuation) (v : β), c.answer.branch.Holds S σ ∧ Instance σ c.answer.value v ∧
      BranchTerm.semA σ (P n Supply.root) = .value v ∧ ModelCert σ c.answer.branch.log.cols m ∧
      (c.answer.branch.log.isEmpty = true → m = [])

/-- **The evidence of certification** (N1): goodness and typing at every fuel. -/
theorem Certified.of_good_typed {S : TypingCtx} {P : Program α}
    (hG : ∀ n, Simulates.Good [] (P n Supply.root)) (ht : ∀ n, TermTyping.Typed S (P n Supply.root)) :
    Certified S P :=
  fun slice sch stop js _ _ _ _ h hl => searchIStages_cert S slice sch stop P hG ht js h hl

/-- The registered default schedule (N2; D40, step K4.4): the reference schedule with the checked
interval closer (`KicsLean.Linear.intervalCloser`). Before step K4 it had no closer; that schedule
is kept as the named control `noCloserSchedule`. -/
def defaultSchedule : ISchedule := refSchedule Linear.intervalCloser

/-- **The named control** (step K4, L8): the reference schedule without a closer, the default
before step K4. Never exhaustive on K7 (`Cleap.Tests.K7Rounds`). -/
def noCloserSchedule : ISchedule := refSchedule fun _ => none

theorem defaultSchedule_eq : defaultSchedule = refSchedule Linear.intervalCloser := rfl

/-- A candidate that is witnessed, holds under `σ`, and has an instance that satisfies `gives`. -/
def CandCovers (S : TypingCtx) (σ : Valuation) (gives : β → Prop) (c : Candidate α) : Prop :=
  (∃ m, c.label = .witnessed m) ∧ c.answer.branch.Holds S σ ∧
    ∃ b, Instance σ c.answer.value b ∧ gives b

/-- Every round from some index on has a covering candidate. -/
def RoundsCover (S : TypingCtx) (slice : Nat) (sch : ISchedule) (P : Program α) (σ : Valuation)
    (gives : β → Prop) : Prop :=
  ∃ J, ∀ j, J ≤ j → ∃ c ∈ (roundI S slice sch P j).candidates, CandCovers S σ gives c

/-- With stopping on: every run of indices `0 … k` from some `k` on has a covering entry in its
stream at an index from the threshold on, or ended at an exhaustive snapshot with a covering
candidate. -/
def StopCovers (S : TypingCtx) (slice : Nat) (sch : ISchedule) (P : Program α) (σ : Valuation)
    (gives : β → Prop) : Prop :=
  ∃ J, ∀ k, J ≤ k →
    (∃ j c, J ≤ j ∧ j ≤ k ∧ (j, (sch.stage j).fuel, c) ∈
        (searchIStages S slice sch true P (List.range (k + 1)) IRounds.start).witnesses ∧
        CandCovers S σ gives c) ∨
      ((searchIStages S slice sch true P (List.range (k + 1)) IRounds.start).last.exhaustive = true ∧
        ∃ c ∈ (searchIStages S slice sch true P (List.range (k + 1)) IRounds.start).last.candidates,
          CandCovers S σ gives c)

/-- One observation `v` is covered: one valuation, every late round, and the stopping run. -/
def CoversObs {a : Ty} (S : TypingCtx) (sch : ISchedule) (P : Program α)
    (view : Valuation → β → Option (Val a)) (v : Val a) : Prop :=
  ∀ slice, ∃ σ, RoundsCover S slice sch P σ (fun b => view σ b = some v) ∧
    StopCovers S slice sch P σ (fun b => view σ b = some v)

/-- **Coverage for all observations** (N2, N3): a universally quantified statement. -/
def Covered {a : Ty} (S : TypingCtx) (sch : ISchedule) (e : Tm [] a)
    (view : Valuation → β → Option (Val a)) (P : Program α) : Prop :=
  ∀ v, Obs e v → CoversObs S sch P view v

/-- **Coverage for a named finite list of observations** (N3). Not a table of rounds: each listed
observation is covered at every late stage. -/
def CoveredOn {a : Ty} (S : TypingCtx) (sch : ISchedule) (e : Tm [] a)
    (view : Valuation → β → Option (Val a)) (P : Program α) (L : List (Val a)) : Prop :=
  ∀ v ∈ L, Obs e v → CoversObs S sch P view v

/-- The view of a scalar query (N4): the registered encoding of the instance. -/
def scalarView {a : Ty} [Faithful β a] : Valuation → β → Option (Val a) :=
  fun _ b => some (Faithful.enc b)

theorem Covered.on {a : Ty} {S : TypingCtx} {sch : ISchedule} {e : Tm [] a}
    {view : Valuation → β → Option (Val a)} {P : Program α} (h : Covered S sch e view P)
    (L : List (Val a)) : CoveredOn S sch e view P L :=
  fun v _ hv => h v hv

/-- **Coverage of named positives** (step B4, Z4): the list with a proof that each entry is an
observation, and each entry covered. Beside `CoveredOn`, which promises nothing for an entry that
isn't an observation (an impossible entry and the empty list pass it). -/
def CoveredNamed {a : Ty} (S : TypingCtx) (sch : ISchedule) (e : Tm [] a)
    (view : Valuation → β → Option (Val a)) (P : Program α) (L : List (Val a)) : Prop :=
  (∀ v ∈ L, Obs e v) ∧ ∀ v ∈ L, CoversObs S sch P view v

/-- Named positives give the bare named form. -/
theorem CoveredNamed.on {a : Ty} {S : TypingCtx} {sch : ISchedule} {e : Tm [] a}
    {view : Valuation → β → Option (Val a)} {P : Program α} {L : List (Val a)}
    (h : CoveredNamed S sch e view P L) : CoveredOn S sch e view P L :=
  fun v hv _ => h.2 v hv

/-- Coverage of every observation gives named positives for any list of observations. -/
theorem Covered.named {a : Ty} {S : TypingCtx} {sch : ISchedule} {e : Tm [] a}
    {view : Valuation → β → Option (Val a)} {P : Program α} (h : Covered S sch e view P)
    {L : List (Val a)} (hL : ∀ v ∈ L, Obs e v) : CoveredNamed S sch e view P L :=
  ⟨hL, fun v hv => h v (hL v hv)⟩

/-- **The combined claim** (N6; step B4, Z5), derived and never registered: what certification and
coverage give together for one observation. Coverage whole (every fee slice, rounds and stopping,
under one valuation per slice), and every witness shown is certified. -/
theorem certified_covered {a : Ty} {S : TypingCtx} {sch : ISchedule} {e : Tm [] a}
    {view : Valuation → β → Option (Val a)} {P : Program α} (hc : Certified S P)
    (hv : Covered S sch e view P) {v : Val a} (ho : Obs e v) :
    CoversObs S sch P view v ∧ Certified S P :=
  ⟨hv v ho, hc⟩

/-- **The combined claim for a named list** (N6, N3; Z5): only for the listed observations, and
only for an entry shown to be an observation. -/
theorem certified_coveredOn {a : Ty} {S : TypingCtx} {sch : ISchedule} {e : Tm [] a}
    {view : Valuation → β → Option (Val a)} {P : Program α} {L : List (Val a)}
    (hc : Certified S P) (hv : CoveredOn S sch e view P L) {v : Val a} (hm : v ∈ L)
    (ho : Obs e v) : CoversObs S sch P view v ∧ Certified S P :=
  ⟨hv v hm ho, hc⟩

/-- **The combined claim for named positives** (Z4, Z5): every listed entry, with no premise. -/
theorem certified_coveredNamed {a : Ty} {S : TypingCtx} {sch : ISchedule} {e : Tm [] a}
    {view : Valuation → β → Option (Val a)} {P : Program α} {L : List (Val a)}
    (hc : Certified S P) (hv : CoveredNamed S sch e view P L) {v : Val a} (hm : v ∈ L) :
    Obs e v ∧ CoversObs S sch P view v ∧ Certified S P :=
  ⟨hv.1 v hm, hv.2 v hm, hc⟩

/-! ## Source soundness (step B4, Z1–Z3)

Certification bounds what a witness says about the program; coverage, what the program eventually
shows of the specification. Neither bounds what the target adds: a target that faithfully runs a
choice of 1 and 2 certifies both and covers a source that returns only 1. **Source soundness** is
the third, independent direction: every candidate of every round of every schedule, under every
valuation that satisfies its branch and every instance it represents, read by the view, is an
observation of the specification. It quantifies over all of them, not over the returned model. -/

/-- **Source soundness** (Z2): for every schedule, fee slice and index, every candidate, every
valuation under which its branch holds (coherent and well-typed in `S`, by `Branch.Holds`), and
every instance that the view reads as `v`: `Obs e v`. -/
def SourceSound {a : Ty} (S : TypingCtx) (e : Tm [] a) (view : Valuation → β → Option (Val a))
    (P : Program α) : Prop :=
  ∀ (slice : Nat) (sch : ISchedule) (j : Nat) (c : Candidate α),
    c ∈ (roundI S slice sch P j).candidates →
    ∀ (σ : Valuation) (b : β) (v : Val a), c.answer.branch.Holds S σ →
      Instance σ c.answer.value b → view σ b = some v → Obs e v

/-- **The evidence of source soundness** (Z2): goodness and typing at every fuel (soundness of the
search, `searchP_sound`), and the soundness direction of the bridge: every joint value of a run
under a coherent well-typed valuation, read by the view, is an observation. -/
theorem SourceSound.of_semA {a : Ty} {S : TypingCtx} {e : Tm [] a}
    {view : Valuation → β → Option (Val a)} {P : Program α}
    (hG : ∀ n, Simulates.Good [] (P n Supply.root)) (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (hs : ∀ n σ b v, Coherent σ → WellTypedValuation S σ →
      BranchTerm.semA σ (P n Supply.root) = .value b → view σ b = some v → Obs e v) :
    SourceSound S e view P := by
  intro slice sch j c hc σ b v hH hI hv
  exact hs _ σ b v hH.coherent hH.wellTyped (searchP_sound _ (hG _) (ht _) hc hH hI) hv

/-- **Source soundness of a scalar query from the joint pairing's soundness half** (Z2): every joint
answer encodes an observation. -/
theorem SourceSound.of_answersA [JointSem α β] [LawfulJoint α β] {a : Ty} [Faithful β a]
    {S : TypingCtx} {e : Tm [] a} {P : Program α}
    (hG : ∀ n, Simulates.Good [] (P n Supply.root)) (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (hs : ∀ b, answersA S P b → Obs e (Faithful.enc b)) : SourceSound S e scalarView P :=
  SourceSound.of_semA hG ht fun n σ b v hc hw h hv => by
    cases hv
    exact hs b ⟨n, σ, hc, hw, (LawfulJoint.semA_eq σ _).symm.trans h⟩

/-- `SourceLevelA`'s soundness half gives source soundness. -/
theorem SourceSound.of_sourceLevelA [JointSem α β] [LawfulJoint α β] {a : Ty} [Faithful β a]
    {S : TypingCtx} {e : Tm [] a} {P : Program α}
    (hG : ∀ n, Simulates.Good [] (P n Supply.root)) (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    (h : SourceLevelA S e Faithful.enc P) : SourceSound S e scalarView P :=
  SourceSound.of_answersA hG ht fun b hb => (h b).mpr hb

/-- **Correctness** (Z3): a fourth, derived claim, never the badge `certified and covered`. All three
directions for one query and one specification read by one view: what is shown is certified, what
is represented is in the source relation, and every source observation is eventually represented. -/
def Correct {a : Ty} (S : TypingCtx) (sch : ISchedule) (e : Tm [] a)
    (view : Valuation → β → Option (Val a)) (P : Program α) : Prop :=
  Certified S P ∧ SourceSound S e view P ∧ Covered S sch e view P

/-- **What correctness lets a client say**, in one statement (Z3): for every observation `v`,
coverage whole; and every candidate of every round of every schedule represents only observations. -/
theorem Correct.spec {a : Ty} {S : TypingCtx} {sch : ISchedule} {e : Tm [] a}
    {view : Valuation → β → Option (Val a)} {P : Program α} (h : Correct S sch e view P) :
    Certified S P ∧
    (∀ slice sch' j c, c ∈ (roundI S slice sch' P j).candidates → ∀ σ b v,
      c.answer.branch.Holds S σ → Instance σ c.answer.value b → view σ b = some v → Obs e v) ∧
    (∀ v, Obs e v → CoversObs S sch P view v) :=
  ⟨h.1, h.2.1, h.2.2⟩

/-! ## The laws of a supplied view (step B4, Z6, Z7; Fable's ruling)

A specification supplied for an observation of several values comes with a view that reads an
instance and a valuation as one of its observations. Its laws are stated semantically, about the
program, so that a view reading a spare root fails a theorem rather than a check of the lifter's
private allocation. `out` projects an observation of the supplied specification `eSup` on the
coordinate that is the query's own answer; `eRd` is the reader's term. -/

/-- **The laws of a supplied view.** -/
structure ViewLaws {a c : Ty} [Faithful β a] (S : TypingCtx) (P : Program α)
    (view : Valuation → β → Option (Val c)) (eSup : Tm [] c) (eRd : Tm [] a)
    (out : Val c → Val a) : Prop where
  /-- **Projection** (Z6): where the view returns a value, its output coordinate is the registered
  encoding of the actual instance. -/
  projection : ∀ σ b v, view σ b = some v → out v = Faithful.enc b
  /-- **Anchored** (Z7): every joint value of a run under a coherent well-typed valuation, read by
  the view, is an observation of the supplied specification. The other coordinates are so tied to
  what the program means: a spare root could supply arbitrary data. -/
  anchored : ∀ n σ b v, Coherent σ → WellTypedValuation S σ →
    BranchTerm.semA σ (P n Supply.root) = .value b → view σ b = some v → Obs eSup v
  /-- **Correspondence** (Z7): projecting the supplied observations gives the reader's. -/
  project : ∀ v, Obs eSup v → Obs eRd (out v)

/-- **The converse** (Z7), owed only by a lossless enrichment; a specification that restricts the
query (a total pair beside one whose field may fail) owes none. -/
def Lossless {a c : Ty} (eSup : Tm [] c) (eRd : Tm [] a) (out : Val c → Val a) : Prop :=
  ∀ w, Obs eRd w → ∃ v, Obs eSup v ∧ out v = w

/-- A supplied view's laws already contain the evidence of source soundness (Fable's finding). -/
theorem ViewLaws.sourceSound {a c : Ty} [Faithful β a] {S : TypingCtx} {P : Program α}
    {view : Valuation → β → Option (Val c)} {eSup : Tm [] c} {eRd : Tm [] a} {out : Val c → Val a}
    (h : ViewLaws S P view eSup eRd out) (hG : ∀ n, Simulates.Good [] (P n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P n Supply.root)) : SourceSound S eSup view P :=
  SourceSound.of_semA hG ht h.anchored

/-! ## When a view returns nothing (step B5, Y1–Y4)

`SourceSound` and `Correct.spec` speak of an instance **where the view returns a value**. A branch can
hold and have an instance while the view gives nothing, and `Certified` asks nothing of the view; so
`Correct` with a supplied view is correctness of the relation after the view (Y1). Two transfers
reach the reader's relation, each with its own evidence (Y3): coverage with the converse
(`Lossless`), soundness with **definedness** (Y2). A view undefined somewhere stays registrable: a client
may filter on purpose, and is then told that its claim is for this view. -/

/-- **Definedness** (Y2): for every fuel and every coherent, well-typed valuation with a successful
joint value, the view returns something. Stated on the program, as the view's laws are; transported
to candidates by soundness of the search (`ViewDefined.candidate`). -/
def ViewDefined {c : Ty} (S : TypingCtx) (P : Program α) (view : Valuation → β → Option (Val c)) :
    Prop :=
  ∀ n σ b, Coherent σ → WellTypedValuation S σ → BranchTerm.semA σ (P n Supply.root) = .value b →
    ∃ v, view σ b = some v

/-- **A view undefined at an example** (Y4): the instance `b` is a joint value of a run under a
coherent, well-typed valuation, and the view reads nothing of it. The record prints `b`. -/
def ViewPartialAt {c : Ty} (S : TypingCtx) (P : Program α) (view : Valuation → β → Option (Val c))
    (b : β) : Prop :=
  ∃ n σ, Coherent σ ∧ WellTypedValuation S σ ∧ BranchTerm.semA σ (P n Supply.root) = .value b ∧
    view σ b = none

/-- A view undefined at an example is not defined. -/
theorem ViewPartialAt.not_defined {c : Ty} {S : TypingCtx} {P : Program α}
    {view : Valuation → β → Option (Val c)} {b : β} (h : ViewPartialAt S P view b) :
    ¬ ViewDefined S P view := by
  intro hd
  obtain ⟨n, σ, hc, hw, hs, hn⟩ := h
  obtain ⟨v, hv⟩ := hd n σ b hc hw hs
  rw [hn] at hv
  cases hv

/-- **Y2, immediate for the scalar view.** -/
theorem ViewDefined.scalar {a : Ty} [Faithful β a] (S : TypingCtx) (P : Program α) :
    ViewDefined S P (scalarView (β := β) (a := a)) :=
  fun _ _ b _ _ _ => ⟨Faithful.enc b, rfl⟩

/-- **Definedness on candidates** (Y2): with goodness and typing, every instance of every candidate
of every round, under a valuation that satisfies its branch, has a reading. -/
theorem ViewDefined.candidate {c : Ty} {S : TypingCtx} {P : Program α}
    {view : Valuation → β → Option (Val c)} (h : ViewDefined S P view)
    (hG : ∀ n, Simulates.Good [] (P n Supply.root)) (ht : ∀ n, TermTyping.Typed S (P n Supply.root))
    {slice : Nat} {sch : ISchedule} {j : Nat} {cd : Candidate α}
    (hc : cd ∈ (roundI S slice sch P j).candidates) {σ : Valuation} {b : β}
    (hH : cd.answer.branch.Holds S σ) (hI : Instance σ cd.answer.value b) : ∃ v, view σ b = some v :=
  h _ σ b hH.coherent hH.wellTyped (searchP_sound _ (hG _) (ht _) hc hH hI)

omit [NonDet α] [Normalize α] [Simulates α β] [TermTyping α β] [BranchTerm α β] in
/-- What a covering candidate gives is monotone in `gives`. -/
theorem CandCovers.mono {S : TypingCtx} {σ : Valuation} {g g' : β → Prop} (hg : ∀ b, g b → g' b)
    {c : Candidate α} (h : CandCovers S σ g c) : CandCovers S σ g' c :=
  ⟨h.1, h.2.1, let ⟨b, hI, hb⟩ := h.2.2; ⟨b, hI, hg b hb⟩⟩

theorem RoundsCover.mono {S : TypingCtx} {slice : Nat} {sch : ISchedule} {P : Program α}
    {σ : Valuation} {g g' : β → Prop} (hg : ∀ b, g b → g' b) (h : RoundsCover S slice sch P σ g) :
    RoundsCover S slice sch P σ g' :=
  let ⟨J, hJ⟩ := h
  ⟨J, fun j hj => let ⟨c, hc, hv⟩ := hJ j hj; ⟨c, hc, hv.mono hg⟩⟩

theorem StopCovers.mono {S : TypingCtx} {slice : Nat} {sch : ISchedule} {P : Program α}
    {σ : Valuation} {g g' : β → Prop} (hg : ∀ b, g b → g' b) (h : StopCovers S slice sch P σ g) :
    StopCovers S slice sch P σ g' := by
  obtain ⟨J, hJ⟩ := h
  refine ⟨J, fun k hk => ?_⟩
  rcases hJ k hk with ⟨j, c, h1, h2, h3, h4⟩ | ⟨hx, c, hc, h4⟩
  · exact .inl ⟨j, c, h1, h2, h3, h4.mono hg⟩
  · exact .inr ⟨hx, c, hc, h4.mono hg⟩

/-- **H2, reader coverage** (Y3): from supplied coverage, the view's laws and the converse. Lift a
reader observation by `Lossless`, apply coverage, and project each witness back under the same
valuation (`projection`), in the rounds and in the stopping run. -/
theorem Covered.toReader {a c : Ty} [Faithful β a] {S : TypingCtx} {sch : ISchedule} {P : Program α}
    {view : Valuation → β → Option (Val c)} {eSup : Tm [] c} {eRd : Tm [] a} {out : Val c → Val a}
    (hv : Covered S sch eSup view P) (hl : ViewLaws S P view eSup eRd out)
    (hL : Lossless eSup eRd out) : Covered S sch eRd scalarView P := by
  intro w hw slice
  obtain ⟨v, hv', rfl⟩ := hL w hw
  obtain ⟨σ, hr, hs⟩ := hv v hv' slice
  have hg : ∀ b, view σ b = some v → scalarView σ b = some (out v) := fun b hb =>
    congrArg some (hl.projection σ b v hb).symm
  exact ⟨σ, hr.mono hg, hs.mono hg⟩

/-- **H3, reader soundness** (Y3): from supplied soundness, the view's laws and definedness, with
goodness and typing to carry definedness to candidates. Obtain the view's result, apply soundness,
then `project` and `projection`. -/
theorem SourceSound.toReader {a c : Ty} [Faithful β a] {S : TypingCtx} {P : Program α}
    {view : Valuation → β → Option (Val c)} {eSup : Tm [] c} {eRd : Tm [] a} {out : Val c → Val a}
    (hs : SourceSound S eSup view P) (hl : ViewLaws S P view eSup eRd out)
    (hd : ViewDefined S P view) (hG : ∀ n, Simulates.Good [] (P n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P n Supply.root)) : SourceSound S eRd scalarView P := by
  intro slice sch j cd hc σ b w hH hI hw
  obtain ⟨v, hv⟩ := hd.candidate hG ht hc hH hI
  have ho := hl.project v (hs slice sch j cd hc σ b v hH hI hv)
  cases hw
  rw [hl.projection σ b v hv] at ho
  exact ho

/-- **Assembly** (Y7): the three checked directions for one specification, one view and one
schedule give `Correct`. The one constructor that the record and `logic_correct%` apply. -/
theorem Correct.of_claims {a : Ty} {S : TypingCtx} {sch : ISchedule} {e : Tm [] a}
    {view : Valuation → β → Option (Val a)} {P : Program α} (hc : Certified S P)
    (hs : SourceSound S e view P) (hv : Covered S sch e view P) : Correct S sch e view P :=
  ⟨hc, hs, hv⟩

/-- **Correct for the reader's relation** (Y1, Y3): correctness for a supplied view, with both
transfers, is correctness of the reader's term under the registered encoding. -/
theorem Correct.toReader {a c : Ty} [Faithful β a] {S : TypingCtx} {sch : ISchedule}
    {P : Program α} {view : Valuation → β → Option (Val c)} {eSup : Tm [] c} {eRd : Tm [] a}
    {out : Val c → Val a} (h : Correct S sch eSup view P) (hl : ViewLaws S P view eSup eRd out)
    (hL : Lossless eSup eRd out) (hd : ViewDefined S P view)
    (hG : ∀ n, Simulates.Good [] (P n Supply.root)) (ht : ∀ n, TermTyping.Typed S (P n Supply.root)) :
    Correct S sch eRd scalarView P :=
  ⟨h.1, h.2.1.toReader hl hd hG ht, h.2.2.toReader hl hL⟩

/-! ### Three facts of a supplied specification (Y4)

Each is proved or unknown, and recorded apart. The absence of a converse is not a loss. -/

/-- **Specification inhabited**, by a constructive existential. -/
def SpecInhabited {c : Ty} (e : Tm [] c) : Prop := ∃ v, Obs e v

/-- **Specification inhabited**, by a checked positive list: non-empty, each entry an observation. -/
def SpecPositives {c : Ty} (e : Tm [] c) (L : List (Val c)) : Prop := L ≠ [] ∧ ∀ v ∈ L, Obs e v

/-- **Specification proved empty**: a proof that the query has no solution is worth having. -/
def SpecEmpty {c : Ty} (e : Tm [] c) : Prop := ∀ v, ¬ Obs e v

theorem SpecPositives.inhabited {c : Ty} {e : Tm [] c} {L : List (Val c)} (h : SpecPositives e L) :
    SpecInhabited e := by
  obtain ⟨hne, hL⟩ := h
  match L, hne with
  | v :: _, _ => exact ⟨v, hL v (List.mem_cons_self ..)⟩

theorem SpecEmpty.not_inhabited {c : Ty} {e : Tm [] c} (h : SpecEmpty e) : ¬ SpecInhabited e :=
  fun ⟨v, hv⟩ => h v hv

/-- **A strict loss at `w`** (Y4): a reader observation that no supplied observation projects to.
The record prints `w`. -/
def LossAt {a c : Ty} (eSup : Tm [] c) (eRd : Tm [] a) (out : Val c → Val a) (w : Val a) : Prop :=
  Obs eRd w ∧ ∀ v, Obs eSup v → out v ≠ w

theorem LossAt.not_lossless {a c : Ty} {eSup : Tm [] c} {eRd : Tm [] a} {out : Val c → Val a}
    {w : Val a} (h : LossAt eSup eRd out w) : ¬ Lossless eSup eRd out := fun hL =>
  let ⟨v, hv, he⟩ := hL w h.1
  h.2 v hv he

end Claims

section Discharge

open KicsLean

variable {α β : Type} [NonDet α] [Normalize α] [ApproxOrder α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] [LawfulBProbe α]

/-- **Coverage of one observation from a derivation** (the route of S4, for the reference
schedule with any closer): goodness, typing, a branching bound common to the later terms, and a
joint derivation at some fuel under `σ` whose value has an instance that `σ` reads as `v`. What a
generator must supply for each observation (step S5). -/
theorem coversObs_of_derivation {a : Ty} (S : TypingCtx) (closer : List Linear.Atom → Option Linear.Comb)
    (P : Refining α) (hG : ∀ n, Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root)) {view : Valuation → β → Option (Val a)}
    {v : Val a} {n : Nat} {σ : Valuation} {A d : Nat}
    (hA : ∀ m, n ≤ m → BBranching S (P.run m Supply.root) A) {br : Branch} {t : α}
    (hD : JDerivation S (P.run n Supply.root) σ d br t) {w : β} (hI : Instance σ t w)
    (hw : view σ w = some v) : CoversObs S (refSchedule closer) P.run view v := by
  intro slice
  refine ⟨σ, ?_, ?_⟩
  · obtain ⟨J, hJ⟩ := run_witnessed_any S closer slice P hA hD
    refine ⟨J, fun j hj => ?_⟩
    obtain ⟨m, hm, hH⟩ := hJ j hj
    exact ⟨_, hm, ⟨m, rfl⟩, hH, w, hI, hw⟩
  · obtain ⟨J, hJ⟩ := run_stream_stop_any S closer slice P hG ht hA hD
    refine ⟨J, fun k hk => ?_⟩
    rcases hJ k hk with ⟨j, m, hj, hjk, hm⟩ | ⟨hx, hc⟩
    · exact .inl ⟨j, _, hj, hjk, hm, ⟨m, rfl⟩, hD.1.holds_end, w, hI, hw⟩
    · obtain ⟨c, hc, hH, hI', m, hl⟩ := hc w hI
      exact .inr ⟨hx, c, hc, ⟨m, hl⟩, hH, w, hI', hw⟩

end Discharge

/-! ## Progress evidence for a stated schedule (W1)

A query may state another schedule than the default (`Cleap.Meta`'s `logic_schedule`). Coverage
needs the schedule's solver to make progress: `SchedProgress sch` says that every satisfiable list
of atoms gets a checked model at every late index. Certification needs nothing of the kind. -/

open KicsLean Linear in
/-- **Progress of an indexed schedule**: every satisfiable list of atoms gets a checked model at
every index from some index on, at that index's credit. -/
def SchedProgress (sch : KicsLean.ISchedule) : Prop :=
  ∀ Γ : List Atom, (∃ ρ, Models ρ Γ) →
    ∃ J, ∀ j, J ≤ j → ∃ m, (solve (sch.solver j) (sch.stage j).credit Γ).findSome? Leaf.modelOf = some m

/-! ## What `SchedProgress` doesn't see, and a sufficient condition per path (step B4, B4.6)

`SchedProgress` reads each stage's credit and solver and nothing else. Two starved schedules keep
it: the node allowance set to zero, and program fuel frozen at 0 (T3, T4). The sufficient condition
for deriving coverage is per path (Z11, D41): for a fixed path shape (its least fuel, branching
bound, depth), fee slice and satisfiable non-empty leaf store, from some stage the fuel and nodes
suffice and the solver finds a model at every fuel from the allowance that reaches that leaf. Every
demand is fixed before the stage is chosen. Using it as the hypothesis of a general run theorem is
a later step. -/

/-- The schedule with every node allowance set to zero (T3). -/
def ISchedule.noNodes (sch : KicsLean.ISchedule) : KicsLean.ISchedule :=
  ⟨fun j => { sch.stage j with nodes := 0 }, sch.solver⟩

/-- The schedule with program fuel frozen at 0 (T4). -/
def ISchedule.frozenFuel (sch : KicsLean.ISchedule) : KicsLean.ISchedule :=
  ⟨fun j => { sch.stage j with fuel := 0 }, sch.solver⟩

/-- **T3, first half**: `SchedProgress` does not change when the nodes go. -/
theorem SchedProgress.noNodes_iff (sch : KicsLean.ISchedule) :
    SchedProgress (ISchedule.noNodes sch) ↔ SchedProgress sch := Iff.rfl

/-- **T4, first half**: `SchedProgress` does not change when program fuel is frozen. -/
theorem SchedProgress.frozenFuel_iff (sch : KicsLean.ISchedule) :
    SchedProgress (ISchedule.frozenFuel sch) ↔ SchedProgress sch := Iff.rfl

section Starved

open KicsLean

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Simulates α β] [TermTyping α β]
  [BranchTerm α β]

/-- **T3, second half**: without nodes no round has a candidate, at any program, slice and index;
so nothing is covered, though `SchedProgress` is unchanged. -/
theorem roundI_noNodes (S : KicsLean.TypingCtx) (slice : Nat) (sch : KicsLean.ISchedule)
    (P : KicsLean.Program α) (j : Nat) :
    (KicsLean.roundI S slice (ISchedule.noNodes sch) P j).candidates = [] := rfl

/-- Under the schedule without nodes no observation is covered. -/
theorem not_coversObs_noNodes {a : Ty} (S : KicsLean.TypingCtx) (sch : KicsLean.ISchedule)
    (P : KicsLean.Program α) (view : KicsLean.Valuation → β → Option (Val a)) (v : Val a) :
    ¬ CoversObs S (ISchedule.noNodes sch) P view v := by
  intro h
  obtain ⟨_, ⟨J, hJ⟩, _⟩ := h 0
  obtain ⟨c, hc, _⟩ := hJ J (Nat.le_refl _)
  rw [roundI_noNodes] at hc
  cases hc

end Starved

/-- The allowance that reaches a leaf at depth `d` under branching bound `A` from the stage credit
`credit`, at most `d` charges of `slice` on the way (`delivery`: a lower bound only). -/
def leafAllowance (A d slice credit : Nat) : Nat := credit / A ^ d - d * slice

open KicsLean Linear in
/-- **Progress along a path** (Z11). -/
def PathProgress (sch : KicsLean.ISchedule) : Prop :=
  ∀ (n₀ A d slice : Nat) (Γ : List Atom), 0 < A → Γ ≠ [] → (∃ ρ, Models ρ Γ) →
    ∃ J, ∀ j, J ≤ j → n₀ ≤ (sch.stage j).fuel ∧ width A d ≤ (sch.stage j).nodes ∧
      ∀ f, leafAllowance A d slice (sch.stage j).credit ≤ f →
        ∃ m, (solve (sch.solver j) f Γ).findSome? Leaf.modelOf = some m

open KicsLean Linear in
/-- **T8, the reference schedule makes progress along every path**, with any closer: the ingredients
of `run_witnessed_any` (`schedule_threshold` for the stage, `refSolverC_staged` for the solver,
which succeeds at every fuel from `refFuel`). -/
theorem PathProgress.ref (closer : List Atom → Option Comb) :
    PathProgress (refSchedule closer) := by
  intro n₀ A d slice Γ hA _ ⟨ρ, hρ⟩
  obtain ⟨J, hJ⟩ := schedule_threshold A d slice n₀ Γ ρ
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨hn, hb, hr, hc⟩ := hJ j hj
  refine ⟨Nat.le_trans hn (Nat.le_of_lt (lt_two_pow_self' j)), hb, fun f hf => ?_⟩
  have hpos : 0 < A ^ d := Nat.pow_pos hA
  have h1 : refFuel j Γ + d * slice ≤ 2 ^ j / A ^ d := (Nat.le_div_iff_mul_le hpos).mpr hc
  have hcr : ((refSchedule closer).stage j).credit = 2 ^ j := rfl
  have h2 : refFuel j Γ ≤ f := by
    rw [hcr] at hf
    simp only [leafAllowance] at hf
    clear hJ hr hc
    omega
  exact refSolverC_staged closer hρ hr f h2

open KicsLean Linear in
/-- **T8, the schedule without nodes fails**: its nodes never reach the width of a path. -/
theorem PathProgress.not_noNodes (sch : KicsLean.ISchedule) :
    ¬ PathProgress (ISchedule.noNodes sch) := by
  intro h
  obtain ⟨J, hJ⟩ := h 0 1 0 0 [.le ⟨[], 0⟩] (by decide) (by simp) ⟨fun _ => 0, Models.singleton.mpr (by decide)⟩
  have := (hJ J (Nat.le_refl _)).2.1
  simp [ISchedule.noNodes, width] at this

open KicsLean Linear in
/-- **T8, the schedule with frozen fuel fails**: its fuel never reaches a path that needs fuel 1. -/
theorem PathProgress.not_frozenFuel (sch : KicsLean.ISchedule) :
    ¬ PathProgress (ISchedule.frozenFuel sch) := by
  intro h
  obtain ⟨J, hJ⟩ := h 1 1 0 0 [.le ⟨[], 0⟩] (by decide) (by simp) ⟨fun _ => 0, Models.singleton.mpr (by decide)⟩
  have := (hJ J (Nat.le_refl _)).1
  simp [ISchedule.frozenFuel] at this

/-- info: 'Cleap.Bridge.SourceLevel.iff_joint' does not depend on any axioms -/
#guard_msgs in #print axioms SourceLevel.iff_joint
/-- info: 'Cleap.Bridge.SourceLevelA.of_obs_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SourceLevelA.of_obs_iff
/-- info: 'Cleap.Bridge.Certified.of_good_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certified.of_good_typed
/-- info: 'Cleap.Bridge.coversObs_of_derivation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms coversObs_of_derivation

end Cleap.Bridge
