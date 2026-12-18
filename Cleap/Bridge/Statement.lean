import Cleap.Bridge.Faithful
import Cleap.Source.Semantics
import KicsLean.Answers
import KicsLean.StoreBuilt
import KicsLean.SolverProgress
import KicsLean.IntervalCloser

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

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [Agrees α β] [Completes α β]
  [TermTyping α β] [BranchTerm α β]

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
    (hG : ∀ n, Completes.Good (P n Supply.root)) (ht : ∀ n, TermTyping.Typed S (P n Supply.root)) :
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

/-- **The combined claim** (N6), derived and never registered: what certification and coverage
give together for one observation. Every late round shows a witness that covers it, and every
witness shown is certified. -/
theorem certified_covered {a : Ty} {S : TypingCtx} {sch : ISchedule} {e : Tm [] a}
    {view : Valuation → β → Option (Val a)} {P : Program α} (hc : Certified S P)
    (hv : Covered S sch e view P) {v : Val a} (ho : Obs e v) (slice : Nat) :
    (∃ σ, RoundsCover S slice sch P σ (fun b => view σ b = some v)) ∧ Certified S P :=
  let ⟨σ, h, _⟩ := hv v ho slice
  ⟨⟨σ, h⟩, hc⟩

/-- **The combined claim for a named list** (N6, N3): only for the listed observations. -/
theorem certified_coveredOn {a : Ty} {S : TypingCtx} {sch : ISchedule} {e : Tm [] a}
    {view : Valuation → β → Option (Val a)} {P : Program α} {L : List (Val a)}
    (hc : Certified S P) (hv : CoveredOn S sch e view P L) {v : Val a} (hm : v ∈ L)
    (ho : Obs e v) (slice : Nat) :
    (∃ σ, RoundsCover S slice sch P σ (fun b => view σ b = some v)) ∧ Certified S P :=
  let ⟨σ, h, _⟩ := hv v hm ho slice
  ⟨⟨σ, h⟩, hc⟩

end Claims

section Discharge

open KicsLean

variable {α β : Type} [NonDet α] [Normalize α] [ApproxOrder α] [Semantics α β] [Agrees α β]
  [Completes α β] [TermTyping α β] [BranchTerm α β] [LawfulBProbe α]

/-- **Coverage of one observation from a derivation** (the route of S4, for the reference
schedule with any closer): goodness, typing, a branching bound common to the later terms, and a
joint derivation at some fuel under `σ` whose value has an instance that `σ` reads as `v`. What a
generator must supply for each observation (step S5). -/
theorem coversObs_of_derivation {a : Ty} (S : TypingCtx) (closer : List Linear.Atom → Option Linear.Comb)
    (P : Refining α) (hG : ∀ n, Completes.Good (P.run n Supply.root))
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

/-- info: 'Cleap.Bridge.SourceLevel.iff_joint' does not depend on any axioms -/
#guard_msgs in #print axioms SourceLevel.iff_joint
/-- info: 'Cleap.Bridge.SourceLevelA.of_obs_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SourceLevelA.of_obs_iff
/-- info: 'Cleap.Bridge.Certified.of_good_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certified.of_good_typed
/-- info: 'Cleap.Bridge.coversObs_of_derivation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms coversObs_of_derivation

end Cleap.Bridge
