import Cleap.Bridge.PathRun
import KicsLean.Derive
library_module bridge

/-!
# Cleap.Bridge.CoverJoint: coverage from a joint source theorem (step P11.3)

doc/TASK-P11.md M4; Fable's ruling 2b on P11. A query whose reading is joint (it may post an
atom) states its source theorem jointly: `SourceLevelA S e Faithful.enc P`, the source observes
exactly the encoded joint answers of the program. With the generated evidence of the search
(goodness, typing, pathwise key consistency, legality, a branching bound) and the two facts of the
schedule (resource growth and progress of its solver along a leaf, Y9), every observation of the
source is covered at that schedule.

The route, for one observation `v`: the source theorem gives a fuel, a coherent well-typed valuation
and the joint value whose encoding is `v` (`Faithful.onto` reads `v`, which is total, back); the
derivation from success (`derivation_of_semA_legal`, E9 with legality) gives a joint derivation and
an instance; the run at any schedule with both facts covers it (`coversObs_of_run`). The two facts
stay explicit premises so the record shows them (M9).

Not about any query: the scalar and pair queries of the library both instantiate it.
-/

namespace Cleap.Bridge

open KicsLean
open Cleap.Source (Val Ty Tm Obs)

variable {α β : Type} [NonDet α] [Normalize α] [ApproxOrder α] [Semantics α β] [Simulates α β]
  [TermTyping α β] [BranchTerm α β] [LawfulBProbe α] [LegalShape α] [LegalProbe α (β := β)]
  [DemandBound α (β := β)] [JointSem α β] [LawfulJoint α β]

/-- **Coverage from the joint source theorem** (M4): every observation of the source is covered at
any schedule with resource growth and progress of its solver along a leaf, read by the registered
encoding. -/
theorem Covered.of_sourceLevelA {a : Ty} [Faithful β a] {S : TypingCtx} {e : Tm [] a}
    (sch : ISchedule) (hR : ResourceProgress sch) (hP : LeafProgress sch) (P : Refining α)
    (hG : ∀ n, Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KeyCons (β := β) σ (P.run n Supply.root))
    (hL : ∀ n, LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, BBranching S (P.run n Supply.root) A)
    (h : SourceLevelA S e Faithful.enc P.run) : Covered S sch e scalarView P.run := by
  intro v hv
  obtain ⟨b, rfl⟩ := Faithful.onto (β := β) hv.1
  obtain ⟨n, σ, hc, hw, hs⟩ := (h b).mp hv
  have hs' : BranchTerm.semA σ (P.run n Supply.root) = .value b :=
    (LawfulJoint.semA_eq σ _).trans hs
  obtain ⟨d, br, t, hD, hI⟩ := derivation_of_semA_legal (hG n) (ht n) (hK n σ)
    (LegalS.refsLegal (hL n)) hc hw hs'
  exact coversObs_of_run S sch hR P hG ht (fun m _ => hA m) hD (fun _ => hP) hI rfl

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.Covered.of_sourceLevelA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Covered.of_sourceLevelA

end Cleap.Bridge
