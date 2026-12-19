import Cleap.Meta.PairGen
import Cleap.Std.Prod
import Cleap.Bridge.CoverJoint
import Cleap.Bridge.FaithfulProd

/-!
# Step P11.5, I5: the query in a fresh client (doc/TASK-P11.md)

A module that imports the library and the product owner only (`Cleap.Meta.PairGen`,
`Cleap.Std.Prod`, and the bridge library modules `Cleap.Bridge.CoverJoint` and
`Cleap.Bridge.FaithfulProd`), not `Cleap.Bridge.P11Query`. The query is declared again; its read
term and its generated evidence have the types they have in `Cleap.Bridge.P11Query`, stated here in
full, and certification is the same one application of `Certified.of_good_typed`.

What the client cannot have without writing it by hand is the joint source theorem, from which
soundness and coverage follow by one application each (`SourceSound.of_sourceLevelA`,
`Covered.of_sourceLevelA`): `#logic_pair_source` refused the query until step V11 (pinned in
`Cleap.Bridge.P11Surface`), so `Cleap.Bridge.P11Query.qa_sourceA` was by hand (a gap, P11.6, closed
by step V11: the fresh client `Cleap.Bridge.B8Client` emits it).
-/

namespace Cleap.Bridge.P11Client

open KicsLean Cleap.Bridge
open Cleap.Source (Tm)
open Cleap.Tests (N)
open Cleap.Tests.N

/-- The query of doc/TASK-P11.md, as a user writes it. -/
@[logic] def qa : N × N :=
  let p : N × N := free
  atom!(1 ≤ p.1) &> p

/-- The reader's term, as in `Cleap.Bridge.P11Query.qa_reads`. -/
theorem qa_reads : source% qa =
    (.let_ .free (.guard (.let_ (.fst (.var .here)) (.atom .le [(-1, .here)] 1)) (.var .here)) :
      Tm [] (.pair .nat .nat)) := rfl

/-! ## The generated evidence, with its types -/

example : Capability.GoodAtEveryFuel qa.L := qa.good
example : ∀ n, TermTyping.Typed qa.ctx (qa.L n Supply.root) := qa.typed
example : ∀ n, LegalS qa.ctx [] (qa.L n Supply.root) := qa.legal
example : ∀ n σ, KeyCons (β := N × N) σ (qa.L n Supply.root) := qa.keyCons
example : ∀ n, BBranching qa.ctx (qa.L n Supply.root) 2 := qa.bbranching
example : Refining (Prod.L Cleap.Tests.N.L Cleap.Tests.N.L) := qa.R

/-- **Certification in the client**: the universal theorem at the generated goodness and typing. -/
theorem qa_certified : Certified qa.ctx qa.L := Certified.of_good_typed qa.good qa.typed

/-- info: 'Cleap.Bridge.P11Client.qa_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms qa_certified

end Cleap.Bridge.P11Client
