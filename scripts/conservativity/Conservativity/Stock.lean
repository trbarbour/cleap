import Conservativity.Interface

/-!
# The stock operator compared with the reference (step I17B, part 1)

The comparison is about the stock operator, so its proofs use whatever the stock operator uses:
`Classical.choice` among it. It says that both compute the same values. It is **not** the reason why a
client's proof is constructive, and no rebuilt proof uses it: a proof may unfold the stock body, and then an
equation between the two operators says nothing about that step. Only checking the proof over the reference
does (`Rebuild.lean`).
-/

namespace Conservativity

universe u v

/-- The stock declarations are an instance of the interface. -/
noncomputable def stock : Interface.{u, v} :=
  ⟨WellFounded.fixF, WellFounded.fixGraph_fixF, WellFounded.fixF_eq⟩

theorem stock_eq_reference {α : Sort u} {r : α → α → Prop} {C : α → Sort v} (wf : WellFounded r)
    (F : ∀ x, (∀ y, r y x → C y) → C x) (x : α) : wf.fix F x = fix wf F x :=
  Solves.unique wf (WellFounded.fix_eq wf F) (fix_solves wf F) x

/-! ## Axioms (pinned): none in the realisation, `Quot.sound` in uniqueness, choice in the comparison -/

/-- info: 'Conservativity.reference' does not depend on any axioms -/
#guard_msgs in #print axioms reference
/-- info: 'Conservativity.fix_eq' does not depend on any axioms -/
#guard_msgs in #print axioms fix_eq
/-- info: 'Conservativity.Solves.unique' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Solves.unique
/-- info: 'Conservativity.Interface.unique' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms Interface.unique
/-- info: 'Conservativity.graph_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms graph_iff
/-- info: 'Conservativity.Client.countdown_succ_reference' does not depend on any axioms -/
#guard_msgs in #print axioms Client.countdown_succ_reference
/-- info: 'Conservativity.Client.exists_length_reference' does not depend on any axioms -/
#guard_msgs in #print axioms Client.exists_length_reference
/-- info: 'Conservativity.stock' depends on axioms: [Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stock
/-- info: 'Conservativity.stock_eq_reference' depends on axioms: [Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stock_eq_reference

end Conservativity
