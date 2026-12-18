import Cleap.Bridge.ProdLegA
import Cleap.Bridge.ProdLegB

/-!
# Cleap.Bridge.ProdDiamond: the join of the product diamond (step P2.1, O3, H1–H3)

doc/TASK-P2.md. Two downstream modules import the owner of the product lift and each uses
pairs (`ProdLegA` over `Bit`, `ProdLegB` over `N`); this module imports both.

* **H1.** Before step P2.1 this import failed: `Cleap.Bridge.Target` and `Cleap.Tests.Basic`
  each derived `Prod.L` ("environment already contains 'Prod.L.ctorElimType' from
  Cleap.Bridge.Target", pinned in P2.0, REPORT-P2). Both legs now see the owner's lift.
* **H2.** One set of declarations: the lift, its table and the generated probe are declared
  once, in `Cleap.Std.Prod`, and a typing lemma proved in one leg is used here.
* **H3.** Deriving the lift again where the owner is visible is refused, naming the owner.
-/

namespace Cleap.Bridge.ProdDiamond

open Lean KicsLean Cleap.Bridge

/-! ## H2: one set of declarations -/

/-- The modules that declare a constant under `Prod.L`, and how many constants there are. -/
def prodModules : CoreM (List Name × Nat) := do
  let env ← getEnv
  let mut mods : List Name := []
  let mut count := 0
  for (n, _) in env.constants.toList do
    if (`Prod.L).isPrefixOf n then
      count := count + 1
      let m := (Cleap.Meta.moduleOf? env n).getD `this
      unless mods.contains m do mods := m :: mods
  return (mods, count)

-- Every constant of the lift, its table and its probe comes from the owner (the count pins
-- that none is added downstream).
/-- info: ([`Cleap.Std.Prod], 171) -/
#guard_msgs in #eval prodModules

/-- The leg's lemma, used in the join at a context of its own. -/
theorem pairTY_here : Prod.L.TY (fun _ => none) (Prod.L.mk Bit.L.one Bit.L.zero) :=
  ProdLegA.pairTY _

/-- Both legs' queries and their generated evidence, side by side. -/
example : (∀ n, TermTyping.Typed ProdLegA.firstA.ctx (ProdLegA.firstA.L n)) ∧
    (∀ n, TermTyping.Typed ProdLegB.secondB.ctx (ProdLegB.secondB.L n)) :=
  ⟨ProdLegA.firstA.typed, ProdLegB.secondB.typed⟩

/-! ## H3: a second derivation where the owner is visible -/

/--
error: logic: `Prod` is already lifted: `Prod.L` comes from module `Cleap.Std.Prod`; its lift has one owner, `Cleap.Std.Prod`, which every client imports instead of deriving it again (doc/TASK-P2.md O2)
-/
#guard_msgs in
deriving instance Lifted for Prod

end Cleap.Bridge.ProdDiamond
