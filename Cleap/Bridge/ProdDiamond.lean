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

/-- An equation lemma that Lean realizes on demand (`f.eq_1`, `f.eq_def`): it lands in the first
module that unfolds `f`, so a downstream proof about the probe (step P4's `Cleap.Std.ProdStep`)
creates some. It adds no declaration of the lift, so the count leaves it out. -/
def realizedEqn (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "eq_"
  | _ => false

/-- The modules that declare a constant under `Prod.L`, and how many constants there are
(equation lemmas realized on demand left out). -/
def prodModules : CoreM (List Name × Nat) := do
  let env ← getEnv
  let mut mods : List Name := []
  let mut count := 0
  for (n, _) in env.constants.toList do
    if (`Prod.L).isPrefixOf n && !realizedEqn n then
      count := count + 1
      let m := (Cleap.Meta.moduleOf? env n).getD `this
      unless mods.contains m do mods := m :: mods
  return (mods, count)

-- Every constant of the lift, its table and its probe comes from the owner's modules (since step P11
-- also its projections `ProdProj` and its legality `ProdLegal`; since step G8.1 the open projections
-- `fstO`, `sndO` and their rules, and since step G17.1 their order, bound and typing; the count pins
-- that none is added downstream).
/-- info: ([`Cleap.Std.ProdProj, `Cleap.Std.ProdLegal, `Cleap.Std.ProdCore], 255) -/
#guard_msgs in #eval prodModules

/-- The leg's lemma, used in the join at a context of its own. -/
theorem pairTY_here : Prod.L.TY (fun _ => none) (Prod.L.mk Bit.L.one Bit.L.zero) :=
  ProdLegA.pairTY _

/-- Both legs' queries and their generated evidence, side by side. -/
example : (∀ n, TermTyping.Typed ProdLegA.firstA.ctx (ProdLegA.firstA.L n)) ∧
    (∀ n, TermTyping.Typed ProdLegB.secondB.ctx (ProdLegB.secondB.L n)) :=
  ⟨ProdLegA.firstA.typed, ProdLegB.secondB.typed⟩

/-! ## X3 (step P3): the owner's order and bound across the diamond

The leg's order and bound lemmas, used here; the join's own instance of the tables at `N.L` (the
other leg's field type) beside them, and both legs' queries with their generated refinement
evidence and bounds: one set of declarations (the count above includes the new tables). -/

example : ApproxOrder.le (Prod.L.mk Bit.L.one Bit.L.zero) (Prod.L.mk Bit.L.one Bit.L.zero) ∧
    AltShape.AW 2 (Prod.L.mk Bit.L.one Bit.L.zero) := ⟨ProdLegA.pairLe, ProdLegA.pairAW⟩

theorem pairLe_N : ApproxOrder.le (Prod.L.mk Cleap.Std.N.L.zero Cleap.Std.N.L.cut)
    (Prod.L.mk Cleap.Std.N.L.zero (Cleap.Std.N.L.succ Cleap.Std.N.L.zero)) :=
  Prod.L.mk_le (Cleap.Std.N.L.approx_refl _) (Cleap.Std.N.L.Approx.cut _)

/-- info: Cleap.Bridge.ProdLegA.firstA.L is monotone: Cleap.Bridge.ProdLegA.firstA.L.mono -/
#guard_msgs in #logic_evidence ProdLegA.firstA.L
/-- info: Cleap.Bridge.ProdLegB.secondB.L is monotone: Cleap.Bridge.ProdLegB.secondB.L.mono -/
#guard_msgs in #logic_evidence ProdLegB.secondB.L

example : (∀ n, AltShape.AW 2 (ProdLegA.firstA.L n)) ∧ (∀ n, AltShape.AW 2 (ProdLegB.secondB.L n)) :=
  ⟨ProdLegA.firstA.alts, ProdLegB.secondB.alts⟩

/-! ## H3: a second derivation where the owner is visible -/

/--
error: logic: `Prod` is already lifted: `Prod.L` comes from module `Cleap.Std.ProdCore`; its lift has one owner, `Cleap.Std.Prod`, which every client imports instead of deriving it again (doc/TASK-P2.md O2)
-/
#guard_msgs in
deriving instance Lifted for Prod

end Cleap.Bridge.ProdDiamond
