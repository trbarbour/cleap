import Cleap.Bridge.GraphGenPair
import Cleap.Bridge.ValRule

/-!
# Cleap.Bridge.A5Fixtures: the private-result programs of step A5, shared by A5's and A6's tests

Moved out of `Cleap.Bridge.A5Tests` in step I14.3, with their names, so that A6's tests don't wait for
A5's (E6). Clients and tests import this; it runs no test of its own but the theorems beside the programs.
-/

open Cleap.Std (N)
open Cleap.Source (Ctx Ty Tm Env Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.AbsCases
open Cleap.Bridge.ValRule (libXV libXVChecker rsXV)

namespace Cleap.Bridge.A5Tests

/-! ## A5.4: the private-result mismatch, minimised (Z5, H2, T5)

The minimal case: one case split on the private `y`, returning the public input (`pubR`) or the
private scrutinee (`privR`, `privS`). The lifter reads the scrutinee inside its branch as the
constructor (`privR.L` passes `fun _ => N.L.zero`, `privS.L` passes `n.succ`), `source%` as the
variable; so a prediction from the source term differs from the program. Both are right against the
graph: refining the case preserves its meaning (`Cleap.Source.refineCase_iff`). The shape has a typed
name (`Cleap.Source.PairingLimit.scrutineeInBranch`, found by `Cleap.Source.findLimit`). Step A5
refused it; step A6 predicts it from the refined term. -/

section Z5

open Cleap.Source (Derives Total Le Val Var refineCase refineCase_iff findLimit PairingLimit CaseBranch)

/-- Returns the public input in both branches: paired. -/
@[logic] def pubR : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ w => atom!(w ≤ x) &> x
/-- Returns the private scrutinee in the zero branch. -/
@[logic] def privR : N := let x : N := free; let y : N := free;
  match y with | .zero => y | .succ w => atom!(w ≤ x) &> x
/-- Returns the private scrutinee in the successor branch. -/
@[logic] def privS : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ w => atom!(w ≤ x) &> y
/-- The successor branch's binder shadows the scrutinee's name: the branch reads the predecessor,
not the scrutinee. -/
@[logic] def shadowR : N := let x : N := free; let y : N := free;
  match y with | .zero => x | .succ y => atom!(y ≤ x) &> x

#guard_msgs (drop info) in
#logic_graph pubR public x
#guard_msgs (drop info) in
#logic_graph shadowR public x

-- Refused by step A5 with the typed reason below; served since step A6 (`Cleap/Bridge/A6Tests.lean`).
#guard_msgs (drop info) in
#logic_graph privR public x
#guard_msgs (drop info) in
#logic_graph privS public x

/-- **T5, the typed reason**, on the constructor: `privR`'s zero branch and `privS`'s successor
branch read the scrutinee of the case at `[1, 1]` (under the two `let`s); `pubR` and `shadowR` don't. -/
theorem t5_limit :
    findLimit (source% privR) [] = some (.scrutineeInBranch [1, 1] .zero) ∧
    findLimit (source% privS) [] = some (.scrutineeInBranch [1, 1] .succ) ∧
    findLimit (source% pubR) [] = none ∧
    findLimit (source% shadowR) [] = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The successor branch: `atom!(w ≤ x) &> x`, `w` innermost, `y`, then the public `x`. -/
def succBr : Tm [.nat, .nat, .nat] .nat :=
  .guard (.atom .le [(1, .here), (-1, .there (.there .here))] 0) (.var (.there (.there .here)))
def bodyPriv : Tm [.nat] .nat := .let_ .free (.caseNat (.var .here) (.var .here) succBr)
def bodyPub : Tm [.nat] .nat := .let_ .free (.caseNat (.var .here) (.var (.there .here)) succBr)

theorem succBr_iff {n : Nat} {u w : Val .nat} {v : Val .nat} (hv : Total v) :
    Derives (.cons w (.cons u (.cons (Val.ofNat n) .nil))) succBr v →  v = Val.ofNat n := by
  intro h
  rcases Derives.guard_iff.mp h with h | ⟨_, hx⟩
  · exact absurd h hv.ne_bot
  · exact Total.le_eq hv (Derives.var_iff.mp hx)

theorem succBr_zero (n : Nat) (u : Val .nat) :
    Derives (.cons .nzero (.cons u (.cons (Val.ofNat n) .nil))) succBr (Val.ofNat n) := by
  refine Derives.guard_iff.mpr (.inr ⟨Derives.atom_one_iff.mpr ⟨-(n : Int), ?_, ?_⟩,
    Derives.var_iff.mpr (Le.refl _)⟩)
  · simp only [Cleap.Source.linVal, Cleap.Source.Env.get, Cleap.Source.Val.num?, Cleap.Source.Checked.num_ofNat]
    congr 1; omega
  · show decide (-(n : Int) + 0 ≤ 0) = true
    exact decide_eq_true (by omega)

/-- **H2, the graph's verdict for `privR`**, at the source level: at a total public input `n`, the
total results are `0` and `n`. For the lifted program `privR.L`: `A6Tests.h3_sound`, `h3_covers`. -/
theorem h2_priv (n : Nat) {v : Val .nat} (hv : Total v) :
    Derives (.cons (Val.ofNat n) .nil) bodyPriv v ↔ v = .nzero ∨ v = Val.ofNat n := by
  constructor
  · intro h
    obtain ⟨u, _, hc⟩ := Derives.let_iff.mp h
    rcases Derives.caseNat_iff.mp hc with h | ⟨hs, hz⟩ | ⟨w, _, hf⟩
    · exact absurd h hv.ne_bot
    · have hu : Val.nzero = u := Total.le_eq .nzero (Derives.var_iff.mp hs)
      exact .inl (Total.le_eq hv (hu ▸ Derives.var_iff.mp hz))
    · exact .inr (succBr_iff hv hf)
  · rintro (rfl | rfl)
    · exact Derives.let_iff.mpr ⟨.nzero, Derives.free_iff.mpr trivial, Derives.caseNat_iff.mpr
        (.inr (.inl ⟨Derives.var_iff.mpr (Le.refl _), Derives.var_iff.mpr (Le.refl _)⟩))⟩
    · exact Derives.let_iff.mpr ⟨.succ .nzero, Derives.free_iff.mpr trivial, Derives.caseNat_iff.mpr
        (.inr (.inr ⟨.nzero, Derives.var_iff.mpr (Le.refl _), succBr_zero n _⟩))⟩

/-- **H2 for `pubR`**: at a total public input `n`, the only total result is `n`. -/
theorem h2_pub (n : Nat) {v : Val .nat} (hv : Total v) :
    Derives (.cons (Val.ofNat n) .nil) bodyPub v ↔ v = Val.ofNat n := by
  constructor
  · intro h
    obtain ⟨u, _, hc⟩ := Derives.let_iff.mp h
    rcases Derives.caseNat_iff.mp hc with h | ⟨_, hz⟩ | ⟨w, _, hf⟩
    · exact absurd h hv.ne_bot
    · exact Total.le_eq hv (Derives.var_iff.mp hz)
    · exact succBr_iff hv hf
  · rintro rfl
    exact Derives.let_iff.mpr ⟨.nzero, Derives.free_iff.mpr trivial, Derives.caseNat_iff.mpr
      (.inr (.inl ⟨Derives.var_iff.mpr (Le.refl _), Derives.var_iff.mpr (Le.refl _)⟩))⟩
/-- The bodies are the source terms of the declarations, under the public `let`. -/
theorem src_bodies : source% privR = .let_ .free bodyPriv ∧ source% pubR = .let_ .free bodyPub :=
  ⟨rfl, rfl⟩

/-- **T5, both routes for `privR`**: the source reading (`var y` in the branch) and the lifter's (the
case refined in its branches, `refineCase`) derive the same values at every environment. -/
theorem t5_routes {ρ : Cleap.Source.Env [.nat, .nat]} {v : Val .nat} :
    Derives ρ (.caseNat (.var .here) (.var .here) succBr) v ↔
      Derives ρ (refineCase .here (.var .here) succBr) v :=
  refineCase_iff _ _ _

end Z5

end Cleap.Bridge.A5Tests
