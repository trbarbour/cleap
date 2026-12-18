import Cleap.Bridge.V5Client
import Cleap.Bridge.V7Client

/-!
# Step V7.4: the two fresh clients side by side (L6, M5)

Step V5's client queries `sixPlus x 0` (a recursion with one fixed parameter, then needed); step
V7's queries `six x` (plain unary recursion). Both are kept as controls. The reader shows the same
term for both queries, so their observations are the same set, the multiples of six, by one
theorem. Each client's correctness claim is generated with no hand lemma and no hand registration
(the four counts of step V5, J7).
-/

open Cleap.Source (Val Obs Total)

namespace Cleap.Bridge.V7Controls

/-- **L6 for step V5's query.** Its term binds the fixed parameter `0` by `let`, then recurs with
`six`'s step; the observations are the same set. -/
theorem sixFree_obs (v : Val .nat) :
    Obs (source% Cleap.Bridge.V5Client.sixFree) v ↔ ∃ m, v = Val.ofNat (6 * m) := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, -, h⟩ := Cleap.Source.Derives.let_iff.mp h
    obtain ⟨w, hw, h⟩ := Cleap.Source.Derives.let_iff.mp h
    obtain ⟨n, -, hi⟩ := Cleap.Source.Derives.recNat_iff.mp h
    obtain ⟨a, b, -, hb, rfl⟩ := Cleap.Bridge.V7Client.iter_six_total hi ht
    have e₁ : Val.ofNat b = w := (Total.ofNat b).le_eq (Cleap.Source.Derives.var_iff.mp hb)
    have e₂ := Cleap.Source.Derives.nzero_iff.mp hw
    rw [← e₁] at e₂
    obtain rfl : b = 0 := Cleap.Source.Val.ofNat_injective ((Total.ofNat b).le_eq e₂)
    exact ⟨a, by rw [Nat.zero_add]⟩
  · rintro ⟨m, rfl⟩
    refine ⟨Total.ofNat _, .let_ (u := Val.ofNat m) .free (.let_ (u := Val.ofNat 0) .nzero
      (Cleap.Source.Derives.recNat_iff.mpr ⟨_, Cleap.Source.Unknowns.var_self _, ?_⟩))⟩
    have hz : Cleap.Source.Derives (.cons (Val.ofNat 0) (.cons (Val.ofNat m) .nil))
        (.var .here : Cleap.Source.Tm [.nat, .nat] .nat) (Val.ofNat 0) :=
      Cleap.Source.Unknowns.var_self _
    have := Cleap.Bridge.V7Client.iter_six_of hz m
    rwa [Nat.zero_add] at this

-- **M5.** The counts of both clients' claims (step B6's rule, `claimMeasure`): generated premises,
-- schedule evidence, hand premises, whether the registration is by hand.
/--
info: Cleap.Bridge.V5Client.sixFree: [(certified, (2, (0, (0, false)))),
 (sound, (3, (0, (0, false)))),
 (covered, (7, (2, (0, false)))),
 (correct, (3, (0, (0, false))))]
---
info: Cleap.Bridge.V7Client.sixQ: [(certified, (2, (0, (0, false)))),
 (sound, (3, (0, (0, false)))),
 (covered, (7, (2, (0, false)))),
 (correct, (3, (0, (0, false))))]
-/
#guard_msgs in
run_meta do
  for q in [`Cleap.Bridge.V5Client.sixFree, `Cleap.Bridge.V7Client.sixQ] do
    let mut out : List (Lean.Name × Nat × Nat × Nat × Bool) := []
    for c in [`certified, `sound, `covered, `correct] do
      out := out ++ [(c, ← Cleap.Bridge.V5Client.counts q c)]
    Lean.logInfo m!"{q}: {out}"

/--
info: 'Cleap.Bridge.V7Controls.sixFree_obs' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms sixFree_obs

end Cleap.Bridge.V7Controls
