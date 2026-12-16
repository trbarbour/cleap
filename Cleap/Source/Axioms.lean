import Cleap.Source.Renaming
import Cleap.Source.Controls
import Cleap.Source.UnknownControls
import Cleap.Source.Recursion
import Cleap.Source.Checked

/-!
# Pinned assumptions of the S1 headline theorems (test D3)

Every headline theorem of step S1 uses at most `propext` and `Quot.sound` (L13's target, met
from the start; doc/TASK-S1.md, Rules). Each line pins the exact list, so a new assumption —
in particular anything from `Classical` — fails the build (`#guard_msgs`, `--wfail`).
`Quot.sound` enters R1/R2 through `funext`, used by `simp` when rewriting under the binders
of the inversion equations.
-/

namespace Cleap.Source

/-- info: 'Cleap.Source.Examples.e1_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Examples.e1_obs

/-- info: 'Cleap.Source.Examples.e2_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Examples.e2_obs

/-- info: 'Cleap.Source.Examples.e2_obs_four' depends on axioms: [propext] -/
#guard_msgs in #print axioms Examples.e2_obs_four

/-- info: 'Cleap.Source.Examples.e3_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Examples.e3_obs

/-- info: 'Cleap.Source.Examples.e4_obs' does not depend on any axioms -/
#guard_msgs in #print axioms Examples.e4_obs

/-- info: 'Cleap.Source.Examples.e5_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Examples.e5_obs

/-- info: 'Cleap.Source.Examples.e6_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Examples.e6_obs

/-- info: 'Cleap.Source.Examples.e7_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Examples.e7_obs

/-- info: 'Cleap.Source.Derives.weaken_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Derives.weaken_iff

/-- info: 'Cleap.Source.Derives.let_unused_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Derives.let_unused_iff

/-- info: 'Cleap.Source.Derives.rename_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Derives.rename_iff

/-- info: 'Cleap.Source.Derives.mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms Derives.mono

/-- info: 'Cleap.Source.eager_e3_no_obs' does not depend on any axioms -/
#guard_msgs in #print axioms eager_e3_no_obs

/-- info: 'Cleap.Source.eager_disagrees_on_e3' depends on axioms: [propext] -/
#guard_msgs in #print axioms eager_disagrees_on_e3

/-- info: 'Cleap.Source.subst_e1_admits_01' does not depend on any axioms -/
#guard_msgs in #print axioms subst_e1_admits_01

/-- info: 'Cleap.Source.subst_disagrees_on_e1' depends on axioms: [propext] -/
#guard_msgs in #print axioms subst_disagrees_on_e1

/-- info: 'Cleap.Source.Examples.e1b_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Examples.e1b_obs

/-- info: 'Cleap.Source.Examples.e2b_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Examples.e2b_obs

/-- info: 'Cleap.Source.subst_disagrees_on_e1b' depends on axioms: [propext] -/
#guard_msgs in #print axioms subst_disagrees_on_e1b

/-! Step S3 (doc/TASK-S3.md): U1–U8, N3, N4. R1–R3 are the pins above, re-proved with the new
constructs. -/

/-- info: 'Cleap.Source.Unknowns.u1_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Unknowns.u1_obs

/-- info: 'Cleap.Source.Unknowns.u2_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Unknowns.u2_obs

/-- info: 'Cleap.Source.Unknowns.u3_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Unknowns.u3_obs

/-- info: 'Cleap.Source.Unknowns.u4_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Unknowns.u4_obs

/-- info: 'Cleap.Source.Unknowns.u5_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Unknowns.u5_obs

/-- info: 'Cleap.Source.Unknowns.u6_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Unknowns.u6_obs

/-- info: 'Cleap.Source.Unknowns.u7_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Unknowns.u7_obs

/-- info: 'Cleap.Source.Unknowns.u8_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Unknowns.u8_obs

/-- info: 'Cleap.Source.rechoose_disagrees_on_u2' depends on axioms: [propext] -/
#guard_msgs in #print axioms rechoose_disagrees_on_u2

/-- info: 'Cleap.Source.approxEq_disagrees_on_u5' depends on axioms: [propext] -/
#guard_msgs in #print axioms approxEq_disagrees_on_u5

/-- info: 'Cleap.Source.Derives.atom_iff' does not depend on any axioms -/
#guard_msgs in #print axioms Derives.atom_iff

/-- info: 'Cleap.Source.Derives.atom_one_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Derives.atom_one_iff

/-! Step N3: structural recursion and the checked conditional. -/

/-- info: 'Cleap.Source.Val.quote' does not depend on any axioms -/
#guard_msgs in #print axioms Val.quote

/-- info: 'Cleap.Source.Derives.recNat_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Derives.recNat_iff

/-- info: 'Cleap.Source.Derives.checked_iff' does not depend on any axioms -/
#guard_msgs in #print axioms Derives.checked_iff

/-- info: 'Cleap.Source.Derives.env_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms Derives.env_mono

/-- info: 'Cleap.Source.Recursion.sumTo_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Recursion.sumTo_obs

/-- info: 'Cleap.Source.Recursion.sumToM_obs_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms Recursion.sumToM_obs_one

/-- info: 'Cleap.Source.Checked.afbf_obs' does not depend on any axioms -/
#guard_msgs in #print axioms Checked.afbf_obs

/-- info: 'Cleap.Source.Checked.twoMinusOne_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Checked.twoMinusOne_obs

end Cleap.Source
