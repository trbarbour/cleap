import Cleap.Source.Renaming
import Cleap.Source.Controls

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

end Cleap.Source
