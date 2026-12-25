import Cleap.Bridge.V34Matrix

/-!
# Cleap.Tests.V34Unfolding: what Lean may unfold where a validator runs (step V34)

doc/TASK-LEAN-PARALLEL-501.md, V34 item 2. Test module, as `Cleap.Tests.V34Scope`. The reducibility of this step's own
units and of their alias `Named` is changed in a section. The transparency is the caller's, as a tactic or a command
may set it around a question.
-/

namespace Cleap.Tests.V34Unfolding

open Lean Meta
open Cleap.Bridge
open Cleap.Bridge.V34Matrix (trySetting)

/--
info: plain, honest: accepted, sites 0 1r 2r
---
info: plain, renamed: accepted, sites 0 1r 2r
---
info: plain, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "plain"

section
attribute [local irreducible] V34Unit.Named
/--
info: local irreducible Named, honest: accepted, sites 0 1r 2r
---
info: local irreducible Named, renamed: accepted, sites 0 1r 2r
---
info: local irreducible Named, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "local irreducible Named"
end

-- the hint says what the definition says, and with it the unit is read again
section
local unif_hint (α : Type) where ⊢ V34Unit.Named α ≟ (KicsLean.Supply → α → _root_.Bool.L)
attribute [local irreducible] V34Unit.Named
/--
info: local irreducible Named, unif_hint, honest: accepted, sites 0 1r 2r
---
info: local irreducible Named, unif_hint, renamed: accepted, sites 0 1r 2r
---
info: local irreducible Named, unif_hint, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "local irreducible Named, unif_hint"
end

section
attribute [local irreducible] V34Unit.honest.G V34Unit.honest.L V34Unit.honest.M1.G V34Unit.honest.M1.L
  V34Unit.twice.G V34Unit.twice.L V34Unit.twice.M1.G V34Unit.twice.M1.L
  V34Unit.shared.G V34Unit.shared.L V34Unit.shared.M1.G V34Unit.shared.M1.L
  V34Unit.box.G V34Unit.box.L V34Unit.box.M1.G V34Unit.box.M1.L
/--
info: local irreducible functions, honest: accepted, sites 0 1r 2r
---
info: local irreducible functions, renamed: accepted, sites 0 1r 2r
---
info: local irreducible functions, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "local irreducible functions"
end

section
attribute [local irreducible] V34Unit.honest.occTerm V34Unit.honest.occOps
/--
info: local irreducible data, honest: accepted, sites 0 1r 2r
---
info: local irreducible data, renamed: accepted, sites 0 1r 2r
---
info: local irreducible data, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "local irreducible data"
end

/-! ## The other way

Lean lets a module unfold an imported definition as readily as an instance, for itself. To make it reducible is
refused without `allowUnsafeReducibility`, and no test here sets that. -/

section
attribute [local instance_reducible] V34Unit.Named
/--
info: local instance_reducible Named, honest: accepted, sites 0 1r 2r
---
info: local instance_reducible Named, renamed: accepted, sites 0 1r 2r
---
info: local instance_reducible Named, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "local instance_reducible Named"
/--
info: the same, withReducibleAndInstances, honest: accepted, sites 0 1r 2r
---
info: the same, withReducibleAndInstances, renamed: accepted, sites 0 1r 2r
---
info: the same, withReducibleAndInstances, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "the same, withReducibleAndInstances" (ambient := withReducibleAndInstances)
/--
info: the same, withReducible, honest: refused by the sites
---
info: the same, withReducible, renamed: refused by the sites
---
info: the same, withReducible, succ: refused by the sites
-/
#guard_msgs in
#eval trySetting "the same, withReducible" (ambient := withReducible)
end

/--
error: failed to set `[local reducible]` for `V34Unit.Named`, recall that `[reducible]` affects the term indexing
data structures used by `simp` and type class resolution

Note: Use `set_option allowUnsafeReducibility true` to override reducibility status validation
-/
#guard_msgs (whitespace := lax) in
attribute [local reducible] V34Unit.Named

/-! ## The caller's transparency, and an option -/

/--
info: withReducible, honest: refused by the sites
---
info: withReducible, renamed: refused by the sites
---
info: withReducible, succ: refused by the sites
-/
#guard_msgs in
#eval trySetting "withReducible" (ambient := withReducible)
/--
info: withReducibleAndInstances, honest: accepted, sites 0 1r 2r
---
info: withReducibleAndInstances, renamed: accepted, sites 0 1r 2r
---
info: withReducibleAndInstances, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "withReducibleAndInstances" (ambient := withReducibleAndInstances)
/--
info: withTransparency .all, honest: accepted, sites 0 1r 2r
---
info: withTransparency .all, renamed: accepted, sites 0 1r 2r
---
info: withTransparency .all, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "withTransparency .all" (ambient := withTransparency .all)
/--
info: smartUnfolding false, honest: accepted, sites 0 1r 2r
---
info: smartUnfolding false, renamed: accepted, sites 0 1r 2r
---
info: smartUnfolding false, succ: refused by the comparison
-/
#guard_msgs in
set_option smartUnfolding false in
#eval trySetting "smartUnfolding false"

/--
info: plain, honest: accepted, sites 0 1r 2r
---
info: plain, renamed: accepted, sites 0 1r 2r
---
info: plain, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "plain"

end Cleap.Tests.V34Unfolding
