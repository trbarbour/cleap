import Cleap.Bridge.V34Matrix

/-!
# Cleap.Tests.V34Scope: names, notation and instances where a validator runs (step V34)

doc/TASK-LEAN-PARALLEL-501.md, V34 item 2. Test module. Each section makes one declaration that changes nothing about
any unit, asks, and ends. Pinned is what the validator with step V31's two repairs says on the statement that
`V34Matrix.expected` fixes: it is the same in every section. What the baseline's other checks say isn't pinned here, but
recorded in `scripts/v34/baseline.tsv`. In every section it is an error if a control is accepted.
-/

namespace Cleap.Tests.V34Scope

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

/-! ## Notation -/

section
local macro_rules | `($x + 1) => `(Nat.succ $x)
/--
info: local macro_rules for x + 1, honest: accepted, sites 0 1r 2r
---
info: local macro_rules for x + 1, renamed: accepted, sites 0 1r 2r
---
info: local macro_rules for x + 1, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "local macro_rules for x + 1"
end

section
-- after the rule above: the notation's name would hide that of Lean's `+` there
local infixl:65 " + " => fun (a b : Nat) => Nat.add a b
/--
info: local infix +, honest: accepted, sites 0 1r 2r
---
info: local infix +, renamed: accepted, sites 0 1r 2r
---
info: local infix +, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "local infix +"
end

section
local macro_rules
  | `($f:ident $a $b $c $d $e) =>
    if f.getId.eraseMacroScopes == `Cleap.Bridge.V23Rec.Obl then `(id (@Cleap.Bridge.V23Rec.Obl _ _ $a $b $c $d $e))
    else Lean.Macro.throwUnsupported
/--
info: local macro_rules for Obl, honest: accepted, sites 0 1r 2r
---
info: local macro_rules for Obl, renamed: accepted, sites 0 1r 2r
---
info: local macro_rules for Obl, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "local macro_rules for Obl"
end

section
local notation "occTerm" => (0 : Nat)
/--
info: local notation occTerm, honest: accepted, sites 0 1r 2r
---
info: local notation occTerm, renamed: accepted, sites 0 1r 2r
---
info: local notation occTerm, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "local notation occTerm"
end

/-! ## An instance that runs as KicsLean's does -/

section
local instance again {α : Type} : KicsLean.NonDet (_root_.List.L α) where
  choice := .choice
  fail := .fail
  hole := .hole
  guard := .guard
  cut := .cut
/--
info: local instance, honest: accepted, sites 0 1r 2r
---
info: local instance, renamed: accepted, sites 0 1r 2r
---
info: local instance, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "local instance"
end

/-! ## Names

The unit's names are looked up as a user's would be. In a namespace that has a declaration of the same name, they mean
that one. An open namespace doesn't have this effect: a full name comes before what is open. -/

section
variable {α : Type} [KicsLean.NonDet α]
/--
info: variable, honest: accepted, sites 0 1r 2r
---
info: variable, renamed: accepted, sites 0 1r 2r
---
info: variable, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "variable"
end

namespace Other
/-- No function of any unit. -/
def Cleap.Bridge.V34Unit.honest.G : Nat := 0
end Other

namespace Alias
/-- Another name for the level. -/
abbrev Cleap.Bridge.V34Unit.honest.G {α : Type} [KicsLean.NonDet α] := @_root_.Cleap.Bridge.V34Unit.honest.G α _
end Alias

namespace Other
/--
info: namespace, another honest.G, honest: accepted, sites 0 1r 2r
---
info: namespace, another honest.G, renamed: accepted, sites 0 1r 2r
---
info: namespace, another honest.G, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "namespace, another honest.G"
end Other

section
open Other
/--
info: open, another honest.G, honest: accepted, sites 0 1r 2r
---
info: open, another honest.G, renamed: accepted, sites 0 1r 2r
---
info: open, another honest.G, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "open, another honest.G"
end

namespace Alias
/--
info: namespace, alias honest.G, honest: accepted, sites 0 1r 2r
---
info: namespace, alias honest.G, renamed: accepted, sites 0 1r 2r
---
info: namespace, alias honest.G, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "namespace, alias honest.G"
end Alias

section
open Alias
/--
info: open, alias honest.G, honest: accepted, sites 0 1r 2r
---
info: open, alias honest.G, renamed: accepted, sites 0 1r 2r
---
info: open, alias honest.G, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "open, alias honest.G"
end

-- and at the end, with every section closed
/--
info: plain, honest: accepted, sites 0 1r 2r
---
info: plain, renamed: accepted, sites 0 1r 2r
---
info: plain, succ: refused by the comparison
-/
#guard_msgs in
#eval trySetting "plain"

end Cleap.Tests.V34Scope
