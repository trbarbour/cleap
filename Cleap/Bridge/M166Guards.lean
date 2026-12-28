import Cleap.Bridge.M159Confirm

/-!
# Cleap.Bridge.M166Guards: the commands of step M166's comparison

doc/TASK-LEAN-AFTER-1258.md M166; doc/reports/REPORT-M166.md. The rows without zeros, and the proof that the check on them is `confirm`, are in `M166Rows`. `#logic_neg_confirm` uses them since step M166A. Here are the private commands that the choice was made with:

* `#m166_confirm`: with step M159's rule, so evidence with few zeros is checked on `system`'s rows.
* `#m166_always`: without the rule. It is now what `#logic_neg_confirm` does.

Step M159's `#m159_before` has the check that `#logic_neg_confirm` had before.

The evidence and the theorem are the same in all. **No public command reads this module.**
-/

namespace Cleap.Bridge.M166Guards

open Lean Meta Elab
open Cleap.Bridge.GraphGen (atomically)
open Cleap.Bridge.M159Confirm (Check runWith packs plainCheck)

/-- By the check of `M166Rows`, which is the public command's since step M166A. -/
def rowsCheck : Check := M19Confirm.checked

/-- With step M159's rule: evidence with few zeros is checked on rows with all their zeros. -/
def pickedRows : Check := fun r w => if packs w then rowsCheck r w else plainCheck r w

def rowsCmd : Name := .mkSimple "#m166_confirm"

/-- `#m166_confirm ans [by w] as name`: `#logic_neg_confirm`, where the kernel makes the rows of the guards without their zeros, if at least half of the numbers in the evidence are 0. Experimental (step M166). -/
syntax (name := m166Confirm) "#m166_confirm " term:max (&" by " term:max)? " as " ident : command

@[command_elab m166Confirm]
def elabM166Confirm : Command.CommandElab := fun stx =>
  atomically (runWith rowsCmd pickedRows ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId)

def alwaysCmd : Name := .mkSimple "#m166_always"

/-- `#m166_always ans [by w] as name`: the same without the rule. Every derivation is checked on rows without zeros, also a dense one. Experimental (step M166). -/
syntax (name := m166Always) "#m166_always " term:max (&" by " term:max)? " as " ident : command

@[command_elab m166Always]
def elabM166Always : Command.CommandElab := fun stx =>
  atomically (runWith alwaysCmd rowsCheck ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId)

end Cleap.Bridge.M166Guards
