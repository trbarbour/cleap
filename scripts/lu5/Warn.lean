import Cleap.Bridge.LU5Scope

/-! # The warning of step LU5 as a linter: only a file that imports this has it

It runs on a command's text after the command was elaborated, so it can't change what the command means. -/

open Lean Elab Command
open Cleap.Bridge.LU5Scope

register_option linter.lu5.choiceScope : Bool := { defValue := true, descr := "warn where guards end at an unbracketed `<|>`" }

initialize addLinter { name := `lu5.choiceScope, run := fun stx => do
  if linter.lu5.choiceScope.get (← getOptions) then for b in boundaries stx do logWarningAt b.token b.text }
