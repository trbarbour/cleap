import Cleap.Tests.Sharing

/-!
# Cleap.Tests.P17Fault: a generator fault in the key proofs (step P17, T3)

doc/TASK-P17.md S2, T3. Fixture: out of every production module, because the coverage check
fails on a program without keys by a generator fault anywhere else (a fault is a bug, not a fact to
pin; Fable's ruling on P17). A kernel failure injected into a plain function's key attempt (label
`f.keys`) is recorded as a generator fault, with a message other than the resource limit's
(`Cleap.Bridge.P17Tests.lim`) and the fixed-parameter limit's.
-/

namespace Cleap.Tests.P17Fault

open Lean Elab Command Cleap.Meta
open Cleap.Tests.Sharing
open Cleap.Std (N)

set_option cleap.test.injectFailureAt "Cleap.Tests.P17Fault.flt.keys" in
/-- The key proof's attempt with an injected kernel failure. -/
@[logic] def flt (x : N) : N := add x x

run_cmd do
  let env ← getEnv
  let some why := (noKeysExt.getState env).find? ``flt.L | throwError "T3: flt has keys"
  let (g, c, _) ← liftTermElabM <| keysGapLocal env ``flt.L why
  unless g == .missing && c == "a generator fault" do throwError "T3: flt {c}"
  unless isGeneratorFault why && !isResourceLimit why && !isFixedFrameLimit why do
    throwError "T3: flt's message {why}"

end Cleap.Tests.P17Fault
