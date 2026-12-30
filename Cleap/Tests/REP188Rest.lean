import Cleap.Tests.REP188Weights

/-!
# Cleap.Tests.REP188Rest: parts of the walk (step REP188)

doc/TASK-LEAN-AFTER-1508.md; results in doc/reports/REPORT-REP188.md. From `scripts/rep188/second.py`; nothing relies on how the weights
were found.
-/

namespace Cleap.Tests.REP188

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse REP163

set_option Elab.async false
set_option maxRecDepth 100000
attribute [-instance] Fin.instLinearOrderPackage

/-- The tails that begin with 4. -/
theorem part4 : Nat.beq (part usual 6 table (masks frozen 524287 named) 4 [3, 2, 1, 0] [5, 6])
    (1882658318379104814791255868061610628046096494423575884658998651361459420115442842286812975153160500542817323 + 1) = true := by decide +kernel

/-- The tails that begin with 5. -/
theorem part5 : Nat.beq (part usual 6 table (masks frozen 524287 named) 5 [4, 3, 2, 1, 0] [6])
    (2057098037942695935866278431978320468516093175000519025347613716046828237014632480373158963131339933932790560 + 1) = true := by decide +kernel

/-- The tails that begin with 6. -/
theorem part6 : Nat.beq (part usual 6 table (masks frozen 524287 named) 6 [5, 4, 3, 2, 1, 0] [])
    (2129053337386317827462463408399499615570723740283046367015015951493763996053294763833803820957996005945678525 + 1) = true := by decide +kernel

end Cleap.Tests.REP188
