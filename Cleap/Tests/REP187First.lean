import Cleap.Tests.REP187Weights

/-!
# Cleap.Tests.REP187First: parts of the walk for five cases (step REP187)

doc/TASK-LEAN-AFTER-1508.md; results in doc/reports/REPORT-REP187.md. From `scripts/rep187/share.py`. Each part is a proof of its own, so
that a checker which keeps everything until a proof ends needs less memory.
-/

namespace Cleap.Tests.REP187

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse REP163

set_option Elab.async false
set_option maxRecDepth 100000
attribute [-instance] Fin.instLinearOrderPackage

/-- What the walk looks at first. -/
theorem root_fine : root usual table masks fields = true := by decide +kernel

/-- The weights that the walk finds first. -/
theorem root_sum : Nat.beq (spare (start table fields)) 247863 = true := by decide +kernel

/-- The tails that begin with 0. -/
theorem part0 : Nat.beq (part usual 6 table masks 0 [] [1, 2, 3, 4, 5, 6])
    (1267796312586039881250743384217462722034905290392656831483824835647355899734152573448536623023630577210847087 + 1) = true := by decide +kernel

/-- The tails that begin with 1. -/
theorem part1 : Nat.beq (part usual 6 table masks 1 [0] [2, 3, 4, 5, 6])
    (1288371587676009984033581810650980005358448478911110331599422397093984927202572533101796790429299430323369229 + 1) = true := by decide +kernel

/-- The tails that begin with 2. -/
theorem part2 : Nat.beq (part usual 6 table masks 2 [1, 0] [3, 4, 5, 6])
    (1412155840310043879884442659525016615479777965107052565318481483034424670380578194277224604659762067187641591 + 1) = true := by decide +kernel

/-- The tails that begin with 3. -/
theorem part3 : Nat.beq (part usual 6 table masks 3 [2, 1, 0] [4, 5, 6])
    (1330898041047879264328018828552265742405519162707216420868225154770958346843106486600285577533953274601317028 + 1) = true := by decide +kernel

end Cleap.Tests.REP187
