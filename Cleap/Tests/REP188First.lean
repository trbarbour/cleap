import Cleap.Tests.REP188Weights

/-!
# Cleap.Tests.REP188First: parts of the walk (step REP188)

doc/TASK-LEAN-AFTER-1508.md; results in doc/reports/REPORT-REP188.md. From `scripts/rep188/second.py`; nothing relies on how the weights
were found.
-/

namespace Cleap.Tests.REP188

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse REP163

set_option Elab.async false
set_option maxRecDepth 100000
attribute [-instance] Fin.instLinearOrderPackage

/-- What the walk looks at first. -/
theorem root_fine : root usual table (masks frozen 524287 named) fields = true := by decide +kernel

/-- The weights that the walk finds first. -/
theorem root_sum : Nat.beq (spare (start table fields)) 303167 = true := by decide +kernel

/-- The tails that begin with 0. -/
theorem part0 : Nat.beq (part usual 6 table (masks frozen 524287 named) 0 [] [1, 2, 3, 4, 5, 6])
    (1472236993018963507512896797637331937073603676274328640256275223403348050389208417108509347780223297937548550 + 1) = true := by decide +kernel

/-- The tails that begin with 1. -/
theorem part1 : Nat.beq (part usual 6 table (masks frozen 524287 named) 1 [0] [2, 3, 4, 5, 6])
    (1586995914246299233351813065599276001788173564366109886071279036992717384417742842221242789882200894552094805 + 1) = true := by decide +kernel

/-- The tails that begin with 2. -/
theorem part2 : Nat.beq (part usual 6 table (masks frozen 524287 named) 2 [1, 0] [3, 4, 5, 6])
    (1592280731949514083240134105571806811318754986753158680456203780645667287130257957273268262575460434739647798 + 1) = true := by decide +kernel

/-- The tails that begin with 3. -/
theorem part3 : Nat.beq (part usual 6 table (masks frozen 524287 named) 3 [2, 1, 0] [4, 5, 6])
    (1766064626255786346057959839738980319401472425434745340450605225865238957023877927581556529382051659825392343 + 1) = true := by decide +kernel

end Cleap.Tests.REP188
