import Cleap.Tests.REP187Weights

/-!
# Cleap.Tests.REP187Rest: parts of the walk for five cases (step REP187)

doc/TASK-LEAN-AFTER-1508.md; results in doc/reports/REPORT-REP187.md. From `scripts/rep187/share.py`. Each part is a proof of its own, so
that a checker which keeps everything until a proof ends needs less memory.
-/

namespace Cleap.Tests.REP187

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse REP163

set_option Elab.async false
set_option maxRecDepth 100000
attribute [-instance] Fin.instLinearOrderPackage

/-- The tails that begin with 4. -/
theorem part4 : Nat.beq (part usual 6 table masks 4 [3, 2, 1, 0] [5, 6])
    (1437643575539842021473604299155302738658272560768805565249751218886895525354830355462238320330506100159349287 + 1) = true := by decide +kernel

/-- The tails that begin with 5. -/
theorem part5 : Nat.beq (part usual 6 table masks 5 [4, 3, 2, 1, 0] [6])
    (1193208893118219960920161916521689924163845318918887358264299868980029255623506944540947991226422381757650966 + 1) = true := by decide +kernel

/-- The tails that begin with 6. -/
theorem part6 : Nat.beq (part usual 6 table masks 6 [5, 4, 3, 2, 1, 0] [])
    (1289186154841930734227069854585334158345067355872846085925624536507785458848805205163615254304001184968401547 + 1) = true := by decide +kernel

end Cleap.Tests.REP187
