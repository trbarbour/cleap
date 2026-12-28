import Cleap.Tests.REP128Data

/-!
# Cleap.Tests.REP127Data: the start of the search for lists of five fields (step REP127)

doc/TASK-LEAN-AFTER-1201.md; results in doc/reports/REPORT-REP127.md. The fields are `0` to `5`, by their places in the order
of the pairs. The setup, the words `sure` that each table has, and `cut` are those of step REP128.

* `lists`: the lists to refute, one of each list and its mirror image.
* `check`: whether a certificate refutes some known sets. Its theorems are in `REP127One` to `REP127Six`.
-/

namespace Cleap.Tests.REP127

open Cleap.Trace.Obs.FieldsEnv Reuse
open REP128 (S₆ sure cut)

/-- The lists to refute: a bit for each, at its number. -/
def lists : Nat :=
  0x10000000000008000800080000000400040004000000420002004200000000000000000000000840084208400000042104010420002002108210821000100108010801080000008400040084000000a108a108210821005090508410841080284028420840084004210421042000200a108210821002100284228420842084014251421042104210a108a10821002100108410841080008028420842084008400a528a108a128a1085294508450845084284a28420842084214251421042104210a528a1082108a108294a294a294a294a14a51421142514210a528a128a128a1285294109450945090294a284a284a294a0

/-- Whether the certificate refutes the known sets, each with the words `sure`, for all of the lists. -/
noncomputable def check (starts steps : List Nat) : Bool := Open.refuted S₆ 11 .leaf lists sure (cut starts []) steps

end Cleap.Tests.REP127
