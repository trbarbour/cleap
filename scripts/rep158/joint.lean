import Cleap.Tests.REP111Empty
-- lake env lean scripts/rep158/joint.lean prints the twelve numbers of `joint` in Cleap/Tests/REP158Common.lean.
open Cleap.Tests.REP111Empty
#eval ((side 0).flatMap fun s => ((side 1).filter fun t => !clash s t).flatMap fun t =>
    ((side 2).filter fun u => !(clash s u || clash t u)).map fun u => Nat.lor s.1 (Nat.lor t.1 u.1))
