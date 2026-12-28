import Cleap.Tests.REP126Data

/-!
# Cleap.Tests.REP131Data: more claims about tables for six fields (step REP131)

doc/TASK-LEAN-AFTER-1201.md; results in doc/reports/REPORT-REP131.md. The claims come after those of step REP126, `before0`.
They are made from `scripts/rep131/claims.txt` by `scripts/rep126/certificate.rs`. The certificates are in `REP131Search`, and
`REP131Pairs` puts them together.
-/

namespace Cleap.Tests.REP131

open Cleap.Trace.Obs.FieldsEnv.Parts

def before0 : List Claim := REP126.before14

def claims0 : List Proof := [
  { gone := [], known := [[3, 4, 5, 1]], more := [[0, 1, 2, 4, 5], [0, 1, 3, 4, 2], [0, 1, 3, 4, 5], [3, 1, 2, 4, 5]],
      less := [[0, 1, 2, 3, 4], [1, 0, 3, 5, 2], [1, 2, 3, 4, 5], [3, 0, 2, 5, 4], [4, 5, 2, 1, 0], [5, 4, 3, 0, 1]],
      wide := true },
  { gone := [[3, 2, 1, 0]], known := [[0, 1, 4, 5, 3], [0, 2, 4, 5, 3], [1, 2, 4, 5, 3], [5, 0, 1, 2]],
      no := [[5, 0, 1, 3]], less := [[4, 5, 2, 1, 0]], pick := [([3, 2, 1, 0], 3)], certs := 3 },
  { gone := [[3, 2, 1, 0]], known := [[0, 1, 3, 4, 5], [0, 2, 3, 4, 5], [1, 0, 2, 5, 4], [1, 2, 3, 4, 5]],
      no := [[4, 0, 1, 2], [4, 0, 1, 3], [4, 1, 2, 3], [4, 5, 3, 1, 0], [4, 5, 3, 2, 1]], less := [[4, 5, 2, 1, 0]],
      wide := true },
  { gone := [[3, 2, 1, 0]], known := [[0, 1, 4, 5, 3], [0, 2, 4, 5, 3], [1, 0, 2, 5, 4], [1, 2, 4, 5, 3]],
      no := [[5, 0, 1, 2]], less := [[4, 5, 2, 1, 0]], wide := true }]

def before1 : List Claim := claims0.map (·.toClaim) ++ before0

def claims1 : List Proof := [
  { gone := [[0, 1, 2, 5, 3, 4], [1, 0, 2, 3, 5, 4], [1, 0, 3, 2, 5, 4], [1, 0, 5, 2, 3, 4], [1, 2, 0, 3, 4, 5],
     [1, 2, 3, 0, 5, 4], [1, 2, 5, 0, 3, 4], [2, 0, 4, 1, 5, 3], [3, 0, 4, 1, 5, 2], [3, 2, 4, 1, 5, 0],
     [3, 2, 5, 4, 1, 0], [4, 5, 2, 3, 0, 1], [4, 5, 3, 2, 0, 1], [5, 0, 4, 1, 3, 2], [5, 1, 3, 2, 4, 0],
     [5, 2, 4, 1, 3, 0], [5, 3, 4, 1, 2, 0], [5, 4, 1, 0, 3, 2], [5, 4, 3, 2, 1, 0]], known := [[0, 1, 3, 4, 5],
     [0, 2, 3, 4, 5], [1, 2, 3, 4, 5]], no := [[1, 0, 2, 4, 3], [1, 0, 2, 5, 4], [3, 4, 5, 1], [3, 4, 5, 2],
     [3, 5, 2, 1, 0], [4, 0, 1, 2], [4, 5, 2, 1, 0], [5, 4, 3, 1, 2]], wide := true }]

def before2 : List Claim := claims1.map (·.toClaim) ++ before1

def claims2 : List Proof := [
  { gone := [[2, 1, 0, 5, 4, 3]], known := [[0, 1, 3, 4, 5], [0, 2, 3, 4, 5], [1, 2, 3, 4, 5]],
      no := [[1, 0, 2, 4, 3], [1, 0, 2, 5, 4], [3, 4, 2, 1, 0], [3, 4, 5, 2], [4, 0, 1, 2], [4, 5, 2, 1, 0]],
      pick := [([2, 1, 0, 5, 4, 3], 2)], certs := 11 },
  { gone := [[3, 2, 1, 0]], known := [[0, 1, 4, 5, 3], [0, 2, 4, 5, 3], [1, 2, 4, 5, 3]], no := [[0, 1, 2, 5, 4],
     [1, 0, 2, 5, 4], [5, 0, 2, 3], [5, 1, 2, 3]], less := [[4, 5, 2, 1, 0]], wide := true }]

def before3 : List Claim := claims2.map (·.toClaim) ++ before2

def claims3 : List Proof := [
  { gone := [[0, 1, 2, 3, 4, 5]], known := [[0, 1, 2, 4, 3], [0, 2, 3, 4, 5], [1, 2, 3, 4, 5]],
      no := [[3, 4, 2, 1, 0], [3, 4, 5, 2], [4, 0, 1, 2], [5, 4, 3, 1, 2]], wide := true },
  { gone := [], known := [[0, 2, 3, 4, 5]], no := [[3, 4, 2, 1, 0], [3, 4, 5, 2]], more := [[0, 1, 2, 4, 5],
     [0, 1, 3, 4, 2], [0, 1, 3, 4, 5], [3, 1, 2, 4, 5]], less := [[0, 1, 2, 3, 4], [1, 0, 3, 5, 2], [1, 2, 3, 4, 5],
     [3, 0, 2, 5, 4], [3, 4, 5, 1], [4, 0, 1, 2], [4, 5, 2, 1, 0], [5, 4, 3, 0, 1]], wide := true }]

def before4 : List Claim := claims3.map (·.toClaim) ++ before3

end Cleap.Tests.REP131
