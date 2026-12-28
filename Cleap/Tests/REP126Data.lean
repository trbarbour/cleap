import Cleap.Bridge.REP126Parts

/-!
# Cleap.Tests.REP126Data: what the kernel checks about tables for six fields (step REP126)

doc/TASK-LEAN-AFTER-1201.md; results in doc/reports/REPORT-REP126.md. The letters are the places of the fields in the order of
the pairs. `claims0` and so on are the claims, and `before1` and so on those that come before. They are made from
`scripts/rep126/claims.txt` by `scripts/rep126/certificate.rs`: a claim with a long certificate is cut there into some. The
certificates are in `REP126One` and the modules after it, and `REP126Four` puts them together.
-/

namespace Cleap.Tests.REP126

open Cleap.Trace.Obs.FieldsEnv.Parts

def before0 : List Claim := []

def claims0 : List Proof := [
  { gone := [[4, 3, 2, 1]], known := [[0, 3, 1, 2], [1, 3, 0, 5], [2, 3, 1, 5], [1, 0, 2, 4, 5], [1, 4, 0, 5],
     [2, 5, 1, 4], [3, 5, 2, 4], [0, 1, 5, 4, 2]], no := [[0, 1, 2, 4, 5]], wide := true }]

def before1 : List Claim := claims0.map (·.toClaim) ++ before0

def claims1 : List Proof := [
  { gone := [[4, 3, 2, 1]], known := [[0, 3, 1, 2], [1, 3, 0, 5], [2, 3, 1, 5], [1, 0, 2, 4, 5], [1, 4, 0, 5],
     [2, 5, 1, 4], [3, 5, 2, 4], [1, 0, 5, 4, 2]], no := [[0, 1, 2, 4, 5]], wide := true }]

def before2 : List Claim := claims1.map (·.toClaim) ++ before1

def claims2 : List Proof := [
  { gone := [[4, 3, 2, 1]], known := [[0, 3, 1, 2], [1, 3, 0, 5], [2, 3, 1, 5], [1, 0, 2, 4, 5]],
      no := [[0, 1, 2, 4, 5]], wide := true, cuts := [[[0, 3, 1, 2], [1, 3, 0, 5], [2, 3, 1, 5], [1, 0, 2, 4, 5],
     [1, 4, 0, 5], [2, 5, 1, 4], [3, 5, 2, 4], [0, 1, 5, 4, 2]], [[0, 3, 1, 2], [1, 3, 0, 5], [2, 3, 1, 5],
     [1, 0, 2, 4, 5], [1, 4, 0, 5], [2, 5, 1, 4], [3, 5, 2, 4], [1, 0, 5, 4, 2]]] }]

def before3 : List Claim := claims2.map (·.toClaim) ++ before2

def claims3 : List Proof := [
  { gone := [[4, 3, 2, 1]], known := [[0, 3, 1, 2], [1, 3, 0, 5], [2, 3, 1, 5]], no := [[0, 1, 2, 4, 5]],
      wide := true, cuts := [[[0, 3, 1, 2], [1, 3, 0, 5], [2, 3, 1, 5], [1, 0, 2, 4, 5]]] }]

def before4 : List Claim := claims3.map (·.toClaim) ++ before3

def claims4 : List Proof := [
  { gone := [[4, 3, 2, 1]], known := [[3, 0, 1, 2]], no := [[0, 1, 2, 4, 5]], wide := true }]

def before5 : List Claim := claims4.map (·.toClaim) ++ before4

def claims5 : List Proof := [
  { gone := [[4, 3, 2, 1]], no := [[0, 1, 2, 4, 5]], wide := true, cuts := [[[0, 3, 1, 2], [1, 3, 0, 5],
     [2, 3, 1, 5]], [[3, 0, 1, 2]]] }]

def before6 : List Claim := claims5.map (·.toClaim) ++ before5

def claims6 : List Proof := [
  { gone := [], no := [[0, 1, 3, 4, 2]], more := [[0, 1, 2, 4, 5], [0, 1, 3, 4, 5]], wide := true }]

def before7 : List Claim := claims6.map (·.toClaim) ++ before6

def claims7 : List Proof := [
  { gone := [[4, 3, 2, 1]], no := [[1, 0, 4, 5, 2]], more := [[0, 1, 2, 4, 5], [0, 1, 3, 4, 5]],
      pick := [([4, 3, 2, 1], 4)], certs := 3 },
  { gone := [[4, 3, 2, 1]], no := [[1, 0, 3, 5, 2]], more := [[0, 1, 2, 4, 5], [0, 1, 3, 4, 5], [1, 0, 4, 5, 2],
     [3, 0, 1, 5, 4]], pick := [([4, 3, 2, 1], 4)], certs := 3 },
  { gone := [], known := [[1, 0, 3, 5, 2]], more := [[0, 1, 2, 4, 5], [0, 1, 3, 4, 2], [0, 1, 3, 4, 5],
     [3, 1, 2, 4, 5]], wide := true },
  { gone := [], known := [[0, 1, 2, 3, 4]], more := [[0, 1, 2, 4, 5], [0, 1, 3, 4, 2], [0, 1, 3, 4, 5],
     [3, 1, 2, 4, 5]], less := [[1, 0, 3, 5, 2], [3, 0, 2, 5, 4]], wide := true }]

def before8 : List Claim := claims7.map (·.toClaim) ++ before7

def claims8 : List Proof := [
  { gone := [[3, 2, 1, 0], [4, 2, 1, 0]], known := [[0, 1, 4, 5, 3], [0, 2, 4, 5, 3]], pick := [([4, 2, 1, 0], 4)],
      certs := 3 }]

def before9 : List Claim := claims8.map (·.toClaim) ++ before8

def claims9 : List Proof := [
  { gone := [[3, 2, 1, 0], [4, 3, 2, 1]], known := [[0, 1, 4, 5, 2], [0, 1, 4, 5, 3], [0, 2, 4, 5, 3]],
      pick := [([4, 3, 2, 1], 4)], certs := 3 }]

def before10 : List Claim := claims9.map (·.toClaim) ++ before9

def claims10 : List Proof := [
  { gone := [[4, 2, 1, 0], [4, 3, 2, 1]], known := [[0, 1, 3, 5, 2], [0, 1, 4, 5, 3], [0, 2, 4, 5, 3]],
      pick := [([4, 2, 1, 0], 2)], certs := 3 },
  { gone := [[4, 3, 1, 0], [4, 3, 2, 1]], known := [[0, 1, 3, 5, 2], [0, 1, 4, 5, 2], [0, 2, 4, 5, 3]],
      pick := [([4, 3, 1, 0], 1)], certs := 3 }]

def before11 : List Claim := claims10.map (·.toClaim) ++ before10

def claims11 : List Proof := [
  { gone := [[4, 3, 2, 0], [4, 3, 2, 1]], known := [[0, 1, 3, 5, 2], [0, 1, 4, 5, 2], [0, 1, 4, 5, 3]],
      pick := [([4, 3, 2, 0], 2)], certs := 3 }]

def before12 : List Claim := claims11.map (·.toClaim) ++ before11

def claims12 : List Proof := [
  { gone := [[3, 2, 1, 0]], known := [[4, 1, 2, 5, 0], [0, 2, 1, 4], [4, 5, 2, 1, 0]], wide := true }]

def before13 : List Claim := claims12.map (·.toClaim) ++ before12

def claims13 : List Proof := [
  { gone := [[3, 2, 1, 0]], known := [[4, 5, 2, 1, 0]], wide := true, cuts := [[[4, 1, 2, 5, 0], [0, 2, 1, 4]]] },
  { gone := [], no := [[3, 4, 2, 1, 0], [5, 4, 3, 1, 2]], more := [[0, 1, 2, 4, 5], [0, 1, 3, 4, 2], [3, 1, 2, 4, 5]],
      wide := true }]

def before14 : List Claim := claims13.map (·.toClaim) ++ before13

end Cleap.Tests.REP126
