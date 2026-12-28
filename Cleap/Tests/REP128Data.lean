import Cleap.Bridge.REP128Open

/-!
# Cleap.Tests.REP128Data: the start of the search for lists of six fields (step REP128)

doc/TASK-LEAN-AFTER-1201.md; results in doc/reports/REPORT-REP128.md. The fields are `0` to `5`, by their places in the order
of the pairs. The words have their places in alphabetic order as numbers.

* `lists`: the lists to refute, one of each list and its mirror image. `sure`: the words that each table has.
* `check`: whether a certificate refutes some known sets. Its theorems are in `REP128One` to `REP128Five`.
-/

namespace Cleap.Tests.REP128

open Cleap.Trace.Obs.FieldsEnv Reuse

/-- The setup: all words of six letters. -/
def S₆ : Setup := setup 6 6 [326, 65, 16, 5, 2, 1] 1957

theorem good₆ : S₆.Good := setup_good (by decide +kernel)

/-- The lists to refute: a bit for each, at its number. -/
def lists : Nat :=
  0x10000000000008000800080000000400040004000000021002000210000000000000000000000042004200420000002908290021002000148414801080100008400840084000000420042004200000014a41484148010800a528a420a400a40012105010420042002908290021002000148414801080108005290521052004200294a29082900290014841484108010800a420a40084000000521052004200420014a514a414a414840a528a420a420a4205294521052005200294829082900290014a414841480148005294529452945294294a29482948290814a514a514a414a40a528a528a520a52052945294529442900

/-- The numbers of the words that each table has. -/
def sure : List Nat :=
  [0, 2, 720, 1046, 1372, 1698, 67, 1111, 1437, 1763, 132, 1502, 1828, 197, 1893, 262, 393, 1127, 1453, 1779, 458, 1518,
  1844, 523, 1909, 588, 784, 1534, 1860, 849, 1925, 914, 1175, 1941, 1240, 1566]

/-- A list of numbers, cut after each 0. -/
def cut : List Nat → List Nat → List (List Nat)
  | [], _ => []
  | x :: xs, l => bif Nat.beq x 0 then l.reverse :: cut xs [] else cut xs (x :: l)

/-- Whether the certificate refutes the known sets, each with the words `sure`, for all of the lists. -/
noncomputable def check (starts steps : List Nat) : Bool := Open.refuted S₆ 11 .leaf lists sure (cut starts []) steps

end Cleap.Tests.REP128
