import Cleap.Bridge.REP184Forced
import Cleap.Bridge.REP184Short
import Cleap.Tests.REP94Four
import Cleap.Tests.REP110Data

/-!
# Cleap.Tests.REP184Faces: what the checks of step REP184 are about

doc/TASK-LEAN-AFTER-1508.md (#1570), "REP184"; results in doc/reports/REPORT-REP184.md. The seven fields are 0 to 6, in
the order of the pairs. A tight face, without the field `x`, has one of step REP74's six tables with its fields in this
order.

* `low`: the tails of such a table without the last field. `check`: one of the searches for a face without the last
  field.
* `Hint`, `clash`: two tails that can't both be there, because they serve one demand of a tight face. So their tables
  don't fit.
-/

namespace Cleap.Tests.REP184

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Reuse
open Absent (Word)
open Cleap.Tests.REP110 (S₆)
open Cleap.Tests.REP74 (six)

set_option Elab.async false
set_option maxRecDepth 100000

/-- The tails of table `b` for the face without `x` that lack the last field too. -/
def low (x b : Nat) : List Word := ((List.range 326).map (Absent.Kind.word six 6 x b)).filter fun w => !w.any
    (Nat.beq 6)

/-- A tail from its number: the digits 1 to 6 to base 8 are its fields. -/
def spell : Nat → Nat → Word
  | 0, _ => []
  | k + 1, n => bif Nat.beq n 0 then [] else Nat.pred (Nat.land n 7) :: spell k (Nat.shiftRight n 3)

/-- One check: tables without the last field, beside the spare tail `s`, that have the tails `known`. -/
def check (s : Word) (known : List Word) (U : Option (List Word)) (p : Quiet.Share) : Bool :=
  Quiet.forced S₆ (S₆.masks 11) (S₆.rows 11) FieldsEnv.Single.sure [s] known U [(s, 1)] p

/-! ## Tables that don't fit -/

/-- Two tails `u` and `v` without the field `t`, which are the same without `m`. -/
structure Hint where
  t : Nat
  m : Nat
  u : Word
  v : Word

def Hint.ok (h : Hint) : Bool :=
  !h.u.any (Nat.beq h.t) && !h.v.any (Nat.beq h.t) && !Nat.beq h.m h.t && Nat.ble h.m 6 && Absent.same
      (Absent.era h.m h.u) (Absent.era h.m h.v) &&
    !Absent.same h.u h.v

/-- Whether `w` is a tail of table `b` for the face without `x`. -/
def inFace (x b : Nat) (w : Word) : Bool := (List.range 326).any fun i => Absent.same (Absent.Kind.word six 6 x b i) w

/-- Table `b` without `x` has the first tail of the hint, and table `c` without `y` the second. -/
def clash (x b y c : Nat) (h : Hint) : Bool :=
    (Nat.beq h.t x || Nat.beq h.t y) && h.ok && inFace x b h.u && inFace y c h.v

/-- The list has a hint for the tables `b` and `c`. -/
def listed (hs : List (Nat × Nat × Hint)) (ok : Hint → Bool) (b c : Nat) : Bool :=
  hs.any fun e => Nat.beq e.1 b && Nat.beq e.2.1 c && ok e.2.2

end Cleap.Tests.REP184
