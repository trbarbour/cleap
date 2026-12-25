import Cleap.Tests.REP29Pairs

/-!
# Cleap.Tests.REP29Deep: two fields before the result (step REP29)

doc/TASK-LEAN-AFTER-588.md; results in doc/reports/REPORT-REP29.md. Pieces that only an order with two fields before the
result tells apart. They have seven and eight choices on a path, so the kernel takes about 45 seconds; hence a module of
their own.
-/

namespace Cleap.Tests.REP29Three

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Tests.TraceCount (Bit)
open Cleap.Tests.REP27Env (toss Fields)

/-- Once `a` and `b` are known, `c; false` against `false`. -/
def pairOne (r : Roles) : Piece := first r.a (first r.b (thenDo r.c no) no) (last r.b (thenDo r.c no) no)
def pairTwo (r : Roles) : Piece := last r.a (first r.b (thenDo r.c no) no) (last r.b (thenDo r.c no) no)

theorem only_ab_y : OnlyBy ([x₁, x₂], []) coins (pairOne .abc) (pairTwo .abc) := onlyBy_sound (by decide +kernel)
theorem only_ac_y : OnlyBy ([x₁, x₃], []) coins (pairOne .acb) (pairTwo .acb) := onlyBy_sound (by decide +kernel)
theorem only_bc_y : OnlyBy ([x₂, x₃], []) coins (pairOne .cab) (pairTwo .cab) := onlyBy_sound (by decide +kernel)

/-- Once `a` and `b` are known, `c` is asked for before a toss, or after it. -/
def tossOne (r : Roles) : Piece := thenDo r.c (thenDo toss no)
def tossTwo (r : Roles) : Piece := thenDo toss (thenDo r.c no)
def moreOne (r : Roles) : Piece := first r.a (first r.b (tossOne r) (tossTwo r)) (last r.b (tossOne r) (tossTwo r))
def moreTwo (r : Roles) : Piece := last r.a (first r.b (tossOne r) (tossTwo r)) (last r.b (tossOne r) (tossTwo r))
/-- The coin of `c` shows. -/
def shown (r : Roles) : Tm [] Fields := r.env (waits toss) (waits toss) toss

theorem only_ab_y_c : OnlyBy ([x₁, x₂], [x₃]) (shown .abc) (moreOne .abc) (moreTwo .abc) :=
  onlyBy_sound (by decide +kernel)
theorem only_ac_y_b : OnlyBy ([x₁, x₃], [x₂]) (shown .acb) (moreOne .acb) (moreTwo .acb) :=
  onlyBy_sound (by decide +kernel)
theorem only_bc_y_a : OnlyBy ([x₂, x₃], [x₁]) (shown .cab) (moreOne .cab) (moreTwo .cab) :=
  onlyBy_sound (by decide +kernel)
end Cleap.Tests.REP29Three
