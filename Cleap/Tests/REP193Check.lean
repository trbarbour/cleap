import Cleap.Bridge.REP191Pair
import Cleap.Tests.REP192Search

/-!
# Cleap.Tests.REP193Check: what a certificate for two absent lists of four fields says (step REP193)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP193"; results in doc/reports/REPORT-REP193.md. The fields are `0` to `5`. A table lacks
`0, 1, 2, 3` and one other list of four fields. The search is step REP192's `Full.refutes`, and so are the words. The certificates are in
the modules `REP193Search0` to `REP193Search5`.
-/

namespace Cleap.Tests.REP193

open Cleap.Trace.Obs.FieldsEnv Reuse Open
open Absent (Word)
open Two (Refuted)
open REP150 (S₆ good₆)
open REP192 (wordOf words_at unpack)

/-- The other absent list, and a certificate. -/
abbrev Case := Word × List Nat

/-- **Are these lists of different fields, and do their certificates refute them?** -/
noncomputable def right (l : List Case) : Bool := l.all fun c =>
  decide c.1.Nodup && (c.1.all (Nat.blt · 6) && Full.refutes S₆ wordOf [0, 1, 2, 3] c.1 (unpack c.2))

/-- **Then no table for six fields lacks just `0, 1, 2, 3` and one of them.** -/
theorem right_sound {l : List Case} (h : right l = true) : ∀ c ∈ l, Refuted 4 c.1 := fun c hc ws S => by
  obtain ⟨n, h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h c hc)
  obtain ⟨o, h⟩ := Bool.and_eq_true_iff.mp h
  exact Full.refutes_sound good₆ (by decide) S words_at (by decide) (of_decide_eq_true n) (by decide)
    (fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp o x hx))) (by decide) h

end Cleap.Tests.REP193
