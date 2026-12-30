import Cleap.Tests.REP142Best
import Cleap.Tests.REP160Short
import Cleap.Tests.REP161Long
import Cleap.Tests.REP162Join

/-!
# Cleap.Tests.REP162Bound: seven fields need 6,400 orders (step REP162A)

doc/TASK-LEAN-AFTER-1379.md; results in doc/reports/REPORT-REP162A.md. Step REP162 proved the bound from two exclusions on six fields.
Steps REP160 and REP161 proved both. This module joins them, so nothing here has such a premise.

* `same_words`: the two sides define the words of an arrangement on their own. For all 107 arrangements they are the same words.
* **`short`**, **`long`**: the two exclusions, in the terms of steps REP158 and REP159.
* **`next_bound`**: any orders that decide equality for seven fields are 6,400 or more. `bounds`: and 6,427 are enough.
* `no_kind`: no table for seven fields has three extra lists. **`tails_bound`**: so any tails that pass for seven fields are 1,961 or more.
* Controls. `other_words`: with one digit changed the words are others. `wrong_side`: the short arrangement isn't one of the long ones.
-/

namespace Cleap.Tests.REP162A

set_option maxRecDepth 100000

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Cleap.Tests.REP63Seven

/-! ## The two exclusions -/

/-- **The same words on both sides**, for the short arrangement and the 106 long ones. -/
theorem same_words : ∀ c ∈ REP158.short :: REP159.codes, REP160.arranged c = REP158.words c := by decide +kernel

/-- **The same 106 arrangements.** -/
theorem same_codes : REP161.codes = REP159.codes := by decide +kernel

/-- **The first exclusion**, by step REP160. -/
theorem short : REP158.Excluded := fun ws h => same_words _ List.mem_cons_self ▸ REP160.short ws h

/-- **The second exclusion**, by step REP161. -/
theorem long : REP159.Excluded := fun c hc F h =>
  same_words c (List.mem_cons_of_mem _ hc) ▸ REP161.long c (same_codes ▸ hc) F h

/-! ## The bounds -/

/-- **No table for seven fields has three extra lists of any kind** (step REP140). -/
theorem no_kind {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q r : List α} (hx : xs.Nodup) (h₇ : xs.length = 7)
    (all : ∀ x, x ∈ xs) : ¬ Kind ws xs p q r :=
  REP162.no_kind short long hx h₇ all

/-- **No 1,960 tails are enough for seven fields.** -/
theorem not_enough {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) : ws.length ≠ 1960 := fun hl =>
  have ⟨_, _, _, k⟩ := REP138B.seven_kind h hl
  no_kind (List.nodup_finRange 7) List.length_finRange List.mem_finRange k

/-- **At least 1,961 tails**: fewer could be made 1,960 with empty ones. -/
theorem tails_bound {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) : 1961 ≤ ws.length :=
  Nat.lt_of_not_le fun l => not_enough (h.mono fun _ hw => List.mem_append_left (List.replicate (1960 - ws.length) []) hw) <| by
    rw [List.length_append, List.length_replicate, Nat.add_sub_cancel' l]

section
variable {c : Ty} (h : (Leaf.all c).length = 7)
include h

/-- **Seven fields need 6,400 orders.** -/
theorem next_bound {F : List (Order c)} (hd : Decides F) : 6400 ≤ F.length :=
  REP162.next_bound short long h hd

/-- **Between 6,400 and 6,427**: no fewer than 6,400 decide equality for seven fields, and some 6,427 do (step REP142). -/
theorem bounds : (∀ F : List (Order c), Decides F → 6400 ≤ F.length) ∧ ∃ F : List (Order c), Decides F ∧ F.length = 6427 :=
  ⟨fun _ => next_bound h, _, fun _ _ _ => (REP142Best.best_iff (Nat.le_of_eq h)).mp, REP142Best.best_count h⟩

end

/-! ## Controls -/

/-- **With one digit changed the words are others**, so the comparison sees the digits. -/
theorem other_words : REP160.arranged (REP158.short.set 1 0) ≠ REP158.words REP158.short := by decide +kernel

/-- **The short arrangement isn't one of the long ones**, so both exclusions are needed. -/
theorem wrong_side : REP158.short ∉ REP159.codes := by decide +kernel

end Cleap.Tests.REP162A

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP162A.same_words' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162A.same_words
/-- info: 'Cleap.Tests.REP162A.same_codes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162A.same_codes
/-- info: 'Cleap.Tests.REP162A.short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162A.short
/-- info: 'Cleap.Tests.REP162A.long' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162A.long
/-- info: 'Cleap.Tests.REP162A.no_kind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162A.no_kind
/-- info: 'Cleap.Tests.REP162A.not_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162A.not_enough
/-- info: 'Cleap.Tests.REP162A.tails_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162A.tails_bound
/-- info: 'Cleap.Tests.REP162A.next_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162A.next_bound
/-- info: 'Cleap.Tests.REP162A.bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162A.bounds
/-- info: 'Cleap.Tests.REP162A.other_words' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162A.other_words
/-- info: 'Cleap.Tests.REP162A.wrong_side' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP162A.wrong_side
