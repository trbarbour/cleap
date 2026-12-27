import Cleap.Bridge.REP71One
import Cleap.Tests.REP61Six

/-!
# Cleap.Tests.REP71Extra: the one extra list of tables with one tail too many (step REP71)

doc/TASK-LEAN-AFTER-867.md; results in doc/reports/REPORT-REP71.md. This module uses `Cleap.Bridge.REP71One` as another
study would.

* **`seven`** (an importing client): 1,958 tails for seven fields that meet the condition of step REP46 have exactly one
  extra list. If there are no 1,957 that meet it, the extra list isn't among them, or it is empty.
* `any_word`: for four fields, every list occurs as the extra one, the empty one and those with all fields included.
* `absent`, `empty_only`: tables for four fields of the two cases that are left, neither of them a tight table and one
  more tail.
* `cycle`: with three fields there is a table whose extra lists agree in pairs and fit no list. `two_fit`: with two
  fields two lists have the same parts.
* `disagree`: lists that aren't the extra lists of any table. `twice`, `repeated`: a tail listed twice, and a field
  asked for twice in one tail. `count_example`: the number `|v| + 2`.
-/

namespace Cleap.Tests.REP71Extra

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Extra
open Cleap.Tests.REP61Six (a b c d four four_tight four_digits)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Seven fields -/

theorem seven_digits : (digits 7).Nodup ∧ 4 ≤ (digits 7).length := ⟨List.nodup_finRange 7, by decide⟩

/-- **Seven fields and 1,958 tails, whatever they are.** Cleaned, they have one extra list `w`: without any field `m`
they are the 1,957 lists over the other fields, and `w` without `m` once more. If no 1,957 tails are enough, `w` isn't
one of them, or it is the empty tail. -/
theorem seven {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) (hl : ws.length = 1958) :
    let vs := ws.map (clean (digits 7))
    let w := extra vs (digits 7)
    (∀ m, (vs.map (without m)).Perm (without m w :: targets (digits 7) m)) ∧
      ((∀ us : List (List (Fin 7)), us.length = 1957 → ¬ Passes us (wanted (digits 7)) (digits 7)) →
        (w ∉ vs ∨ w = []) ∧ vs.Nodup) := by
  have hv := clean_oneMore h (hl.trans (by decide +kernel))
  refine ⟨fun m => (hv.extra_only seven_digits.1 seven_digits.2 _).mpr rfl m (List.mem_finRange m), fun no => ?_⟩
  refine hv.two_cases seven_digits.1 seven_digits.2 fun us ht => ?_
  obtain ⟨hp, hs⟩ := (tight_iff seven_digits.1 (by decide)).mp ht
  exact no us (Nat.le_antisymm (Nat.le_trans hs (by decide +kernel)) (Nat.le_trans (by decide +kernel)
    (hp.length seven_digits.1))) hp

/-! ## Four fields -/

/-- The condition, checked. -/
theorem oneMore_of {n : Nat} {ws : List (List (Fin n))} (h : passes ws (wanted (digits n)) (digits n) = true)
    (hl : ws.length = low (digits n).length + 1) (hn : ∀ w ∈ ws, w.Nodup) : OneMore ws (digits n) :=
  ⟨passes_iff.mp h, hl, hn, fun _ _ x _ => List.mem_finRange x⟩

/-- **Every list occurs as an extra one.** -/
theorem any_word (w : List (Fin 4)) (h : w.Nodup) : extra (w :: four) (digits 4) = w :=
  (tight_extra four_tight four_digits.1 (by decide) h fun x _ => List.mem_finRange x).2

/-- The same by computing, with no field, one, all of them, and a tail that is there already. -/
theorem computed : extra ([] :: four) (digits 4) = [] ∧ extra ([d] :: four) (digits 4) = [d] ∧
    extra ([c, a, d, b] :: four) (digits 4) = [c, a, d, b] ∧ extra (four ++ [[c, b]]) (digits 4) = [c, b] := by
  decide +kernel

/-- A table whose extra list isn't in it. -/
abbrev without_abc : List (List (Fin 4)) := [[], [a, b], [a, c], [a, d], [b, c], [b, a, c], [c, a, b], [b, d],
  [d, b, a], [c, d], [d, c, a], [a, b, d, c], [a, c, d, b], [d, a, b, c], [d, c, b], [b, c, a, d], [c, b, d, a]]

/-- **The first case that is left**: `a, b, c` is the extra list, and no tail. So no tail can be left out. -/
theorem absent : OneMore without_abc (digits 4) ∧ extra without_abc (digits 4) = [a, b, c] ∧ [a, b, c] ∉ without_abc :=
  ⟨oneMore_of (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- A table whose other tails do without the empty one. -/
abbrev with_empty : List (List (Fin 4)) := [[], [a], [b], [c], [d], [a, b, c], [c, b, a], [a, b, d], [d, b, a],
  [c, b, d], [d, b, c], [a, c, d], [d, c, a], [b, c, a, d], [b, d, a, c], [c, d, a, b], [a, d, c, b]]

/-- **The second case that is left**: the extra list is the empty tail. Without it the condition fails, as the result
alone has no test. -/
theorem empty_only : OneMore with_empty (digits 4) ∧ extra with_empty (digits 4) = [] ∧ with_empty.Nodup ∧
    ¬ Passes (with_empty.erase []) (wanted (digits 4)) (digits 4) :=
  ⟨oneMore_of (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel,
    fun h => absurd h.1 (by decide +kernel)⟩

/-! ## Fewer fields -/

abbrev x : Fin 3 := 0
abbrev y : Fin 3 := 1
abbrev z : Fin 3 := 2

/-- **Three fields aren't enough.** This table has one tail too many. Its extra lists are `y, z` without `x`, then
`z, x` and `x, y`. Any two agree, and no list has these three parts. What `glue` gives fits two of them only. -/
theorem cycle : let ws := [[], [x, y], [x, z], [y, z], [y, z, x], [z, x, y]]
    OneMore ws (digits 3) ∧ (surplus ws x = [y, z] ∧ surplus ws y = [z, x] ∧ surplus ws z = [x, y]) ∧
      Parts (surplus ws) (digits 3) ∧ ¬ ∃ w, ∀ m, without m w = surplus ws m := by
  have h : OneMore [[], [x, y], [x, z], [y, z], [y, z, x], [z, x, y]] (digits 3) :=
    oneMore_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : (surplus [[], [x, y], [x, z], [y, z], [y, z, x], [z, x, y]] x = [y, z]) ∧
      (surplus [[], [x, y], [x, z], [y, z], [y, z, x], [z, x, y]] y = [z, x]) ∧
      surplus [[], [x, y], [x, z], [y, z], [y, z, x], [z, x, y]] z = [x, y] := by decide +kernel
  refine ⟨h, e, h.surplus_agree (List.nodup_finRange 3) (by decide), fun ⟨w, hw⟩ => ?_⟩
  -- `w` would be without repetitions, so it would be one of 16 lists.
  have hd : w.Nodup := nodup_of_two (m := x) (m' := y) (by decide) (by rw [hw, e.1]; decide) (by rw [hw, e.2.1]; decide)
  have hm : w ∈ seqs (digits 3) 3 := mem_seqs_of hd (fun v _ => List.mem_finRange v)
    (length_le_of_nodup (xs := digits 3) hd fun v _ => List.mem_finRange v)
  have no : ∀ w ∈ seqs (digits 3) 3, ¬ (without x w = [y, z] ∧ without y w = [z, x] ∧ without z w = [x, y]) := by
    decide +kernel
  exact no w hm ⟨(hw x).trans e.1, (hw y).trans e.2.1, (hw z).trans e.2.2⟩

/-- **With two fields** the parts don't tell the list. -/
theorem two_fit : (∀ m, without m [(0 : Fin 2), 1] = without m [1, 0]) ∧ [(0 : Fin 2), 1] ≠ [1, 0] := by decide

/-! ## Controls -/

/-- Lists that put `b` and `c` in two orders. No list has these parts, so no table has these extra lists. -/
def crossed : Fin 4 → List (Fin 4) := fun m =>
  if m = a then [b, c] else if m = b then [c] else if m = c then [b] else [c, b]

theorem disagree : without d (crossed a) ≠ without a (crossed d) ∧ ¬ Parts crossed (digits 4) ∧
    ¬ ∃ ws, OneMore ws (digits 4) ∧ ∀ m, surplus ws m = crossed m := by
  have h : without d (crossed a) ≠ without a (crossed d) := by decide
  have no : ¬ Parts crossed (digits 4) := fun p => h (p.agree a (by decide) d (by decide) (by decide))
  refine ⟨h, no, fun ⟨ws, hw, e⟩ => no ?_⟩
  exact (funext e : surplus ws = crossed) ▸ hw.surplus_agree four_digits.1 four_digits.2

/-- **A tail that is listed twice** is the extra list, and without one of the two the table is tight. -/
theorem twice : let ws := [c, b] :: four
    ws.count [c, b] = 2 ∧ extra ws (digits 4) = [c, b] ∧ Tight (ws.erase [c, b]) (digits 4) :=
  ⟨by decide +kernel, any_word _ (by decide), by
    rw [List.erase_cons_head]; exact four_tight⟩

/-- **A tail that asks for a field twice.** Without `b` it is no list over the other fields without repetitions, so the
statements need the tails to be cleaned. Then the extra list is `a`. -/
theorem repeated : let ws := [a, a] :: four
    Passes ws (wanted (digits 4)) (digits 4) ∧ without b [a, a] ∉ targets (digits 4) b ∧
      OneMore (ws.map (clean (digits 4))) (digits 4) ∧ extra (ws.map (clean (digits 4))) (digits 4) = [a] := by
  have h : Passes ([a, a] :: four) (wanted (digits 4)) (digits 4) := passes_iff.mp (by decide +kernel)
  exact ⟨h, by decide +kernel, clean_oneMore h (by decide +kernel), by decide +kernel⟩

/-- One tail more than that is out of reach: two lists are left over, and `surplus` shows one. -/
theorem two_more : ¬ OneMore ([a] :: [b] :: four) (digits 4) := fun h => absurd h.size (by decide +kernel)

/-- The list `c` without `a` and `b` comes from `c` itself, `b, c` and `c, b`. -/
theorem count_example : (((targets (digits 4) a).filter fun u => without b u == [c]) = [[b, c], [c], [c, b]]) ∧
    ((targets (digits 4) a).map (without b)).count [c] = 3 ∧
    ((targets (digits 4) b).map (without a)).count [c] = 3 := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP71Extra.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Extra.glue_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms glue_fits
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Extra.targets_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms targets_count
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Extra.tight_extra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tight_extra
/-- info: 'Cleap.Tests.REP71Extra.cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cycle

end Cleap.Tests.REP71Extra
