import Cleap.Bridge.REP100Two
import Cleap.Tests.REP61Six
import Cleap.Tests.REP83Six
import Cleap.Tests.REP84Supports

/-!
# Cleap.Tests.REP100Cases: two tails too many, and the cases that are left (step REP100)

doc/TASK-LEAN-AFTER-976.md; results in doc/reports/REPORT-REP100.md. This module uses `Cleap.Bridge.REP100Two` as another
study would.

* **`seven`** (an importing client): any 1,959 tails for seven fields that meet the condition of step REP46. Two lists account
  for the surplus, they say which faces are tight, and one of three cases holds. `seven_settled`: if 1,958 tails are never
  enough, two cases are left.
* **`apart`, `same`, `empty`**: tables for five fields in which no tail can be left out. Both lists are absent and differ; both
  are absent and the same; one is the empty tail and the other is absent. So none of the cases is void for five fields.
* `copies`: one tail twice more, for six fields. The two lists are the same, and a copy can go.
* **`six_fails`**: a table for six fields whose surplus comes from no two lists. So seven can't be made less.
* `wrong_lists`, `cut`: other lists, and a table that lacks a tail, are refused.
-/

namespace Cleap.Tests.REP100Cases

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.FieldsEnv.Extra (OneMore extra clean)
open Cleap.Tests.REP84Supports (uses uses_perm)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Seven fields -/

/-- **Seven fields and 1,959 tails, whatever they are.** `vs` are the tails without repetitions. -/
theorem seven {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) (hl : ws.length = 1959) :
    let vs := ws.map (clean (digits 7))
    ∃ p q : List (Fin 7), p.Nodup ∧ q.Nodup ∧ Surplus vs (digits 7) [p, q] ∧
      (∀ x, Tight (keep (without x (digits 7)) vs) (without x (digits 7)) ↔ x ∈ p ∧ x ∈ q) ∧
      ((∃ v ∈ vs, (v = p ∨ v = q) ∧ OneMore (vs.erase v) (digits 7)) ∨
        (∀ v ∈ vs, ¬ Passes (vs.erase v) (wanted (digits 7)) (digits 7)) ∧ vs.Nodup ∧
          ((p ∉ vs ∧ q ∉ vs ∧ p ≠ [] ∧ q ≠ []) ∨ (p = [] ∧ q ∉ vs ∧ q ≠ []) ∨ (q = [] ∧ p ∉ vs ∧ p ≠ []))) := by
  have hn : (digits 7).Nodup := List.nodup_finRange 7
  have low₇ : low (digits 7).length = 1957 := by decide +kernel
  have t := clean_twoMore h (hl.trans (by rw [low₇]))
  obtain ⟨S, hp, hq⟩ := t.surplus hn (by decide)
  have h₂ : ∀ x : Fin 7, 2 ≤ (without x (digits 7)).length := by decide +kernel
  refine ⟨_, _, hp.1, hq.1, S, fun x => (face_tight S hn t.passes.1 (fun _ _ y _ => List.mem_finRange y) (h₂ x)).trans
    ⟨fun a => ⟨a _ List.mem_cons_self, a _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩, fun a r hr => ?_⟩,
    t.cases S hn (by decide)⟩
  rcases List.mem_cons.mp hr with e | hr
  · exact e ▸ a.1
  · exact List.mem_singleton.mp hr ▸ a.2

/-- **If 1,958 tails are never enough**, only the last two cases are left. The premise is all that is used of that bound. -/
theorem seven_settled (no : ∀ us : List (List (Fin 7)), ¬ OneMore us (digits 7)) {ws : List (List (Fin 7))}
    (h : Passes ws (wanted (digits 7)) (digits 7)) (hl : ws.length = 1959) : ∃ p q : List (Fin 7),
    Surplus (ws.map (clean (digits 7))) (digits 7) [p, q] ∧ (ws.map (clean (digits 7))).Nodup ∧
      p ∉ ws.map (clean (digits 7)) ∧ p ≠ [] ∧ (q = [] ∨ q ∉ ws.map (clean (digits 7)) ∧ q ≠ []) := by
  obtain ⟨p, q, _, _, S, _, ⟨v, _, _, o⟩ | ⟨_, hd, a | a | a⟩⟩ := seven h hl
  · exact (no _ o).elim
  · exact ⟨p, q, S, hd, a.1, a.2.2.1, .inr ⟨a.2.1, a.2.2.2⟩⟩
  · exact ⟨q, p, ⟨S.nodup, S.over, fun m hm => (S.all m hm).trans ((List.Perm.swap ..).append_right _)⟩, hd, a.2.1, a.2.2,
      .inl a.1⟩
  · exact ⟨p, q, S, hd, a.2.1, a.2.2, .inl a.1⟩

/-! ## Five fields: each case with no tail to spare -/

/-- A tail as a decimal number: the digit `1` is the field `0`, and `5` is the field `4`. `0` is the empty tail. -/
def spell : Nat → Nat → List (Fin 5) → List (Fin 5)
  | 0, _, w => w
  | k + 1, n, w => if n = 0 then w else spell k (n / 10) (⟨(n % 10 - 1) % 5, Nat.mod_lt _ (by decide)⟩ :: w)

def table (l : List Nat) : List (List (Fin 5)) := l.map (spell 5 · [])

/-- What is counted for each table: `rs` is its surplus. -/
def counts (ws rs : List (List (Fin 5))) : Bool := ws.all (fun w => decide w.Nodup) &&
  (digits 5).all fun m => uses (ws.map (without m)) (rs.map (without m) ++ Extra.targets (digits 5) m)

theorem counts_iff {ws rs : List (List (Fin 5))} (h : counts ws rs = true) : Surplus ws (digits 5) rs :=
  have ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  ⟨fun w hw => of_decide_eq_true (List.all_eq_true.mp h₁ w hw), fun _ _ x _ => List.mem_finRange x,
    fun m hm => uses_perm (List.all_eq_true.mp h₂ m hm)⟩

/-- **A table in which no tail can be left out.** Two tails more than the least number, and none twice. -/
structure Settled (ws : List (List (Fin 5))) (p q : List (Fin 5)) : Prop where
  two : TwoMore ws (digits 5)
  surplus : Surplus ws (digits 5) [p, q]
  needed : ∀ v ∈ ws, ¬ Passes (ws.erase v) (wanted (digits 5)) (digits 5)

theorem settled {ws : List (List (Fin 5))} {p q : List (Fin 5)} (h : counts ws [p, q] = true) (ho : [] ∈ ws)
    (hd : ws.Nodup) (a : (p ∉ ws ∧ q ∉ ws) ∨ (p = [] ∧ q ∉ ws) ∨ (p ∉ ws ∧ q = [])) : Settled ws p q := by
  have hn : (digits 5).Nodup := List.nodup_finRange 5
  have S := counts_iff h
  have t := S.twoMore hn (by decide) ho
  exact ⟨t, S, (settled_iff t S hn (by decide)).mpr ⟨hd, a⟩⟩

/- `scripts/rep100/tables.py` has the same tables, and says how they were found. Nothing here depends on that. -/

def apartTable : List (List (Fin 5)) := table [
  0, 21, 23, 24, 25, 31, 41, 43, 51, 53, 54, 132, 134, 135, 142, 145, 152, 213, 312, 342, 345, 352, 452, 1243, 1253,
  2154, 2314, 2351, 2435, 2451, 3154, 3215, 3241, 3254, 4123, 4125, 4153, 4253, 4321, 4351, 5123, 5124, 5143, 5234,
  5321, 5341, 5421, 5432, 12354, 13452, 14325, 15324, 15423, 21453, 23415, 25134, 25431, 31245, 34251, 35214, 35412,
  42135, 43152, 45132, 45231, 52413, 53142]

/-- **Both lists are absent, and they differ.** -/
theorem apart : Settled apartTable [2, 1, 0] [0, 1, 2] :=
  settled (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def sameTable : List (List (Fin 5)) := table [
  0, 12, 14, 24, 31, 32, 34, 35, 51, 52, 54, 153, 213, 215, 253, 413, 415, 421, 423, 425, 453, 1234, 1245, 1325, 1345,
  1432, 1542, 2345, 2351, 2431, 2541, 3152, 3154, 3214, 3254, 3412, 4351, 4352, 4512, 5123, 5143, 5214, 5243, 5321,
  5341, 5342, 12354, 12435, 13452, 14253, 15234, 21345, 21543, 23415, 24513, 25314, 31245, 34251, 35142, 35241, 41235,
  41532, 43215, 45231, 51324, 54213, 54312]

/-- **Both are absent, and they are the same list**, with all fields. So all faces are tight, and the table isn't. -/
theorem same : Settled sameTable [0, 1, 2, 3, 4] [0, 1, 2, 3, 4] :=
  settled (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def emptyTable : List (List (Fin 5)) := table [
  0, 1, 2, 3, 4, 5, 142, 143, 152, 153, 213, 241, 243, 251, 253, 312, 341, 342, 351, 352, 415, 425, 435, 514, 524, 534,
  1235, 1245, 1324, 1354, 2154, 2314, 2354, 3145, 3215, 3245, 4123, 4321, 4512, 4513, 4523, 5132, 5231, 5421, 5431,
  5432, 12435, 12534, 13425, 14532, 15423, 21345, 23415, 24531, 25413, 31524, 32514, 34521, 35412, 41352, 42153, 42351,
  43125, 51234, 52143, 53142, 53241]

/-- **One is the empty tail, and the other is absent.** -/
theorem empty : Settled emptyTable [] [0, 1, 2, 3, 4] :=
  settled (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Six fields -/

theorem six_digits : (digits 6).Nodup := List.nodup_finRange 6

/-- **The same tail twice more**: both lists are this tail, and no others are. One copy can go, and then the list is the extra
one of step REP71. -/
theorem copies {w : List (Fin 6)} (hw : w.Nodup) : let ws := w :: w :: REP53Six.six
    TwoMore ws (digits 6) ∧ (∀ p q, Surplus ws (digits 6) [p, q] → p = w ∧ q = w) ∧
      OneMore (ws.erase w) (digits 6) ∧ extra (ws.erase w) (digits 6) = w := by
  intro ws
  have over : ∀ x ∈ w, x ∈ digits 6 := fun x _ => List.mem_finRange x
  obtain ⟨S₀, ho⟩ := (tight_iff_none six_digits (by decide)).mp REP61Six.six_tight
  have S₁ := S₀.cons hw over
  have S := S₁.cons hw over
  have ho₁ : [] ∈ w :: REP53Six.six := List.mem_cons_of_mem _ ho
  have ho₂ : [] ∈ ws := List.mem_cons_of_mem _ ho₁
  have e : ws.erase w = w :: REP53Six.six := List.erase_cons_head ..
  refine ⟨S.twoMore six_digits (by decide) ho₂, fun p q h => ?_,
    e ▸ S₁.oneMore six_digits (by decide) ho₁⟩
  have u := surplus_unique h S six_digits (by decide)
  have mem : ∀ r ∈ [p, q], r = w := fun r hr => (List.mem_cons.mp (u.mem_iff.mp hr)).elim id List.mem_singleton.mp
  exact ⟨mem p List.mem_cons_self, mem q (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- **Six fields are too few.** Step REP83's table has two tails more than the least number. No tail can be left out, and no two
lists account for its surplus. -/
theorem six_fails : TwoMore REP83Six.big (digits 6) ∧
    (∀ v ∈ REP83Six.big, ¬ Passes (REP83Six.big.erase v) (wanted (digits 6)) (digits 6)) ∧
    ∀ p q, ¬ Surplus REP83Six.big (digits 6) [p, q] := by
  have pass := REP83Six.six.passes (ts := wanted (digits 6)) six_digits (by decide) fun _ h => (List.mem_filter.mp h).1
  refine ⟨⟨pass, REP83Six.big_length, REP83Six.six.nodup, REP83Six.six.over⟩, fun v hv a => ?_, fun p q S => ?_⟩
  · have hv' := REP83Six.big_needed.2 _ (fun _ => List.mem_of_mem_erase) a v hv
    exact (List.nodup_cons.mp ((Extra.take_out hv).nodup_iff.mp REP83Six.big_needed.1)).1 hv'
  · -- `p` would be in each pair of step REP83.
    refine REP83Six.none_fits p fun m hm => Left.times_pos.mp ?_
    have hu : without m p ∈ REP83Six.big.map (without m) := (S.all m hm).mem_iff.mpr List.mem_cons_self
    obtain ⟨w, hw, e⟩ := List.mem_map.mp hu
    have good : (without m p).Nodup ∧ ∀ x ∈ without m p, x ∈ digits 6 ∧ x ≠ m :=
      e ▸ ⟨(S.nodup w hw).sublist List.filter_sublist, fun x hx => ⟨List.mem_finRange x, (mem_without.mp hx).2⟩⟩
    have c := REP83Six.six.quota m hm _ good.1 good.2
    have two : 2 ≤ (REP83Six.big.map (without m)).count (without m p) := by
      rw [(S.all m hm).count_eq]
      show 2 ≤ (without m p :: without m q :: Extra.targets (digits 6) m).count (without m p)
      rw [List.count_cons_self]
      exact Nat.succ_le_succ (List.count_pos_iff.mpr (List.mem_cons_of_mem _ (Extra.mem_targets.mpr good)))
    have same : Left.times (without m p) (REP83Six.big.map (without m)) = (REP83Six.big.map (without m)).count (without m p) := by
      unfold Left.times
      rw [List.count, List.countP_eq_length_filter]
      exact congrArg List.length (List.filter_congr fun v _ =>
        Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans beq_iff_eq.symm))
    rw [← same, c] at two
    exact Nat.le_of_succ_le_succ two

/-! ## Controls -/

/-- Other lists, also one with the same fields in another order, or a table that lacks a tail. -/
theorem wrong_lists : counts apartTable [[0, 1, 2], [0, 1, 2]] = false ∧ counts apartTable [[2, 1, 0], [0, 2, 1]] = false ∧
    counts sameTable [[0, 1, 2, 3, 4]] = false := by decide +kernel

theorem cut : counts (apartTable.drop 1) [[2, 1, 0], [0, 1, 2]] = false ∧
    counts (apartTable.dropLast) [[2, 1, 0], [0, 1, 2]] = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.twoMore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.Surplus.twoMore
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.clean_twoMore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.clean_twoMore
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.TwoMore.spare_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.TwoMore.spare_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.TwoMore.spare_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.TwoMore.spare_word
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.TwoMore.parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.TwoMore.parts
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.TwoMore.surplus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.TwoMore.surplus
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.surplus_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.surplus_unique
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.erase_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.erase_twice
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.twice_extra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.twice_extra
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.both_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.both_empty
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.settled_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.settled_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.TwoMore.erase' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rest.TwoMore.erase
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.TwoMore.cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.TwoMore.cases
/-- info: 'Cleap.Tests.REP100Cases.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven
/-- info: 'Cleap.Tests.REP100Cases.seven_settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven_settled
/-- info: 'Cleap.Tests.REP100Cases.counts_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms counts_iff
/-- info: 'Cleap.Tests.REP100Cases.settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms settled
/-- info: 'Cleap.Tests.REP100Cases.apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms apart
/-- info: 'Cleap.Tests.REP100Cases.same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms same
/-- info: 'Cleap.Tests.REP100Cases.empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms empty
/-- info: 'Cleap.Tests.REP100Cases.six_digits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms six_digits
/-- info: 'Cleap.Tests.REP100Cases.copies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms copies
/-- info: 'Cleap.Tests.REP100Cases.six_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms six_fails
/-- info: 'Cleap.Tests.REP100Cases.wrong_lists' depends on axioms: [propext] -/
#guard_msgs in #print axioms wrong_lists
/-- info: 'Cleap.Tests.REP100Cases.cut' depends on axioms: [propext] -/
#guard_msgs in #print axioms cut

end Cleap.Tests.REP100Cases
