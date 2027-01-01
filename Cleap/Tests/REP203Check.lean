import Cleap.Bridge.REP203Full
import Cleap.Bridge.REP203Three
import Cleap.Tests.REP193Check

/-!
# Cleap.Tests.REP203Check: what a certificate for three absent lists says (step REP203)

doc/trace/REP203.md; results in doc/reports/REPORT-REP203.md. The fields are `0` to `5`. A table lacks `0, 1, …` and
two other lists. The search is
`Full.Any.refutes`, and the words are step REP192's. The certificates are in the modules `REP203Search0` to `REP203Search8`.
-/

namespace Cleap.Tests.REP203

open Cleap.Trace.Obs.FieldsEnv Reuse Open
open Absent (Word)
open Three (Refuted)
open REP150 (S₆ good₆)
open REP192 (wordOf words_at unpack)
open REP193 (rows leads walk_append)

/-- The second and the third absent list, and a certificate. -/
abbrev Case := Word × Word × List Nat

/-- The two lists. -/
def lists (c : Case) : Word × Word := (c.1, c.2.1)

/-- **Are these lists of different fields, and do their certificates refute them?** The first list is `0, 1, …` with `a` fields. -/
noncomputable def right (a : Nat) (l : List Case) : Bool := l.all fun c =>
  decide (c.1.Nodup ∧ c.2.1.Nodup) && ((c.1 ++ c.2.1).all (Nat.blt · 6) &&
    Full.Any.refutes S₆ wordOf [List.range a, c.1, c.2.1] (unpack c.2.2))

/-- The three lists are good ones. -/
theorem good {a : Nat} (ha : a ≤ 6) {q r : Word} (n : q.Nodup ∧ r.Nodup) (o : (q ++ r).all (Nat.blt · 6) = true) :
    ∀ g ∈ [List.range a, q, r], g.Nodup ∧ ∀ x ∈ g, x ∈ S₆.xs :=
  have o := fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp o x hx))
  List.forall_mem_cons.mpr ⟨⟨Absent.range_nodup a, fun _ h => List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp h) ha)⟩,
    List.forall_mem_cons.mpr ⟨⟨n.1, fun x h => o x (List.mem_append_left _ h)⟩,
      List.forall_mem_singleton.mpr ⟨n.2, fun x h => o x (List.mem_append_right _ h)⟩⟩⟩

/-- **Then no table for six fields lacks just these three lists.** -/
theorem right_sound {a : Nat} {l : List Case} (ha : a ≤ 6) (h : right a l = true) : ∀ k ∈ l.map lists, Refuted a k.1 k.2 :=
  fun k hk ws S => by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
  obtain ⟨n, h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h c hc)
  obtain ⟨o, h⟩ := Bool.and_eq_true_iff.mp h
  exact Full.Any.refutes_sound good₆ (by decide) S words_at (good ha (of_decide_eq_true n) o) (by decide) h

/-! ## A certificate in two parts -/

theorem tally_mono {k k' : Nat → Nat → Nat → Bool} (h : ∀ o t u, k o t u = true → k' o t u = true) : ∀ {es : List Nat} {o t u : Nat},
    Full.Any.tally k es o t u = true → Full.Any.tally k' es o t u = true
  | [], _, _, _ => h _ _ _
  | _ :: es, _, _, _ => tally_mono h (es := es)

/-- **Whether these steps lead from the first state to the states `goal`.** -/
noncomputable def begins (gone : List Word) (cs : List Nat) (goal : Full.Stack) : Bool :=
  Full.Any.tally (fun o t h => (Nat.beq (Nat.land h (Full.ones S₆.size)) 0).and (leads rows goal cs
    (Full.branch (Nat.xor o (Nat.land o (Full.ones S₆.size)))
      (Nat.xor (Full.ones (Nat.add S₆.size S₆.size)) (Nat.land o (Full.ones S₆.size)))
      (Nat.xor (Full.ones (Nat.add S₆.size S₆.size)) (Nat.land t (Full.ones S₆.size)))
      [Several.forced (fun n => Full.mask S₆ (wordOf n)) 0] .nil))) (gone.map (Full.mask S₆)) 0 0 0

/-- **Two parts refute the lists.** -/
theorem cut_sound {a : Nat} {q r : Word} {s : Full.Stack} {as bs : List Nat} (ha : a ≤ 6)
    (n : (decide (q.Nodup ∧ r.Nodup) && (q ++ r).all (Nat.blt · 6)) = true)
    (h₁ : begins [List.range a, q, r] as s = true) (h₂ : Full.walk rows bs s = true) : Refuted a q r := fun _ S => by
  obtain ⟨n, o⟩ := Bool.and_eq_true_iff.mp n
  refine Full.Any.refutes_sound good₆ (by decide) S words_at (good ha (of_decide_eq_true n) o) (by decide) (cs := as ++ bs)
    (tally_mono (fun o t u h => ?_) h₁)
  obtain ⟨h, l⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨h, walk_append h₂ l⟩

end Cleap.Tests.REP203
