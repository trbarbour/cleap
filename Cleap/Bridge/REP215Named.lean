import Cleap.Bridge.REP203Three

/-!
# Cleap.Bridge.REP215Named: one of each class is enough, with any number of new fields (step REP215)

doc/trace/REP215.md; results in doc/reports/REPORT-REP215.md. `Three.never_of` of step REP203 allows one field beside those of the
first list. Here the second and the third list may bring any fields, so the place of a shared field comes into play before
the new ones have names.

* `some_ a b n`: the lists with `b` fields, `n` of them among the `a` fields of the first list.
* `named`: whether each choice of such lists, in the names that it gives itself, is a turn of one of `ks`.
* `crowded`, **`crowded_sound`**: a demand that all three lists serve needs four words, and the lists take some of the few there are. So
  a list that is absent twice can be refuted by counting, where `Full.Any.refutes` gives no answer.
* **`never_named`**: then `Three.Never` follows from a refutation of each of `ks`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.REP215

open Absent (Word)
open Two (common)
open Three

/-- The lists of `b` of the six fields, `n` of them among the first `a`. -/
def some_ (a b n : Nat) : List Word :=
  (seqs (List.range 6) b).filter fun w => Nat.beq w.length b && Nat.beq (common (List.range a) w) n

/-- **Whether each choice of the second and the third list is a turn of one of `ks`**, in the names that it gives. -/
def named (a b c n m : Nat) (s : List Nat) (ks : List (Word × Word)) : Bool :=
  (fun ts => (some_ a b n).all fun q => (some_ a c m).all fun r =>
    !decide (shape (List.range a) q r = a :: b :: c :: n :: m :: s) || ts.contains (label (List.range a, q, r)))
      (ks.flatMap (turns a))

/-- Whether these are lists of different fields. -/
def clean (ks : List (Word × Word)) : Bool :=
  ks.all fun k => decide (k.1.Nodup ∧ k.2.Nodup) && (k.1 ++ k.2).all (Nat.blt · 6)

/-- Whether the demand of `x` at `u` needs more words than there are beside the three lists. -/
def crowded (a : Nat) (q r : Word) (x : Nat) (u : Word) : Bool :=
  Nat.blt x 6 && decide u.Nodup && (u.all fun z => Nat.blt z 6 && !Nat.beq z x) &&
    Nat.blt ((seqs (List.range 6) 6).filter fun w => decide (without x w = u) && !decide (w ∈ [List.range a, q, r])).length
      (1 + serving x u [List.range a, q, r])

/-- **Then no table lacks just these three.** -/
theorem crowded_sound {a x : Nat} {q r u : Word} (h : crowded a q r x u = true) : Refuted a q r := fun ws S => by
  obtain ⟨h, few⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, ou⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hx, nu⟩ := Bool.and_eq_true_iff.mp h
  have quota := S.quota x (List.mem_range.mpr (Nat.blt_eq.mp hx)) u (of_decide_eq_true nu) fun z hz => by
    obtain ⟨l, n⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ou z hz)
    refine ⟨List.mem_range.mpr (Nat.blt_eq.mp l), fun e => ?_⟩
    rw [e, Nat.beq_refl] at n; cases n
  have le := length_le_of_nodup (l := ws.filter fun v => decide (without x v = u))
    (xs := (seqs (List.range 6) 6).filter fun w => decide (without x w = u) && !decide (w ∈ [List.range a, q, r]))
    (S.distinct.sublist List.filter_sublist) fun v hv => by
      obtain ⟨hv, e⟩ := List.mem_filter.mp hv
      have nv := S.nodup v hv
      have lv := length_le_of_nodup nv (S.over v hv)
      rw [List.length_range] at lv
      refine List.mem_filter.mpr ⟨mem_seqs_of nv (S.over v hv) lv, Bool.and_eq_true_iff.mpr ⟨e, ?_⟩⟩
      rw [decide_eq_false fun g => S.absent v g hv]; rfl
  have few := Nat.blt_eq.mp few
  have quota : (ws.filter fun v => decide (without x v = u)).length = 1 + serving x u [List.range a, q, r] := quota
  rw [quota] at le
  exact absurd (Nat.lt_of_lt_of_le few le) (Nat.lt_irrefl _)

/-- **The choice is refuted**, if one of its class is. -/
theorem named_sound {a b c n m : Nat} {s : List Nat} {ks : List (Word × Word)} (ha : a ≤ 6) (f : clean ks = true)
    (h : named a b c n m s ks = true) (no : ∀ k ∈ ks, Refuted a k.1 k.2) {q r : Word} (nq : q.Nodup) (nr : r.Nodup)
    (lt : ∀ x ∈ q ++ r, x < 6) (sh : shape (List.range a) q r = a :: b :: c :: n :: m :: s) : Refuted a q r := fun ws T => by
  have oq : ∀ x ∈ q, x ∈ List.range 6 := fun x h => List.mem_range.mpr (lt x (List.mem_append_left _ h))
  have or : ∀ x ∈ r, x ∈ List.range 6 := fun x h => List.mem_range.mpr (lt x (List.mem_append_right _ h))
  have oa : ∀ x ∈ List.range a, x ∈ List.range 6 := fun x h =>
    List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp h) ha)
  have mem {l : Word} {k i : Nat} (nl : l.Nodup) (ol : ∀ x ∈ l, x ∈ List.range 6) (hl : l.length = k)
      (hc : common (List.range a) l = i) : l ∈ some_ a k i :=
    List.mem_filter.mpr ⟨mem_seqs_of nl ol (Nat.le_of_eq hl), by rw [hl, hc, Nat.beq_refl, Nat.beq_refl]; rfl⟩
  have t₁ := (List.cons.inj sh).2
  have t₂ := (List.cons.inj t₁).2
  have t₃ := (List.cons.inj t₂).2
  have t₄ := (List.cons.inj t₃).2
  have h := List.all_eq_true.mp (List.all_eq_true.mp h q (mem nq oq (List.cons.inj t₁).1 (List.cons.inj t₃).1)) r
    (mem nr or (List.cons.inj t₂).1 (List.cons.inj t₄).1)
  rw [decide_eq_true sh, Bool.not_true, Bool.false_or] at h
  obtain ⟨k, hk, ht⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp h)
  obtain ⟨d, o⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp f k hk)
  have d := of_decide_eq_true d
  have o := fun x hx => Nat.blt_eq.mp (List.all_eq_true.mp o x hx)
  have R := (no k hk).of_turn ha d.1 d.2 (fun x h => o x (List.mem_append_left _ h)) (fun x h => o x (List.mem_append_right _ h)) ht
  -- the names once more, now from the numbers
  obtain ⟨⟨_, U⟩, _⟩ := to_names T (Absent.range_nodup 6) (Absent.range_nodup _) nq nr oa oq or
  rw [List.length_range, List.length_range] at U
  exact R _ U

/-- **From one refutation for each class to tables for any six fields.** -/
theorem never_named {a b c n m : Nat} {s : List Nat} {ks : List (Word × Word)} (ha : a ≤ 6) (f : clean ks = true)
    (h : named a b c n m s ks = true) (no : ∀ k ∈ ks, Refuted a k.1 k.2) : Never (a :: b :: c :: n :: m :: s) :=
  fun α _ ws xs p q r hx h₆ hp hq hr op oq or S e => by
  obtain ⟨⟨_, T⟩, _, nq, nr, lt, sh, _⟩ := to_names S hx hp hq hr op oq or
  rw [e] at sh
  obtain rfl : p.length = a := (List.cons.inj e).1
  rw [h₆] at T lt
  exact named_sound ha f h no nq nr lt sh _ T

end Cleap.Trace.Obs.FieldsEnv.REP215
