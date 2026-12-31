import Cleap.Tests.REP147Four
import Cleap.Tests.REP150Six
import Cleap.Tests.REP152Tables

/-!
# Cleap.Tests.REP152Seven: three long lists that are lacking in turn (step REP152)

doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP152.md. A table for seven fields has three absent lists of four fields
or more, named along its pairs. Without a field that all lists have, the table is tight; without a field that two have, it lacks one
list. In both cases it is one of the 87 tables of `REP152Tables`.

* **`fit`**, **`joined`**: two of these faces are the same without both fields. The kernel tries all choices of seven faces that fit
  together in this way. In none of them is a face tight.
* **`exactly_one`**: so if no field is lacking in two of the lists, each is lacking in exactly one, and the lists have 14 fields together.
* **`total`**: 16 fields or less in any case. `sizes`: with steps REP147 and REP150, 11 triples of lengths are left of 23.
* Controls. `real`: the 87 tables are tables. `with_six`: with six faces, some can be tight. `five`: for five fields
  `exactly_one` is false. `lost_table`: a certificate without its table is refused.
-/

namespace Cleap.Tests.REP152

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Reuse Open.Learn Seven
open Absent (Word)
open REP150 (S₆ good₆)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Which tables fit together -/

/-- The words over five names, as words over six names without `c`: their numbers. -/
def cuts (c : Nat) : List Nat := (S₆.words.filter fun v => v.all (Nat.blt · 5)).map fun v => S₆.code (v.map (raise c))

/-- What is left of a table without a second field `c`. -/
noncomputable def key (n c : Nat) : Nat := pick n (cuts c)

/-- What is left of each table without a second field. -/
noncomputable def rows : List (Bool × List Nat) := nodes.map fun x => (x.1, (List.range 6).map (key x.2))

/-- The name of the field `c` without `a`. -/
def named (a c : Nat) : Nat := if c < a then c else c - 1

/-- Whether the faces `a` and `c` fit together: without both fields the two tables are the same. -/
def agree (a : Nat) (x : Bool × List Nat) (c : Nat) (y : Bool × List Nat) : Bool :=
  Nat.beq (x.2.getD (named a c) 0) (y.2.getD (named c a) 0)

/-- All choices for these faces that fit together, the last one first. -/
def joins (R : List (Bool × List Nat)) : List Nat → List (List (Nat × (Bool × List Nat)))
  | [] => [[]]
  | a :: as => (joins R as).flatMap fun ch => (R.filter fun x => ch.all fun y => agree a x y.1 y.2).map fun x => (a, x) :: ch

theorem mem_joins {R : List (Bool × List Nat)} {g : Nat → Bool × List Nat} : ∀ {as : List Nat}, as.Nodup → (∀ a ∈ as, g a ∈ R) →
    (∀ a ∈ as, ∀ c ∈ as, a ≠ c → agree a (g a) c (g c) = true) → (as.map fun a => (a, g a)) ∈ joins R as
  | [], _, _, _ => List.mem_singleton_self _
  | a :: as, hn, hR, hg => by
    obtain ⟨na, hn⟩ := List.nodup_cons.mp hn
    have ih := mem_joins hn (fun c h => hR c (.tail _ h)) fun c h d h' => hg c (.tail _ h) d (.tail _ h')
    refine List.mem_flatMap.mpr ⟨_, ih, List.mem_map.mpr ⟨g a, List.mem_filter.mpr ⟨hR a (.head _), ?_⟩, rfl⟩⟩
    refine List.all_eq_true.mpr fun y hy => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    exact hg a (.head _) c (.tail _ hc) fun e => na (e ▸ hc)

/-- The faces, the last one first. With this order few choices are left at each step. -/
def turnsOf : List Nat := [5, 2, 4, 1, 3, 6, 0]

/-- **If all seven faces fit together, none is tight.** -/
theorem joined : ((joins rows turnsOf).all fun ch => ch.all (·.2.1)) = true := by decide +kernel

/-! ## The faces of a table for seven fields -/

theorem pick_congr {β : Type} {n n' : Nat} {f f' : β → Nat} {l : List β} (h : ∀ v ∈ l, n.testBit (f v) = n'.testBit (f' v)) :
    pick n (l.map f) = pick n' (l.map f') := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [pick_bit, pick_bit, List.getElem?_map, List.getElem?_map]
  cases e : l[i]? with
  | none => rfl
  | some v => exact h v (List.mem_of_getElem? e)

/-- One of the tables for each of the first fields. -/
theorem each_of {β : Type} {P : Nat → β → Prop} (d : β) : ∀ {n : Nat}, (∀ a < n, ∃ x, P a x) → ∃ g : Nat → β, ∀ a < n, P a (g a)
  | 0, _ => ⟨fun _ => d, nofun⟩
  | n + 1, h => by
    obtain ⟨g, hg⟩ := each_of d fun a ha => h a (Nat.lt_succ_of_lt ha)
    obtain ⟨x, hx⟩ := h n (Nat.lt_succ_self n)
    refine ⟨fun a => if a = n then x else g a, fun a ha => ?_⟩
    by_cases e : a = n
    · show P a (if a = n then x else g a)
      rw [ite_eq_left e]; exact e ▸ hx
    · show P a (if a = n then x else g a)
      rw [ite_eq_right e]; exact hg a (by omega)

/-- That the face `a` is the table with these bits. -/
def Is (ws : List Word) (a n : Nat) : Prop := ∀ w ∈ S₆.words, w ∈ face a ws ↔ n.testBit (S₆.code w) = true

/-- **Two faces of one table fit together.** -/
theorem fit {ws : List Word} {a c n n' : Nat} (ha : a < 7) (hc : c < a) (h : Is ws a n) (h' : Is ws c n') :
    key n c = key n' (a - 1) := by
  have c₇ := Nat.lt_trans hc ha
  have small : ∀ k < 6, ∀ x < 5, raise k x < 6 := by decide
  refine pick_congr fun v hv => ?_
  obtain ⟨hv, lt⟩ := List.mem_filter.mp hv
  have lt : ∀ x ∈ v, x < 5 := fun x hx => Nat.blt_eq.mp (List.all_eq_true.mp lt x hx)
  have inw {k : Nat} (hk : k < 6) : v.map (raise k) ∈ S₆.words ∧ ∀ x ∈ v.map (raise k), x < 6 := by
    have o : ∀ x ∈ v.map (raise k), x < 6 := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact small k hk y (lt y hy)
    refine ⟨good₆.all _ ?_ (fun x hx => List.mem_range.mpr (o x hx)) (by rw [List.length_map]; exact (good₆.only v hv).2.2), o⟩
    refine nodup_map (good₆.only v hv).1 fun x _ y _ e => ?_
    unfold raise at e
    by_cases h₁ : x < k <;> by_cases h₂ : y < k
    · rwa [ite_eq_left h₁, ite_eq_left h₂] at e
    · rw [ite_eq_left h₁, ite_eq_right h₂] at e; omega
    · rw [ite_eq_right h₁, ite_eq_left h₂] at e; omega
    · rw [ite_eq_right h₁, ite_eq_right h₂] at e; omega
  obtain ⟨m, o⟩ := inw (k := c) (by omega)
  obtain ⟨m', o'⟩ := inw (k := a - 1) (by omega)
  rw [Bool.eq_iff_iff, ← h _ m, ← h' _ m', mem_face ha o, mem_face c₇ o', List.map_map, List.map_map]
  rw [show v.map (raise a ∘ raise c) = v.map (raise c ∘ raise (a - 1)) from
    List.map_congr_left fun x hx => raise_raise a ha c hc x (lt x hx)]

/-- **If each field is lacking in one of the three lists at most, it is lacking in exactly one.** -/
theorem in_turn {ws : List Word} {p q r : Word} (h : Named ws p q r) (one : ∀ a < 7, (left a [p, q, r]).length ≤ 1) :
    ∀ a < 7, left a [p, q, r] ≠ [] := by
  have faces : ∀ a < 7, ∃ x : Bool × Nat, x ∈ nodes ∧ (left a [p, q, r] = [] → x.1 = false) ∧ Is ws a x.2 := fun a ha => by
    match e : left a [p, q, r], one a ha with
    | [], _ =>
      obtain ⟨T, R⟩ := face_tight h ha e
      have L := face_lacks h ha
      rw [e] at L
      obtain ⟨n, hn, i⟩ := tight_of T R L
      exact ⟨(false, n), List.mem_append_left _ (List.mem_map.mpr ⟨n, hn, rfl⟩), fun _ => rfl, i⟩
    | [s], _ =>
      have ms := mem_left.mp (e ▸ List.mem_cons_self : s ∈ left a [p, q, r])
      obtain ⟨hs, os⟩ := h.table.clean s ms.1
      obtain ⟨n, hn, i⟩ := one_of (face_ranked h ha e) (nodup_map hs fun x _ y _ => lower_inj ha x y) (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        rw [← lowered a ha]
        exact List.mem_map.mpr ⟨x, mem_without.mpr ⟨os x hx, fun e => ms.2 (e ▸ hx)⟩, rfl⟩)
        (by rw [List.length_map]; exact h.long s ms.1)
      exact ⟨(true, n), List.mem_append_right _ (List.mem_map.mpr ⟨n, hn, rfl⟩), nofun, i⟩
  obtain ⟨g, hg⟩ := each_of (true, 0) faces
  let R : Nat → Bool × List Nat := fun a => ((g a).1, (List.range 6).map (key (g a).2))
  have at_ {a k : Nat} (hk : k < 6) : (R a).2.getD k 0 = key (g a).2 k := by
    show ((List.range 6).map _).getD k 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
  have low {a c : Nat} (ha : a < 7) (hc : c < a) : agree a (R a) c (R c) = true ∧ agree c (R c) a (R a) = true := by
    have f := fit ha hc (hg a ha).2.2 (hg c (Nat.lt_trans hc ha)).2.2
    have n₁ : named a c = c := ite_eq_left hc
    have n₂ : named c a = a - 1 := ite_eq_right (by omega)
    unfold agree
    rw [n₁, n₂, at_ (by omega), at_ (by omega), f]
    exact ⟨Nat.beq_refl _, Nat.beq_refl _⟩
  have small : ∀ a ∈ turnsOf, a < 7 := by decide
  have J := mem_joins (R := rows) (g := R) (as := turnsOf) (by decide) (fun a ha => List.mem_map.mpr ⟨_, (hg a (small a ha)).1, rfl⟩)
    fun a ha c hc ne => by
      rcases Nat.lt_or_gt_of_ne ne with l | l
      · exact (low (small c hc) l).2
      · exact (low (small a ha) l).1
  intro a ha e
  have t := List.all_eq_true.mp (List.all_eq_true.mp joined _ J) (a, R a)
    (List.mem_map.mpr ⟨a, (by decide : ∀ a < 7, a ∈ turnsOf) a ha, rfl⟩)
  exact Bool.false_ne_true (((hg a ha).2.1 e).symm.trans t)

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q r : List α}

/-- **Three absent lists of four fields or more, and no field is lacking in two of them. Then each field is lacking in exactly
one**, and they have 14 fields together. -/
theorem exactly_one (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : ∀ s ∈ [p, q, r], 4 ≤ s.length)
    (one : ∀ x ∈ xs, (left x [p, q, r]).length ≤ 1) : (∀ x ∈ xs, (left x [p, q, r]).length = 1) ∧
      p.length + q.length + r.length = 14 := by
  obtain ⟨f, hf, lt, all, N⟩ := seven_of h hx h₇ h₄
  have e {x : α} (hx : x ∈ xs) : left (f x) [p.map f, q.map f, r.map f] = (left x [p, q, r]).map (List.map f) := by
    show ([p, q, r].map (List.map f)).filter _ = _
    unfold left
    rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun s hs => ?_)
    show (!decide (f x ∈ s.map f)) = _
    refine congrArg _ (decide_eq_decide.mpr ⟨fun m => ?_, fun m => List.mem_map.mpr ⟨x, m, rfl⟩⟩)
    obtain ⟨y, hy, e⟩ := List.mem_map.mp m
    exact hf y ((h.clean s hs).2 y hy) x hx e ▸ hy
  have t := in_turn N fun a ha => by
    obtain ⟨x, hx, rfl⟩ := all a ha
    rw [e hx, List.length_map]; exact one x hx
  have o : ∀ x ∈ xs, (left x [p, q, r]).length = 1 := fun x hx => by
    have a := one x hx
    have b : (left x [p, q, r]).length ≠ 0 := fun c => t (f x) (lt x hx) (by rw [e hx, List.length_eq_zero_iff.mp c]; rfl)
    omega
  refine ⟨o, ?_⟩
  have s := left_total hx h.clean
  rw [show xs.map (fun x => (left x [p, q, r]).length) = xs.map fun _ => 1 from List.map_congr_left o, h₇] at s
  have c : (xs.map fun _ => 1).sum = 7 := by
    rw [List.map_const', List.sum_replicate_nat, h₇]
  rw [c] at s
  have s : 7 + (p.length + (q.length + (r.length + 0))) = 7 * 3 := s
  omega

/-- **Three absent lists have 16 fields or less together.** -/
theorem total (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) :
    p.length + q.length + r.length ≤ 16 := by
  have t := REP147.total h hx h₇ all
  refine Decidable.byContradiction fun no => ?_
  have h₁₇ : p.length + q.length + r.length = 17 := by omega
  have mp : p ∈ [p, q, r] := .head _
  have mq : q ∈ [p, q, r] := .tail _ (.head _)
  have mr : r ∈ [p, q, r] := .tail _ (.tail _ (.head _))
  -- With a list of three fields they have 13 fields (step REP150).
  have np : p.length ≠ 3 := fun e => by
    obtain ⟨a, b, _⟩ := REP150.with_three h hx h₇ all e; omega
  have nq : q.length ≠ 3 := fun e => by
    obtain ⟨a, b, _⟩ := REP150.with_three h.swap hx h₇ all e; omega
  have nr : r.length ≠ 3 := fun e => by
    obtain ⟨a, b, _⟩ := REP150.with_three h.turn.turn hx h₇ all e; omega
  have p₃ := h.three hx mp
  have q₃ := h.three hx mq
  have r₃ := h.three hx mr
  have o := (exactly_one h hx h₇ (List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_cons.mpr ⟨by omega,
    List.forall_mem_cons.mpr ⟨by omega, List.forall_mem_nil _⟩⟩⟩) fun x _ => ?_).2
  · omega
  · by_cases c : x ∈ REP147.shared xs p q r
    · obtain ⟨_, a, b, d⟩ := REP147.mem_shared.mp c
      rw [left_cons_not a, left_cons_not b, left_cons_not d]; exact Nat.zero_le _
    · exact Nat.le_of_eq ((REP147.seventeen h hx h₇ all h₁₇).2 x c)

/-- The triples of lengths that are left. -/
def sizeList : List (Nat × Nat × Nat) := [
  (5, 5, 3), (4, 4, 4), (5, 4, 4), (6, 4, 4), (7, 4, 4), (5, 5, 4), (6, 5, 4), (7, 5, 4), (6, 6, 4), (5, 5, 5), (6, 5, 5)]

/-- **The lengths of three absent lists**, if the longest comes first: 11 triples of 23. -/
theorem sizes (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (pq : q.length ≤ p.length)
    (qr : r.length ≤ q.length) : (p.length, q.length, r.length) ∈ sizeList := by
  have a := REP147.sizes h hx h₇ all pq qr
  have b := REP150.sizes h hx h₇ all pq qr
  have c := total h hx h₇ all
  exact (by decide : ∀ s ∈ REP147.sizeList, s ∈ REP150.sizeList → s.1 + s.2.1 + s.2.2 ≤ 16 → s ∈ sizeList) _ a b c

end

/-! ## Controls -/

/-- **All seven faces are needed**: without the face `3` there are choices with tight faces that fit together. -/
theorem with_six : ((joins rows (turnsOf.filter fun a => !Nat.beq a 3)).any fun ch => ch.any fun y => !y.2.1) = true := by
  decide +kernel

/-- **Five fields are too few**: in this table of step REP147 no field is lacking in two of the lists, and four are lacking in none. -/
theorem five : Absent₃ REP147.fiveTable (digits 5) [0, 2, 4, 1, 3] [2, 3, 0, 1] [1, 3, 4, 2, 0] ∧
    (digits 5).map (fun x => (left x [[0, 2, 4, 1, 3], [2, 3, 0, 1], [1, 3, 4, 2, 0]]).length) = [0, 0, 0, 0, 1] :=
  ⟨REP147.five_four.1, by decide⟩

/-! The tables are checked in four stretches: a kernel keeps what it has evaluated until a proof is done, and in one proof that
is too much for the second kernel (step I47). -/

theorem all_halves {α : Type} {p : α → Bool} {l : List α} (k : Nat) (h : (l.take k).all p = true)
    (h' : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, h, h']
  rfl

/-- Whether the tables of these lists serve all words, but for their list. -/
def allReal (ts : List (Word × List Nat)) : Bool := ts.all fun k => k.2.all fun n => REP150.lacksAll n 6 [k.1]

theorem stretch₁ : allReal ((known.take 12).take 6) = true := by decide +kernel
theorem stretch₂ : allReal ((known.take 12).drop 6) = true := by decide +kernel
theorem stretch₃ : allReal ((known.drop 12).take 6) = true := by decide +kernel
theorem stretch₄ : allReal ((known.drop 12).drop 6) = true := by decide +kernel
theorem none_real : (none₆.all fun n => REP150.lacksAll n 6 []) = true := by decide +kernel

/-- **All tables are real**: each serves all words, but for its list. -/
theorem real : (known.all fun k => k.2.all fun n => REP150.lacksAll n 6 [k.1]) = true ∧
    (none₆.all fun n => REP150.lacksAll n 6 []) = true :=
  ⟨all_halves 12 (all_halves 6 stretch₁ stretch₂) (all_halves 6 stretch₃ stretch₄), none_real⟩

/-- **The table is needed**: the certificate of `3, 2, 5, 0, 1` is refused without its only table. -/
theorem lost_table : REP150.right { c32501 with parts := base [] :: c32501.parts.tail } 1 = false := by decide +kernel

/-- How many tables there are, and how many lists they lack. -/
theorem counts : (none₆.length, one.length, others.length, known.length) = (6, 55, 26, 26) := by decide +kernel

end Cleap.Tests.REP152

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.filled_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.filled_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Learn.whole_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Learn.whole_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.lower_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.lower_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.lower_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.lower_inj
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.lower_raise' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.lower_raise
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.raise_lower' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.raise_lower
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.raise_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.raise_lt
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.lowered' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.lowered
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.raise_raise' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.raise_raise
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.seven_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.seven_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.mem_face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.mem_face
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.face_surplus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.face_surplus
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.face_lacks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.face_lacks
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.face_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.face_pair
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.face_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.face_tight
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Seven.face_ranked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Seven.face_ranked
/-- info: 'Cleap.Tests.REP152.among' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.among
/-- info: 'Cleap.Tests.REP152.known_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.known_only
/-- info: 'Cleap.Tests.REP152.known_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.known_all
/-- info: 'Cleap.Tests.REP152.pick_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.pick_bit
/-- info: 'Cleap.Tests.REP152.known_whole' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.known_whole
/-- info: 'Cleap.Tests.REP152.none_whole' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.none_whole
/-- info: 'Cleap.Tests.REP152.one_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.one_of
/-- info: 'Cleap.Tests.REP152.nth_in' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.nth_in
/-- info: 'Cleap.Tests.REP152.tight_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.tight_of
/-- info: 'Cleap.Tests.REP152.mem_joins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.mem_joins
/-- info: 'Cleap.Tests.REP152.joined' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.joined
/-- info: 'Cleap.Tests.REP152.pick_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.pick_congr
/-- info: 'Cleap.Tests.REP152.each_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.each_of
/-- info: 'Cleap.Tests.REP152.fit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.fit
/-- info: 'Cleap.Tests.REP152.in_turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.in_turn
/-- info: 'Cleap.Tests.REP152.exactly_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.exactly_one
/-- info: 'Cleap.Tests.REP152.total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.total
/-- info: 'Cleap.Tests.REP152.sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.sizes
/-- info: 'Cleap.Tests.REP152.with_six' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.with_six
/-- info: 'Cleap.Tests.REP152.five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.five
/-- info: 'Cleap.Tests.REP152.real' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.real
/-- info: 'Cleap.Tests.REP152.lost_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.lost_table
/-- info: 'Cleap.Tests.REP152.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP152.counts
