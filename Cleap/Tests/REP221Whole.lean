import Cleap.Bridge.REP221Known
import Cleap.Bridge.REP203Three
import Cleap.Tests.REP203Ways
import Cleap.Tests.REP221Data

/-!
# Cleap.Tests.REP221Whole: one choice whose faces are all possible, but not together (step REP221)

doc/trace/REP221.md; results in doc/reports/REPORT-REP221.md. A table for the fields `0` to `6` lacks four lists, with
the fields `01246`, `01256`, `0125` and `12345`, each in some order. `1` and `2` are in all four, so the faces without
them are tight, and here they are both `side`. That is one *choice* of its class: which two tight tables there are, and
which field is which.

* **`rejected`**: no table for seven fields has all this. The tight faces give 114 tails of the face without `0`, and
  114 of the one without `6`. The first leaves two orders of the list with the fields `12345`, and the second refutes
  both (`two_faces`).
* `covers`: the certificates are for all orders of the two lists that the proof looks at.
* `Cleap.Tests.REP221Faces` has the other side: each of the seven faces is possible alone.
-/

namespace Cleap.Tests.REP221

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Reuse Open Open.Full Bij Seven
open Absent (Word)
open REP150 (S₆ good₆)
open REP152 (Is)
open REP186 (rest_face rest_left)
open REP192 (wordOf words_at unpack)
open REP203 (tableOf ways)
open Three (perms)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The choice -/

/-- The table without `1`, and the one without `2`, as a side of step REP203. -/
def side : Nat := 1

/-- **The choice**: a table for seven fields, named along its pairs, whose absent lists have these fields, in any
orders, and whose two tight faces are `side`. -/
structure Choice (ws rs : List Word) : Prop where
  named : Parts.Named 7 ws rs
  lists : ∃ r₁ r₂ p q, rs.Perm [r₁, r₂, p, q] ∧ r₁.Perm [0, 1, 2, 4, 6] ∧ r₂.Perm [0, 1, 2, 5, 6] ∧
      p.Perm [0, 1, 2, 5] ∧
    q.Perm [1, 2, 3, 4, 5]
  first : Is ws 1 (tableOf side)
  second : Is ws 2 (tableOf side)

/-- It is one of the ways to put two tight faces together. -/
theorem is_one : (side, side) ∈ ways := List.contains_iff_mem.mp (show ways.contains
    (side, side) = true by decide +kernel)

/-! ## What the tight faces say about another face -/

/-- Whether the tight face without `b` has the word with this number of the face `a`. -/
noncomputable def has (a b n : Nat) : Bool := (fun v => (!v.contains b).and
    ((tableOf side).testBit (S₆.code (v.map (lower b)))))
  ((wordOf n).map (raise a))

/-- **Then the face `a` has the word.** -/
theorem has_sound {ws : List Word} {a b n : Nat} (ha : a < 7) (hb : b < 7) (i : Is ws b (tableOf side))
    (hn : n < S₆.size)
    (h : has a b n = true) : wordOf n ∈ face a ws := by
  obtain ⟨no, h⟩ := Bool.and_eq_true_iff.mp h
  have no : b ∉ (wordOf n).map (raise a) := fun m => by rw [List.contains_iff_mem.mpr m] at no; cases no
  have g := good₆.only _ (List.mem_of_getElem? (words_at n hn))
  have lt : ∀ x ∈ wordOf n, x < 6 := fun x hx => List.mem_range.mp (g.2.1 x hx)
  have lt₇ : ∀ y ∈ (wordOf n).map (raise a), y < 7 ∧ y ≠ b := fun y hy => by
    refine ⟨?_, fun e => no (e ▸ hy)⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (lower_raise a ha x (lt x hx)).2.1
  have low : ∀ b < 7, ∀ y < 7, y ≠ b → lower b y < 6 := by decide
  have o : ∀ x ∈ ((wordOf n).map (raise a)).map (lower b), x < 6 := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact low b hb y (lt₇ y hy).1 (lt₇ y hy).2
  have nd : ((wordOf n).map (raise a)).Nodup := nodup_map g.1 fun x hx y hy e => by
    rw [← (lower_raise a ha x (lt x hx)).1, e, (lower_raise a ha y (lt y hy)).1]
  have m := (i _ (word_of good₆ (by decide)
      (nodup_map nd fun x _ y _ => lower_inj hb x y) fun x hx => List.mem_range.mpr (o x hx))).mpr h
  have m := (mem_face hb o).mp m
  rw [show (((wordOf n).map (raise a)).map (lower b)).map (raise b) = (wordOf n).map (raise a) by
    rw [List.map_map]
    exact (List.map_congr_left fun x hx => raise_lower b hb x (lt₇ x hx).1 (lt₇ x hx).2).trans (List.map_id' _)] at m
  exact (mem_face ha lt).mpr m

/-- The known tails of the two faces are all right. -/
theorem known : (tails0.all fun n => (has 0 1 n).or (has 0 2 n)) = true ∧
    (tails6.all fun n => (has 6 1 n).or (has 6 2 n)) = true := by
  decide +kernel

/-! ## The certificates -/

/-- The list `q` as the face without `0` names it. -/
def down (q : Word) : Word := q.map (lower 0)

/-- Whether these certificates for the face without `0` are right. -/
noncomputable def right (l : List (Word × List Nat)) : Bool := l.all fun c => Known.refutes S₆ wordOf tails0 [down c.1]
    (unpack c.2)

theorem right_first₁ : right (first.take 59) = true := by decide +kernel
theorem right_first₂ : right (first.drop 59) = true := by decide +kernel

/-- **The first certificates are right.** -/
theorem right_first : ∀ c ∈ first, Known.refutes S₆ wordOf tails0 [down c.1] (unpack c.2) = true := fun c hc => by
  rw [← List.take_append_drop 59 first] at hc
  exact (List.mem_append.mp hc).elim (List.all_eq_true.mp right_first₁ c) (List.all_eq_true.mp right_first₂ c)

/-- **And the second.** -/
theorem right_second : (second.all fun c => Known.refutes S₆ wordOf tails6 [c.1.1, c.1.2] (unpack c.2)) = true :=
    by decide +kernel

/-- Whether two lists are the same, for the kernel. -/
def same (p q : Word) : Bool := decide (p = q)

/-- **They are for all orders**: each of the 120 orders of `1, 2, 3, 4, 5` is among the first, or with all 24 orders of
`0, 1, 2, 5` among the second. -/
theorem covers : ((perms [1, 2, 3, 4, 5]).all fun q => (first.any fun c => same c.1 q).or
    ((perms [0, 1, 2, 5]).all fun p => second.any fun c => (same c.1.1 p).and (same c.1.2 q))) = true :=
        by decide +kernel

/-- So many there are: 118 of the 120, and the other two with 24. -/
theorem numbers : (first.length, second.length, (perms [1, 2, 3, 4, 5]).length, (perms [0, 1, 2, 5]).length) =
    (118, 48, 120, 24) := by
  decide +kernel

theorem mem_perms {p B : Word} (hB : B.Nodup) (h : p.Perm B) : p ∈ perms B :=
  List.mem_filter.mpr ⟨mem_seqs_of (h.nodup_iff.mpr hB) (fun _ m => h.mem_iff.mp m) (Nat.le_of_eq h.length_eq),
      h.length_eq ▸ Nat.beq_refl _⟩

/-! ## The rejection -/

section
variable {ws rs : List Word} (N : Parts.Named 7 ws rs) (o : ∀ r ∈ rs, ∀ x ∈ r, x < 7)
include N o

/-- The face without a field lacks the lists without it. -/
theorem face_lacks {a : Nat} (ha : a < 7) : Lacks (face a ws) ((left a rs).map (List.map (lower a))) (List.range 6) :=
    by
  have P := N.part (n := 6) (fun g hg x hx => Nat.le_of_lt_succ (o g hg x hx)) (Nat.le_of_lt_succ ha)
  rw [rest_face fun v hv x hx => N.lt hv x hx, rest_left] at P
  exact P.table

/-- **Two faces are enough**, whatever the other absent lists are: if only `q` lacks `0`, and only `p` and `q` lack `6`,
with these fields, then the two tight faces can't both be `side`. -/
theorem two_faces (h₁ : Is ws 1 (tableOf side)) (h₂ : Is ws 2 (tableOf side)) {p q : Word} (e₀ : left 0 rs = [q])
    (e₆ : left 6 rs = [p, q]) (hp : p.Perm [0, 1, 2, 5]) (hq : q.Perm [1, 2, 3, 4, 5]) : False := by
  have some_ {a : Nat} (ha : a < 7) {l : List Nat} (h : (l.all fun n => (has a 1 n).or (has a 2 n)) = true)
      (lt : ∀ n ∈ l, n < S₆.size) :
      ∀ n ∈ l, wordOf n ∈ face a ws := fun n hn => (Bool.or_eq_true_iff.mp (List.all_eq_true.mp h n hn)).elim
    (has_sound ha (by decide) h₁ (lt n hn)) (has_sound ha (by decide) h₂ (lt n hn))
  have F₀ := face_lacks N o (a := 0) (by decide)
  have F₆ := face_lacks N o (a := 6) (by decide)
  have same_ {p q : Word} (h : same p q = true) : p = q := of_decide_eq_true h
  have id₆ {r : Word} (h : ∀ x ∈ r, x < 6) : r.map (lower 6) = r :=
    (List.map_congr_left fun x hx => (by decide : ∀ x < 6, lower 6 x = x) x (h x hx)).trans (List.map_id' r)
  have op : ∀ x ∈ p, x < 6 := fun x hx => (by decide : ∀ x ∈ [0, 1, 2, 5], x < 6) x (hp.mem_iff.mp hx)
  have oq : ∀ x ∈ q, x < 6 ∧ x ≠ 0 := fun x hx => (by decide : ∀ x ∈ [1, 2, 3, 4, 5], x < 6 ∧ x ≠ 0) x
      (hq.mem_iff.mp hx)
  have np : p.Nodup := hp.nodup_iff.mpr (by decide)
  have nq : q.Nodup := hq.nodup_iff.mpr (by decide)
  rw [e₀, List.map_singleton] at F₀
  rw [e₆, List.map_cons, List.map_singleton, id₆ op, id₆ fun x hx => (oq x hx).1] at F₆
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp covers q (mem_perms (by decide) hq)) with h | h
  · obtain ⟨c, hc, e⟩ := List.any_eq_true.mp h
    have r := right_first c hc
    rw [same_ e] at r
    refine Known.refutes_sound good₆ (by decide) F₀ (List.forall_mem_singleton.mpr
        ⟨nodup_map nq fun x _ y _ => lower_inj (by decide) x y,
      fun y hy => ?_⟩) words_at (some_ (by decide) known.1 (by decide)) r
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact List.mem_range.mpr ((by decide : ∀ x < 6, x ≠ 0 → lower 0 x < 6) x (oq x hx).1 (oq x hx).2)
  · obtain ⟨c, hc, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h p (mem_perms (by decide) hp))
    obtain ⟨e₁, e₂⟩ := Bool.and_eq_true_iff.mp e
    have r := List.all_eq_true.mp right_second c hc
    rw [same_ e₁, same_ e₂] at r
    exact Known.refutes_sound good₆ (by decide) F₆ (List.forall_mem_cons.mpr
        ⟨⟨np, fun x hx => List.mem_range.mpr (op x hx)⟩,
      List.forall_mem_singleton.mpr ⟨nq, fun x hx => List.mem_range.mpr (oq x hx).1⟩⟩) words_at
          (some_ (by decide) known.2 (by decide)) r

end

/-- **The choice has no table.** -/
theorem rejected (ws rs : List Word) : ¬ Choice ws rs := fun C => by
  obtain ⟨N, ⟨r₁, r₂, p, q, e, h₁, h₂, hp, hq⟩, a, b⟩ := C
  have in_ {r s : Word} {x : Nat} (h : r.Perm s) (m : x ∈ s) : x ∈ r := h.mem_iff.mpr m
  have out {r s : Word} {x : Nat} (h : r.Perm s) (m : x ∉ s) : x ∉ r := fun c => m (h.mem_iff.mp c)
  have small {r s : Word} (h : r.Perm s) (o : ∀ x ∈ s, x < 7) : ∀ x ∈ r, x < 7 := fun x hx => o x (h.mem_iff.mp hx)
  refine two_faces ⟨N.table.perm e, N.words⟩ ?_ a b (p := p) (q := q) ?_ ?_ hp hq
  · exact List.forall_mem_cons.mpr ⟨small h₁ (by decide), List.forall_mem_cons.mpr ⟨small h₂ (by decide),
      List.forall_mem_cons.mpr ⟨small hp (by decide), List.forall_mem_singleton.mpr (small hq (by decide))⟩⟩⟩
  · rw [left_cons_not (in_ h₁ (by decide)), left_cons_not (in_ h₂ (by decide)), left_cons_not (in_ hp (by decide)),
      left_cons_of (out hq (by decide))]; rfl
  · rw [left_cons_not (in_ h₁ (by decide)), left_cons_not (in_ h₂ (by decide)), left_cons_of (out hp (by decide)),
      left_cons_of (out hq (by decide))]; rfl

end Cleap.Tests.REP221

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP221.is_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.is_one
/-- info: 'Cleap.Tests.REP221.has_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.has_sound
/-- info: 'Cleap.Tests.REP221.known' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.known
/-- info: 'Cleap.Tests.REP221.right_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.right_first
/-- info: 'Cleap.Tests.REP221.right_second' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.right_second
/-- info: 'Cleap.Tests.REP221.covers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.covers
/-- info: 'Cleap.Tests.REP221.two_faces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.two_faces
/-- info: 'Cleap.Tests.REP221.rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.rejected
