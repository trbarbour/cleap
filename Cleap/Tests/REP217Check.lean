import Cleap.Bridge.REP217Known
import Cleap.Tests.REP203Check

/-!
# Cleap.Tests.REP217Check: what the certificates of step REP217 say

doc/trace/REP217.md; results in doc/reports/REPORT-REP217.md. Four absent lists in a table for seven fields. In the names that we give them they
are `p = 0 1 2`, `r` with the fields `0` to `4`, `q` with `3`, `4`, `5` and one field of `p`, and `s` with the fields of `p` and `5`, `6`.

* A `REP203.Case` refutes the face without field `6`, which lacks `p`, `r` and `q`.
* An **`Ending`** is for `r` and `q` with which this face has a table. Its first certificate proves that each such table has the words
  `need`, which don't have the field `out`. So the face without `out` has these words too. The other certificates refute that.
* **`Ending.Right.sound`**: so the two faces can't both be there, if `s` has an order that the ending covers.
-/

namespace Cleap.Tests.REP217

open Cleap.Trace.Obs.FieldsEnv Reuse Open
open Absent (Word)
open Full.Known (finds none has)
open Three (bits)
open REP150 (S₆ good₆)
open REP192 (wordOf words_at unpack)

/-- The lists with three fields of `p` that step REP194 leaves, if `x` and `y` are the other two fields. -/
def placed (x y : Nat) : List Word := [[0, 1, 2, x, y], [1, 2, 0, x, y], [2, 0, 1, x, y], [2, 1, 0, x, y],
  [x, y, 0, 1, 2], [x, y, 1, 2, 0], [x, y, 2, 0, 1], [x, y, 2, 1, 0]]

/-- The orders of `s`. -/
def fourth : List Word := placed 5 6 ++ placed 6 5

/-- New names, if the field `c` is left out. -/
def down (c : Nat) (w : Word) : Word := w.map fun x => bif Nat.blt c x then Nat.pred x else x

/-- What a face without the field `c` lacks, in the new names. -/
def lacking (c : Nat) (r q s : Word) : List Word := (Rest.left c [[0, 1, 2], r, q, s]).map (down c)

/-- How the last of the faces is refuted. -/
structure Ending where
  /-- The lists. -/
  r : Word
  q : Word
  /-- The field that the other face doesn't have. -/
  out : Nat
  /-- The numbers of the words that both faces have. -/
  need : List Nat
  /-- The certificate that the first face has them. -/
  found : List Nat
  /-- What the other face lacks, and a certificate for each. -/
  rest : List (List Word × List Nat)

/-- The words that both faces have, with their numbers in the other one. -/
noncomputable def Ending.known (e : Ending) : List Nat := e.need.map fun n => code S₆ (down e.out (wordOf n))

/-- The words are words of the face without field `6`, and not its absent lists. -/
noncomputable def Ending.clean (e : Ending) : Bool :=
  decide (e.r.Nodup ∧ e.q.Nodup) && (e.r ++ e.q).all (Nat.blt · 6) && Nat.blt e.out 6 &&
  e.need.all (fun n => Nat.blt n 1957 && !(wordOf n).contains e.out && ![[0, 1, 2], e.r, e.q].contains (wordOf n))

/-- **The first face has the words.** -/
noncomputable def Ending.first (e : Ending) : Bool :=
  finds S₆ wordOf [[0, 1, 2], e.r, e.q] [0] (has 1957 (bits e.need)) (unpack e.found)

/-- **The other face can't have them**, if it lacks these lists. -/
noncomputable def Ending.second (e : Ending) (l : List (List Word × List Nat)) : Bool := l.all fun c =>
  c.1.all (fun g => decide g.Nodup && g.all (Nat.blt · 6)) && finds S₆ wordOf c.1 e.known none (unpack c.2)

/-- Whether it is for this order of `s`. -/
def Ending.covers (e : Ending) (s : Word) : Bool := e.rest.any fun c => decide (c.1 = lacking e.out e.r e.q s)

theorem bits_mem {b : Nat} : ∀ {ns : List Nat}, b ∈ ns → (bits ns).testBit b = true
  | n :: ns, h => by
    rw [show bits (n :: ns) = bits ns ||| 2 ^ n from rfl, Nat.testBit_or, Nat.testBit_two_pow]
    rcases List.mem_cons.mp h with rfl | h
    · rw [decide_eq_true rfl, Bool.or_true]
    · rw [bits_mem h]; rfl

theorem small_mem {w : Word} (h : w.all (Nat.blt · 6) = true) : ∀ x ∈ w, x ∈ S₆.xs :=
  fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp h x hx))

/-- **What the kernel checks for an ending.** -/
structure Ending.Right (e : Ending) : Prop where
  clean : e.clean = true
  first : e.first = true
  second : e.second e.rest = true

/-- The certificates for the other face can be checked in parts. -/
theorem Ending.second_of {e : Ending} {ps : List (List (List Word × List Nat))} (h : ∀ p ∈ ps, e.second p = true)
    (all : e.rest = ps.flatten) : e.second e.rest = true := by
  rw [all]
  exact List.all_eq_true.mpr fun c hc =>
    have ⟨p, hp, m⟩ := List.mem_flatten.mp hc
    List.all_eq_true.mp (h p hp) c m

/-- **Then there is no table for seven fields that lacks just the four lists.** -/
theorem Ending.Right.sound {e : Ending} (h : e.Right) {s : Word} (hs : s ∈ fourth) (h₃ : e.covers s = true)
    {ws : List Word} (S : Lacks ws [[0, 1, 2], e.r, e.q, s] (List.range 7)) : False := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  obtain ⟨h₀, hw⟩ := Bool.and_eq_true_iff.mp h₀
  obtain ⟨h₀, lt⟩ := Bool.and_eq_true_iff.mp h₀
  obtain ⟨hn, ho⟩ := Bool.and_eq_true_iff.mp h₀
  have hn := of_decide_eq_true hn
  have lt := Nat.blt_eq.mp lt
  rw [List.all_append] at ho
  obtain ⟨or, oq⟩ := Bool.and_eq_true_iff.mp ho
  have need {n : Nat} (h : n ∈ e.need) : n < 1957 ∧ e.out ∉ wordOf n ∧ wordOf n ∉ [[0, 1, 2], e.r, e.q] := by
    obtain ⟨h, c⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hw n h)
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    rw [Bool.not_eq_true'] at b c
    exact ⟨Nat.blt_eq.mp a, fun h => Bool.false_ne_true (b.symm.trans (List.contains_iff_mem.mpr h)),
      fun h => Bool.false_ne_true (c.symm.trans (List.contains_iff_mem.mpr h))⟩
  have word {n : Nat} (h : n < 1957) := List.mem_of_getElem? (words_at n h)
  -- the face without field 6
  have A := S.leave (x := 6)
  have six : 6 ∈ s := (by decide : ∀ s ∈ fourth, 6 ∈ s) s hs
  have no {w : Word} (o : w.all (Nat.blt · 6) = true) : 6 ∉ w := fun h => Nat.lt_irrefl _ (List.mem_range.mp (small_mem o 6 h))
  have l : Rest.left 6 [[0, 1, 2], e.r, e.q, s] = [[0, 1, 2], e.r, e.q] := by
    rw [Rest.left_cons_of (by decide), Rest.left_cons_of (no or), Rest.left_cons_of (no oq), Rest.left_cons_not six]; rfl
  rw [l] at A
  have A : Lacks (keep (without 6 (List.range 7)) ws) [[0, 1, 2], e.r, e.q] S₆.xs := A
  have both {n : Nat} (h : n ∈ e.need) : wordOf n ∈ ws := by
    have c := Learn.code_at good₆ (words_at n (need h).1)
    refine (mem_keep.mp (Full.Known.has_sound good₆ (by decide) A (List.forall_mem_cons.mpr ⟨by decide, List.forall_mem_cons.mpr
      ⟨⟨hn.1, small_mem or⟩, List.forall_mem_singleton.mpr ⟨hn.2, small_mem oq⟩⟩⟩) words_at (known := [0])
      (List.forall_mem_singleton.mpr A.empty) h₁ (word (need h).1) (need h).2.2 ?_)).1
    rw [c]; exact bits_mem h
  -- the other face
  obtain ⟨c, hc, k⟩ := List.any_eq_true.mp h₃
  have k : c.1 = lacking e.out e.r e.q s := of_decide_eq_true k
  obtain ⟨g, h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₂ c hc)
  have out : e.out ∈ List.range 7 := List.mem_range.mpr (by omega)
  have inj : ∀ x ∈ without e.out (List.range 7), ∀ y ∈ without e.out (List.range 7),
      (bif Nat.blt e.out x then Nat.pred x else x) = (bif Nat.blt e.out y then Nat.pred y else y) → x = y :=
    (by decide : ∀ c < 6, ∀ x ∈ without c (List.range 7), ∀ y ∈ without c (List.range 7),
      (bif Nat.blt c x then Nat.pred x else x) = (bif Nat.blt c y then Nat.pred y else y) → x = y) e.out lt
  have all : (without e.out (List.range 7)).map (fun x => bif Nat.blt e.out x then Nat.pred x else x) = S₆.xs :=
    (by decide : ∀ c < 6, (without c (List.range 7)).map (fun x => bif Nat.blt c x then Nat.pred x else x) = S₆.xs) e.out lt
  have small : ∀ g ∈ [[0, 1, 2], e.r, e.q, s], ∀ x ∈ g, x ∈ List.range 7 := by
    have up {w : Word} (h : w.all (Nat.blt · 6) = true) : ∀ x ∈ w, x ∈ List.range 7 := fun x hx =>
      List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp (small_mem h x hx)))
    exact List.forall_mem_cons.mpr ⟨by decide, List.forall_mem_cons.mpr ⟨up or, List.forall_mem_cons.mpr ⟨up oq,
      List.forall_mem_singleton.mpr ((by decide : ∀ s ∈ fourth, ∀ x ∈ s, x ∈ List.range 7) s hs)⟩⟩⟩
  have B := (S.leave (x := e.out)).rename inj fun g hg x hx =>
    mem_without.mpr ⟨small g (Rest.mem_left.mp hg).1 x hx, fun c => (Rest.mem_left.mp hg).2 (c ▸ hx)⟩
  rw [all] at B
  have B : Lacks _ (lacking e.out e.r e.q s) S₆.xs := B
  rw [← k] at B
  refine Full.Known.none_sound good₆ (by decide) B (fun g' hg' => ?_) words_at (fun n hn => ?_) h
  · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp g g' hg')
    exact ⟨of_decide_eq_true a, small_mem b⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    have keeps : wordOf m ∈ keep (without e.out (List.range 7)) ws := mem_keep.mpr ⟨both hm, fun x hx =>
      mem_without.mpr ⟨S.over _ (both hm) x hx, fun c => (need hm).2.1 (c ▸ hx)⟩⟩
    have mem := List.mem_map_of_mem (f := List.map fun x => bif Nat.blt e.out x then Nat.pred x else x) keeps
    have iw : down e.out (wordOf m) ∈ S₆.words := Pairs.in_words good₆ B (by decide) mem
    have at_ := words_at _ (code_lt good₆ iw)
    have eq : wordOf (S₆.code (down e.out (wordOf m))) = down e.out (wordOf m) :=
      code_inj good₆ (List.mem_of_getElem? at_) iw (Learn.code_at good₆ at_)
    rw [code_eq, eq]
    exact mem

end Cleap.Tests.REP217
