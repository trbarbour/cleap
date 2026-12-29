import Cleap.Bridge.REP163Tries
import Cleap.Tests.REP142Best

/-!
# Cleap.Tests.REP163Data: weights for the demands of seven fields (step REP163)

doc/TASK-LEAN-AFTER-1379.md; results in doc/reports/REPORT-REP163.md. Seven fields, `0` to `6`. A certificate is a list of weights: one for
each demand, in the order of the words `m :: u`.

* `trie`: the weights by their demands. Nothing relies on how it is made.
* **`Full ws`**: a list of different tails that meets the condition of step REP46. No tail has a field twice. `serves`: it serves all demands.
* **`stay_least`**, **`far`**: what a certificate shows about a full list `L`. If the tails `stay` stay, no list is shorter. And a shorter
  list leaves out many tails of `L`.
-/

namespace Cleap.Tests.REP163

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights Reuse

/-- The greatest load. -/
def cap : Nat := 65535

/-- The seven fields. -/
def fields : List Nat := [0, 1, 2, 3, 4, 5, 6]

/-- The places after the word with the number `c`. The numbers of the next words are `size` apart. -/
noncomputable def grow (t : Tree Nat) (sizes : List Nat) : Nat → List Nat → Trie :=
  List.rec (motive := fun _ => Nat → List Nat → Trie) (fun _ _ => .nil) (fun size _ next c l =>
    List.rec (motive := fun _ => List Nat → Nat → Trie) (fun _ _ => .nil) (fun x l more seen c =>
      .cons x (Option.rec 0 (fun y => y) (Open.get t c)) (next (Nat.succ c)
          (List.rec (motive := fun _ => List Nat → List Nat) (fun r => r) (fun y _ back r => back (y :: r)) seen l))
        (more (x :: seen) (Nat.add c size))) l [] c) sizes

/-- The weights, by their demands. The first word, the empty one, has the number 0. -/
noncomputable def trie (weights : List Nat) : Place :=
  ⟨0, grow (Tree.build 14 weights) [1957, 326, 65, 16, 5, 2, 1] 1 fields⟩

/-! ## Lists of tails -/

/-- **Different tails of different fields that meet the condition** of step REP46. -/
structure Full (ws : List (List (Fin 7))) : Prop where
  /-- No tail is there twice. -/
  distinct : ws.Nodup
  /-- No tail has a field twice. -/
  nodup : ∀ w ∈ ws, w.Nodup
  /-- The condition for a family of orders. -/
  passes : Passes ws (targets 7) (digits 7)

/-- The tails with numbers for the fields. -/
def plain (ws : List (List (Fin 7))) : List (List Nat) := ws.map (List.map Fin.val)

theorem val_inj : ∀ x ∈ digits 7, ∀ y ∈ digits 7, x.val = y.val → x = y := fun _ _ _ _ => Fin.eq_of_val_eq

theorem in_digits {w : List (Fin 7)} : ∀ x ∈ w, x ∈ digits 7 := fun x _ => List.mem_finRange x

theorem plain_inj {v w : List (Fin 7)} (e : v.map Fin.val = w.map Fin.val) : v = w := Bij.word_inj val_inj in_digits in_digits e

theorem plain_nodup {ws : List (List (Fin 7))} (h : ws.Nodup) : (plain ws).Nodup :=
  nodup_map h fun _ _ _ _ => plain_inj

theorem mem_fields (x : Fin 7) : x.val ∈ fields :=
  (show List.range 7 = fields from rfl) ▸ List.mem_range.mpr x.isLt

theorem fields_nodup : fields.Nodup := by decide

/-- **All demands are served.** -/
theorem serves {ws : List (List (Fin 7))} (h : Full ws) : Serves fields (plain ws) := fun m hm u hu => by
  have lt : ∀ x ∈ fields, x < 7 := by decide
  obtain ⟨hn, hs⟩ := Extra.mem_targets.mp hu
  obtain ⟨t, _, rfl⟩ : ∃ t : List (Fin 7), (∀ y ∈ t, y ∈ digits 7) ∧ t.map Fin.val = u :=
    Bij.exists_word fun x hx => ⟨⟨x, lt x (hs x hx).1⟩, List.mem_finRange _, rfl⟩
  have ht : t.Nodup := Bij.nodup_of_nodup_map hn
  have no : ⟨m, lt m hm⟩ ∉ t := fun h => (hs m (List.mem_map_of_mem (f := Fin.val) h)).2 rfl
  have short : t.length < 7 := by
    have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, ht⟩) (xs := digits 7) in_digits
    rwa [show (digits 7).length = 7 from List.length_finRange] at this
  obtain ⟨⟨w, hw, e⟩, _⟩ := h.passes.2 ⟨m, lt m hm⟩ (List.mem_finRange _) t (REP63Seven.mem_targets ht short)
  refine ⟨_, List.mem_map_of_mem hw, ?_⟩
  show without (Fin.val (⟨m, lt m hm⟩ : Fin 7)) (w.map Fin.val) = _
  rw [Bij.without_onto val_inj (List.mem_finRange _) in_digits, e, without_self no]

/-- Whether the elements of a list have different numbers, and none of those whose bit is in `seen`. -/
noncomputable def fresh {β : Type} (f : β → Nat) (l : List β) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun x _ next seen =>
    Bool.rec false (next (Nat.lor seen (Open.bit (f x)))) (Nat.beq (Nat.land seen (Open.bit (f x))) 0)) l

theorem fresh_nodup {β : Type} {f : β → Nat} : ∀ {l : List β} {seen : Nat}, fresh f l seen = true →
    l.Nodup ∧ ∀ x ∈ l, seen.testBit (f x) = false
  | [], _, _ => ⟨.nil, nofun⟩
  | x :: l, seen, h => by
    replace h : (Bool.rec false (fresh f l (Nat.lor seen (Open.bit (f x)))) (Nat.beq (Nat.land seen (Open.bit (f x))) 0) : Bool) = true := h
    cases c : Nat.beq (Nat.land seen (Open.bit (f x))) 0 with
    | false => rw [c] at h; cases h
    | true =>
      rw [c] at h
      obtain ⟨hn, no⟩ := fresh_nodup (l := l) h
      have both {y : β} (hy : y ∈ l) : ¬ (seen.testBit (f y) = true ∨ f y = f x) := fun h => by
        have := lor_bit.mpr (h.imp id Open.bit_iff.mpr)
        rw [no y hy] at this; cases this
      refine ⟨List.nodup_cons.mpr ⟨fun hx => both hx (.inr rfl), hn⟩, fun y hy => ?_⟩
      rw [← Bool.not_eq_true]
      rcases List.mem_cons.mp hy with rfl | hy
      · exact fun h => land_zero.mp c _ h (Open.bit_iff.mpr rfl)
      · exact fun h => both hy (.inl h)

/-- The weights of the demands of one field. -/
noncomputable def share (N : Place) (m : Nat) : Nat := sum (weight N m) (Extra.targets fields m)

/-- **All weights, one field after the other.** One theorem for all of them takes the kernel 8 GB. -/
theorem shares {N : Place} {a b c d e f g : Nat}
    (ha : Nat.ble a (share N 0) = true) (hb : Nat.ble b (share N 1) = true) (hc : Nat.ble c (share N 2) = true)
    (hd : Nat.ble d (share N 3) = true) (he : Nat.ble e (share N 4) = true) (hf : Nat.ble f (share N 5) = true)
    (hg : Nat.ble g (share N 6) = true) : a + (b + (c + (d + (e + (f + (g + 0)))))) ≤ total (weight N) fields :=
  have on {x y : Nat} (h : Nat.ble x y = true) := Nat.le_of_ble_eq_true h
  Nat.add_le_add (on ha) (Nat.add_le_add (on hb) (Nat.add_le_add (on hc) (Nat.add_le_add (on hd) (Nat.add_le_add (on he)
    (Nat.add_le_add (on hf) (Nat.add_le_add (on hg) (Nat.le_refl 0)))))))

section
variable {N : Place} {L ws : List (List (Fin 7))} (b : bounded cap 7 fields (places N fields []) = true)
  {W : Nat} (weights : W ≤ total (weight N) fields) (all : sum (load (weight N) fields) (plain L) ≤ W)

include b in
theorem capped (h : Full ws) : ∀ w ∈ plain ws, load (weight N) fields w ≤ cap := fun w hw => by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  have hn := h.nodup v hv
  refine bounded_sound b ?_ (nodup_map hn fun x _ y _ => Fin.eq_of_val_eq) fun x hx => ?_
  · rw [List.length_map]
    exact Nat.le_trans (length_le_of_nodup hn in_digits) (Nat.le_of_eq List.length_finRange)
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact mem_fields y

include b weights all

/-- **If the tails `stay` stay, no list is shorter.** -/
theorem stay_least {stay : List (List (Fin 7))} (hL : Full L) (hs : stay.Nodup) (sub : ∀ w ∈ stay, w ∈ L)
    (few : cap * L.length < W + (cap + sum (fun w => cap - load (weight N) fields w) (plain stay)))
    (h : Full ws) (kept : ∀ w ∈ stay, w ∈ ws) : L.length ≤ ws.length := by
  have := region (serves h) fields_nodup (plain_nodup h.distinct) (plain_nodup hL.distinct)
    (Nat.le_trans all weights) (fun w hw _ => capped b h w hw)
    (stay := fun w => (plain stay).any (Absent.same w))
    (few_of (kept := plain stay) (serves hL) fields_nodup (capped b hL) (plain_nodup hs)
      (fun w hw => ⟨List.map_subset _ sub hw, List.any_eq_true.mpr ⟨w, hw, Absent.same_iff.mpr rfl⟩⟩)
      (by
        rw [plain, List.length_map]
        exact Nat.lt_of_lt_of_le few (Nat.add_le_add_right weights _)))
    fun w _ hs => by
      obtain ⟨v, hv, e⟩ := List.any_eq_true.mp hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      exact Absent.same_iff.mp e ▸ List.mem_map_of_mem (kept t ht)
  rwa [plain, plain, List.length_map, List.length_map] at this

/-- **A shorter list leaves out more than `k` tails**, if no tail of `L` lacks more than `e`. -/
theorem far {e k : Nat} (hL : L.Nodup) (each : ((plain L).all fun w => Nat.ble (cap - load (weight N) fields w) e) = true)
    (big : e * k < cap) (h : Full ws) (short : ws.length < L.length) : k < (gone (plain L) (plain ws)).length :=
  many (serves h) fields_nodup (plain_nodup h.distinct) (plain_nodup hL)
    (Nat.le_trans all weights) (fun w hw _ => capped b h w hw)
    (fun w hw => Nat.le_of_ble_eq_true (List.all_eq_true.mp each w hw)) big (by rwa [plain, plain, List.length_map, List.length_map])

end

end Cleap.Tests.REP163
