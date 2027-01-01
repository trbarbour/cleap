import Cleap.Tests.REP197Both

/-!
# Cleap.Tests.REP208Fields: how many fields the absent lists share (step REP208)

doc/trace/REP208.md; results in doc/reports/REPORT-REP208.md. Four lists are about seven fields. Count all fields of the lists together:
each field counts once for each list that has it.

* **`incidences`**: this number is 14, and one more for each field that three lists have, and another one if all four do. It is less by
  what the other fields lack to two lists. So it is exact, for any lists.
* **`shared_least`**: two lists with `a` and `b` fields, if the others have three or more: then these extra ones are `a + b - 8` or more.
* **`six_six`**: if two lists have six fields and no field is in all lists, just one list lacks each of four fields.
-/

namespace Cleap.Tests.REP208

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Rest.Lists (mask pattern Extras)
open REP197 (size size_own)

/-- How many lists have the field. -/
def hits (m : List Bool) : Nat := m.countP id

/-- How many fields are in `k` lists or more. -/
def often (k : Nat) (ms : List (List Bool)) : Nat := ms.countP fun m => Nat.ble k (hits m)

/-- What the fields lack to two lists, together. -/
def lacking (ms : List (List Bool)) : Nat := (ms.map fun m => 2 - hits m).sum

/-- The fields of the four lists together. -/
def total (ms : List (List Bool)) : Nat := size ms 0 + size ms 1 + size ms 2 + size ms 3

theorem size_cons {m : List Bool} {ms : List (List Bool)} {j : Nat} : size (m :: ms) j = (m.getD j false).toNat + size ms j := by
  unfold size
  cases e : m.getD j false with
  | true => rw [List.filter_cons, ite_eq_left e, List.length_cons, Nat.add_comm]; rfl
  | false => rw [List.filter_cons, ite_eq_right (by rw [e]; exact Bool.false_ne_true), show false.toNat = 0 from rfl, Nat.zero_add]

/-- **All fields of the lists together**, exactly. -/
theorem incidences : ∀ {ms : List (List Bool)}, (∀ m ∈ ms, m.length = 4) → total ms + lacking ms = 2 * ms.length + often 3 ms + often 4 ms
  | [], _ => rfl
  | m :: ms, h => by
    obtain ⟨hm, h⟩ := List.forall_mem_cons.mp h
    have ih := incidences h
    have one : ∀ a b c d : Bool, a.toNat + b.toNat + c.toNat + d.toNat + (2 - hits [a, b, c, d]) =
        2 + (if Nat.ble 3 (hits [a, b, c, d]) = true then 1 else 0) + (if Nat.ble 4 (hits [a, b, c, d]) = true then 1 else 0) := by decide
    match m, hm with
    | [a, b, c, d], _ =>
      have one := one a b c d
      unfold total lacking often at ih ⊢
      rw [size_cons, size_cons, size_cons, size_cons, List.map_cons, List.sum_cons, List.countP_cons, List.countP_cons, List.length_cons]
      show a.toNat + _ + (b.toNat + _) + (c.toNat + _) + (d.toNat + _) + _ = _
      omega

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α} (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7)
  (h₄ : rs.length = 4) (hy : ys.Perm xs)
include E hx h₇ h₄ hy

/-- **For four absent lists and seven fields**: the lengths of the lists give how many fields three or four of them share. -/
theorem shared : (rs.map List.length).sum + lacking (pattern ys rs) = 14 + often 3 (pattern ys rs) + often 4 (pattern ys rs) := by
  have hr (i : Nat) : (rs.getD i []).Nodup ∧ ∀ x ∈ rs.getD i [], x ∈ ys := by
    rw [List.getD_eq_getElem?_getD]
    cases e : rs[i]? with
    | none => exact ⟨.nil, nofun⟩
    | some r =>
      have c := E.clean r (List.mem_of_getElem? e)
      exact ⟨c.1, fun x h => hy.mem_iff.mpr (c.2 x h)⟩
  have hs := size_own (hy.nodup_iff.mpr hx) (fun i => (hr i).1) fun i => (hr i).2
  have t := incidences (ms := pattern ys rs) fun m hm => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
    exact (List.length_map _).trans h₄
  rw [show (pattern ys rs).length = 7 from (List.length_map _).trans (hy.length_eq.trans h₇)] at t
  rw [← t]
  unfold total
  rw [← hs, ← hs, ← hs, ← hs]
  match rs, h₄ with
  | [a, b, c, d], _ =>
    show a.length + (b.length + (c.length + (d.length + 0))) + _ = a.length + b.length + c.length + d.length + _
    omega

/-- **Two lists with `a` and `b` fields**, when each list has three or more. -/
theorem shared_least (three : ∀ r ∈ rs, 3 ≤ r.length) {p q : List α} (h : [p, q].Sublist rs) :
    p.length + q.length ≤ 8 + often 3 (pattern ys rs) + often 4 (pattern ys rs) := by
  have s := shared E hx h₇ h₄ hy
  have : p.length + q.length + 6 ≤ (rs.map List.length).sum := by
    have least : ∀ {l s : List (List α)}, s.Sublist l → (∀ r ∈ l, 3 ≤ r.length) →
        (s.map List.length).sum + 3 * (l.length - s.length) ≤ (l.map List.length).sum := fun {l s} h => by
      induction h with
      | slnil => exact fun _ => Nat.le_refl _
      | cons a h ih =>
        intro t
        obtain ⟨t₁, t⟩ := List.forall_mem_cons.mp t
        have := ih t
        have := h.length_le
        rw [List.map_cons, List.sum_cons, List.length_cons]; omega
      | cons_cons a h ih =>
        intro t
        have := ih (List.forall_mem_cons.mp t).2
        have := h.length_le
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.length_cons, List.length_cons]; omega
    have := least h three
    rw [h₄] at this
    have e : ([p, q].map List.length).sum = p.length + q.length := rfl
    have e' : [p, q].length = 2 := rfl
    omega
  omega

/-- **Two lists with six fields**, and no field in all four lists: then for each of four fields there is just one list that lacks it. -/
theorem six_six (three : ∀ r ∈ rs, 3 ≤ r.length) {p q : List α} (h : [p, q].Sublist rs) (hp : p.length = 6) (hq : q.length = 6)
    (none : often 4 (pattern ys rs) = 0) : 4 ≤ often 3 (pattern ys rs) := by
  have := shared_least E hx h₇ h₄ hy three h
  omega

end

end Cleap.Tests.REP208
