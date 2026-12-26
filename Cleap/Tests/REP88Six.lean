import Cleap.Bridge.REP88Count
import Cleap.Tests.REP61Six
import Cleap.Tests.REP62Six

/-!
# Cleap.Tests.REP88Six: the numbers of tables and of least families, and controls (step REP88)

doc/TASK-LEAN-AFTER-928.md; results in doc/reports/REPORT-REP88.md. A *table* is here a tight table as a set of tails.

* **`normal_count`**: 1, 1, 3, 21, 6 and 0 normalized tables for two, three, four, five, six, and seven letters or more.
* **`table_count`**, `labeled`: so there are 2, 6, 72, 2,520, 4,320 and 0 tables for that many fields. `table_none`,
  `table_one`: for no field and for one there is one.
* **`family_count`**: the number of families of the least size that decide every client, for any fields. `family_numbers`:
  2 for two fields, 48 for three, 5,971,968 for four. **`four_families`**: so many sets of 57 orders decide four fields.
  `seven_families`: for seven fields none has as few as the bound of step REP46, 6,396.
* Controls. `orders_equal`, `repeated`: a list in another order gives the same set, and so does one with a tail twice, which
  has too many tails. `renamed`: a renaming gives another table, and that isn't normalized. `one_field`: for one field the
  tight table doesn't meet the condition of step REP46.
-/

namespace Cleap.Tests.REP88Six

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Count
open Cleap.Trace.Obs.FieldsEnv.Search (Setup search search_exact setup setup_good nodup_range Holds)
open Cleap.Tests.REP62Small Cleap.Tests.REP62Six

/-! ## Normalized tables -/

theorem no_differ {S : Setup} {s t : Nat} (h : differ S s t = true)
    (e : ∀ w, (w ∈ S.words ∧ Holds S s w) ↔ (w ∈ S.words ∧ Holds S t w)) : False := by
  obtain ⟨w, hw, h⟩ := List.any_eq_true.mp h
  have : has S s w = has S t w := Bool.eq_iff_iff.mpr
    ⟨fun h => ((e w).mp ⟨hw, h⟩).2, fun h => ((e w).mpr ⟨hw, h⟩).2⟩
  rw [this, bne_self_eq_false] at h
  cases h

/-- A normalized set of words has the empty word. -/
theorem has_nil {a b : Nat} {xs : List Nat} {F : List Nat → Prop} (h : Search.Tight xs F) (ha : a ∈ xs) (hb : b ∈ xs)
    (ne : a ≠ b) (hp : F [a, b]) : F [] := by
  obtain ⟨w, hw, e⟩ := h.some a ha [] .nil nofun
  have only : ∀ x ∈ w, x ∈ [a] := fun x hx => by
    by_cases e' : x = a
    · exact List.mem_singleton.mpr e'
    · exact nomatch e ▸ mem_without.mpr ⟨hx, e'⟩
  rcases one_word (h.word w hw).1 only with rfl | rfl
  · exact hw
  · have := h.one b hb _ _ hw hp (by
      rw [without_other ne, without_other ne, without_same])
    cases this

/-- **The search of step REP62 counts the sets.** -/
theorem counted {k d n : Nat} {ks : List Nat} {size : Nat} {p : Nat → Bool} {cert : List Nat} (h₂ : 2 ≤ k)
    (G : (setup k ks size).Good) (h : finds (setup k ks size) d n p cert = true) :
    Counts (Normal (List.range k)) n := by
  obtain ⟨sols, h, hl, hp, hd⟩ := finds_iff h
  have exact_ := search_exact G (nodup_range k) h
  refine ⟨sols.map fun s w => w ∈ (setup k ks size).words ∧ Holds (setup k ks size) s w, ?_, fun F => ?_, by
    rw [List.length_map, hl]⟩
  · clear exact_ h hl hp
    induction sols with
    | nil => exact .nil
    | cons s sols ih =>
      obtain ⟨h₁, h₃⟩ := Bool.and_eq_true_iff.mp hd
      refine List.nodup_cons.mpr ⟨fun h => ?_, ih h₃⟩
      obtain ⟨t, ht, e⟩ := List.mem_map.mp h
      exact no_differ (List.all_eq_true.mp h₁ t ht) fun w => iff_of_eq (congrFun e.symm w)
  · rw [List.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨T, N⟩ := (exact_ _).mpr ⟨s, hs, fun _ => Iff.rfl⟩
      let ws := (setup k ks size).words.filter fun w => has (setup k ks size) s w
      have e : (fun w => w ∈ (setup k ks size).words ∧ Holds (setup k ks size) s w) = members ws :=
        funext fun w => propext (List.mem_filter (p := fun w => has (setup k ks size) s w)).symm
      rw [e] at T N ⊢
      have m₀ : 0 ∈ List.range k := List.mem_range.mpr (by omega)
      have m₁ : 1 ∈ List.range k := List.mem_range.mpr (by omega)
      have h01 : [0, 1] ∈ ws := by
        match k, h₂ with
        | k + 2, _ =>
          have : List.range (k + 2) = 0 :: 1 :: (List.range k).map (· + 2) := by
            rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
          have N : (List.range (k + 2)).Pairwise fun x y => [x, y] ∈ ws := N
          exact (List.pairwise_cons.mp (this ▸ N)).1 1 List.mem_cons_self
      refine ⟨ws, tight_words.mpr ⟨T, has_nil T m₀ m₁ (by decide) h01, ?_⟩, N, rfl⟩
      exact List.Nodup.sublist List.filter_sublist
        (Search.nodup_of_map (σ := (setup k ks size).code) (G.apart ▸ nodup_range size))
    · rintro ⟨ws, T, N, rfl⟩
      obtain ⟨s, hs, e⟩ := (exact_ _).mp ⟨(tight_words.mp T).1, N⟩
      exact ⟨s, hs, funext fun w => propext (e w).symm⟩

/-- The setup for two letters. The certificate asks for the word that is empty without `0`, and then is done. -/
theorem found_two : finds (setup 2 [2, 1] 5) 4 1 (fun _ => true) [1, 0] = true := by decide +kernel

/-- The numbers of normalized tables. For fewer than two letters the number isn't used. -/
def normals : Nat → Nat
  | 2 | 3 => 1
  | 4 => 3
  | 5 => 21
  | 6 => 6
  | _ => 0

/-- **They are right.** -/
theorem normal_count : ∀ k, 2 ≤ k → Counts (Normal (List.range k)) (normals k)
  | 2, h => counted h (setup_good (by decide) (by decide +kernel)) found_two
  | 3, h => counted h good₃ found_three
  | 4, h => counted h good₄ found_four
  | 5, h => counted h good₅ found_five
  | 6, h => counted h good₆ found_six
  | k + 7, _ => .none fun _ ⟨_, T, N, _⟩ =>
      no_seven (nodup_range (k + 7)) (by rw [List.length_range]; omega) (tight_words.mp T).1 N

/-! ## Tables -/

section Tables
variable {α : Type} [DecidableEq α] {xs : List α}

/-- **The number of tables is `k!` times the number of normalized ones**, for two fields or more. -/
theorem table_count (hx : xs.Nodup) (h₂ : 2 ≤ xs.length) : Counts (Table xs) (fact xs.length * normals xs.length) :=
  tables hx (fun e => by rw [e] at h₂; exact nomatch h₂) (normal_count _ h₂)

theorem labeled : (List.range 8).map (fun k => fact k * normals k) = [0, 0, 2, 6, 72, 2520, 4320, 0] := by decide +kernel

/-- **No field**: one table. -/
theorem table_none : Counts (Table ([] : List α)) 1 := .one (a := members [[]]) fun F => by
  constructor
  · rintro ⟨ws, h, rfl⟩
    refine funext fun w => propext ⟨fun hw => ?_, fun hw => List.mem_singleton.mp hw ▸ h.empty⟩
    match w, h.over w hw with
    | [], _ => exact List.mem_cons_self
    | x :: _, h => exact nomatch h x List.mem_cons_self
  · rintro rfl
    exact ⟨[[]], ⟨List.mem_cons_self, List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩,
      fun w hw => by cases List.mem_singleton.mp hw; exact .nil,
      fun w hw => by cases List.mem_singleton.mp hw; exact nofun, nofun, nofun⟩, rfl⟩

theorem one_table (x : α) : Tight [[]] [x] where
  empty := List.mem_cons_self
  distinct := List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩
  nodup w hw := by cases List.mem_singleton.mp hw; exact .nil
  over w hw := by cases List.mem_singleton.mp hw; exact nofun
  each m hm u _ hs := by
    refine ⟨[], List.mem_cons_self, ?_⟩
    cases List.mem_singleton.mp hm
    match u, hs with
    | [], _ => rfl
    | y :: _, hs => exact ((hs y List.mem_cons_self).2 (List.mem_singleton.mp (hs y List.mem_cons_self).1)).elim
  once m _ w hw v hv _ := (List.mem_singleton.mp hw).trans (List.mem_singleton.mp hv).symm

/-- **One field**: one table, the empty tail alone. -/
theorem table_one (x : α) : Counts (Table [x]) 1 := .one (a := members [[]]) fun F => by
  constructor
  · rintro ⟨ws, h, rfl⟩
    refine funext fun w => propext ⟨fun hw => ?_, fun hw => List.mem_singleton.mp hw ▸ h.empty⟩
    rcases one_word (h.nodup w hw) (h.over w hw) with rfl | rfl
    · exact List.mem_cons_self
    · exact (h.no_single x hw).elim
  · rintro rfl
    exact ⟨_, one_table x, rfl⟩

/-- **But it doesn't test the field**, so the tails for one field are others: the empty one and the field. -/
theorem one_field (x : α) : ¬ Place [x] (members [[]]) ∧ Place [x] (members [[], [x]]) :=
  ⟨fun h => absurd (List.mem_singleton.mp <| show [x] ∈ ([[]] : List (List α)) from
    (iff_of_eq (congrFun (place_one.mp h) [x])).mpr (List.mem_cons_of_mem _ List.mem_cons_self)) nofun, place_one.mpr rfl⟩

end Tables

/-! ## Families -/

section Families
variable {c : Ty}

/-- **The number of families of the least size**, for any fields in any nesting. -/
theorem family_count (c : Ty) : Counts (Family c) (product (ways normals) (Leaf.all c).length) :=
  families fun k h₂ _ => normal_count k h₂

theorem family_numbers : product (ways normals) 1 = 1 ∧ product (ways normals) 2 = 2 ∧ product (ways normals) 3 = 48 ∧
    product (ways normals) 4 = 72 * 6 ^ 4 * 2 ^ 6 ∧ product (ways normals) 4 = 5971968 ∧
    product (ways normals) 5 = 2520 * 72 ^ 5 * 6 ^ 10 * 2 ^ 10 ∧
    product (ways normals) 6 = 4320 * 2520 ^ 6 * 72 ^ 15 * 6 ^ 20 * 2 ^ 15 ∧ product (ways normals) 7 = 0 := by
  decide +kernel

/-- **Four fields**: 5,971,968 sets of at most 57 tidy orders decide every client. By step REP58 none has fewer. -/
theorem four_families (h : (Leaf.all c).length = 4) : Counts (fun G => ∃ F : List (List (Leaf c) × List (Leaf c)),
    (∀ o ∈ F, Coins.Any.Chain.IsOrder o) ∧ Coins.Any.Chain.Decides F ∧ F.length ≤ 57 ∧ G = members F) 5971968 := by
  have := family_count c
  unfold Family at this
  rwa [h, family_numbers.2.2.2.2.1, show total low 4 = 57 from by decide +kernel] at this

/-- **Seven fields**: the bound of step REP46, 6,396 orders, isn't reached by tidy orders. -/
theorem seven_families (h : (Leaf.all c).length = 7) {F : List (List (Leaf c) × List (Leaf c))}
    (hF : ∀ o ∈ F, Coins.Any.Chain.IsOrder o) (hd : Coins.Any.Chain.Decides F) : 6396 < F.length := by
  refine Nat.lt_of_not_le fun hl => ?_
  have hc := family_count c
  rw [h, family_numbers.2.2.2.2.2.2.2] at hc
  obtain ⟨T, _, hT, h₀⟩ := hc
  have : members F ∈ T := (hT _).mpr ⟨F, hF, hd, by rw [h, show total low 7 = 6396 from by decide +kernel]; exact hl, rfl⟩
  rw [List.length_eq_zero_iff.mp h₀] at this
  cases this

end Families

/-! ## Controls -/

/-- **The same set from another list**: the only normalized table for three letters, read backwards. The lists differ. -/
theorem orders_equal : members table₃.reverse = members table₃ ∧ table₃.reverse ≠ table₃ :=
  ⟨funext fun _ => propext List.mem_reverse, by decide⟩

/-- **A list with a tail twice** gives the same set. It meets the condition too, but it has too many tails, and it isn't
tight. The set is counted, because of the list without the repetition. -/
theorem repeated : members ([0, 1] :: table₃) = members table₃ ∧ quick ([0, 1] :: table₃) (List.range 3) = true ∧
    low 3 < ([0, 1] :: table₃).length ∧ ¬ Tight ([0, 1] :: table₃) (List.range 3) ∧ Tight table₃ (List.range 3) :=
  ⟨funext fun _ => propext ⟨fun h => (List.mem_cons.mp h).elim (fun e => e ▸ by decide) id, List.mem_cons_of_mem _⟩,
    by decide +kernel, by decide +kernel, fun h => (List.nodup_cons.mp h.distinct).1 (by decide),
    (tight_quick (nodup_range 3) (by decide)).mpr (by decide +kernel)⟩

/-- Two letters change places. -/
def change (x : Nat) : Nat := if x = 0 then 1 else if x = 1 then 0 else x

/-- **A renaming that changes something** makes another table of a normalized one. It is tight, and it isn't normalized: its
pairs run along the new order of the letters, and along that only. -/
theorem renamed : let ws := table₄.map (List.map change)
    Tight ws (List.range 4) ∧ ¬ Runs ws (List.range 4) ∧ Runs ws [1, 0, 2, 3] ∧ arrange ws (List.range 4) = [1, 0, 2, 3] ∧
    members ws ≠ members table₄ :=
  ⟨(tight_quick (nodup_range 4) (by decide)).mpr (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel,
    fun e => absurd ((iff_of_eq (congrFun e [1, 0])).mp (by decide +kernel)) (by decide +kernel)⟩

/-- The table of step REP46 for four fields is one of the 72, and it isn't normalized. -/
theorem four_there : Table (digits 4) (members REP61Six.four) ∧ ¬ Runs REP61Six.four (digits 4) ∧
    Counts (Table (digits 4)) 72 :=
  ⟨⟨_, REP61Six.four_tight, rfl⟩, REP61Six.four_order.2.2, table_count REP61Six.four_digits.1 REP61Six.four_digits.2⟩

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP88Six.normal_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms normal_count
/-- info: 'Cleap.Tests.REP88Six.table_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms table_count
/-- info: 'Cleap.Tests.REP88Six.family_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms family_count
/-- info: 'Cleap.Tests.REP88Six.four_families' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four_families
/-- info: 'Cleap.Tests.REP88Six.seven_families' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven_families
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Count.Counts.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Counts.unique
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Count.families' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms families

end Cleap.Tests.REP88Six
