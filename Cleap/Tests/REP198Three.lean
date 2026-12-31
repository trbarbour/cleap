import Cleap.Tests.REP120Kinds
import Cleap.Tests.REP183Faces
import Cleap.Tests.REP198Weights

/-!
# Cleap.Tests.REP198Three: three tight faces that need 1,966 tails (step REP198)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP198"; results in doc/reports/REPORT-REP198.md. With seven fields each list of tails that is enough
has 1,957 tails or more, and by step REP183 those with four tight faces have 1,969. Three tight faces go together in 85 ways, up to
names and direction. Here is the strongest one of those whose pairs of fields are in one order. `REP198Weights` has weights for the
demands that its 799 tails leave.

* **`least_tails`**: tails with numbers that serve all demands, among them those 799, are 1,966 or more.
* **`kind_least`**: the same whatever the names of the fields. **`no_table`**: so no table with 1,961 tails has these faces.
* **`possible`**: there are tails that serve all demands and have these three tight faces. So the premises can be met.
* Controls: `wrong_weight`, `wrong_tail`, `other_kind`.
-/

namespace Cleap.Tests.REP198

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Weights
open Cleap.Trace.Obs.FieldsEnv.Rest (More)
open Cleap.Trace.Obs.FieldsEnv.Absent (Upto upto has has_iff within within_iff tight_same)
open Reuse
open Cleap.Tests.REP163 (fields fields_nodup cap fresh_nodup)
open Cleap.Tests.REP74 (six)
open Cleap.Tests.REP94 (words)
open Cleap.Tests.REP120 (face face_tight)
open Cleap.Tests.REP183 (Good good_map in_fields)
open Cleap.Tests.REP184 (trie walk_parts part)

set_option Elab.async false
set_option maxRecDepth 100000
attribute [-instance] Fin.instLinearOrderPackage

/-! ## The tails of the arrangement -/

theorem kept_nodup : kept.Nodup :=
  (fresh_nodup (f := Open.place [1957, 326, 65, 16, 5, 2, 1] []) (seen := 0) (by decide +kernel)).1

theorem kept_size : kept.length = 799 := by decide +kernel

theorem of_words {w : List Nat} : ∀ {seen : List Nat} {k : Absent.Kind}, w ∈ words seen k → ∃ b ∈ k, w ∈ face b.1 b.2
  | _, [], h => nomatch h
  | _, b :: _, h => (List.mem_append.mp h).elim (fun h => ⟨b, List.mem_cons_self, (List.mem_filter.mp h).1⟩)
      fun h => (of_words h).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

/-- Each face is in the arrangement, and holds all tails of the arrangement that lack its field. -/
def whole (b : Nat × Nat) : Bool :=
  within 7 (face b.1 b.2) kept && within 7 (kept.filter fun w => !has b.1 w) (face b.1 b.2)

theorem all_whole : kind.all whole = true := by decide +kernel

theorem small : ∀ b ∈ kind, b.1 ≤ 6 ∧ b.2 < 6 := by decide

theorem mem_face {b : Nat × Nat} (hb : b ∈ kind) {w : List Nat} : w ∈ face b.1 b.2 ↔ w ∈ kept ∧ b.1 ∉ w := by
  obtain ⟨h₁, h₂⟩ := Absent.and_iff.mp (List.all_eq_true.mp all_whole b hb)
  refine ⟨fun h => ⟨within_iff (by decide) h₁ w h, fun hm => ?_⟩, fun ⟨h, no⟩ => within_iff (by decide) h₂ w (List.mem_filter.mpr ⟨h, ?_⟩)⟩
  · exact (mem_without.mp ((face_tight (small b hb).1 (small b hb).2).over w h _ hm)).2 rfl
  · cases e : has b.1 w with
    | false => rfl
    | true => exact absurd (has_iff.mp e) no

/-! ## The bound -/

/-- **With this arrangement they are 1,966 or more.** -/
theorem least_tails {V : List (List Nat)} (G : Good V) (there : ∀ w ∈ kept, w ∈ V) : 1966 ≤ V.length := by
  obtain ⟨loads, all⟩ := walk_sound (walk_parts root part0 part1 part2 part3 part4 part5 part6) fields_nodup (Nat.le_refl 7)
  have h := least (D := cap) G.serves fields_nodup kept_nodup there
    (fun w hw => (loads w (G.nodup w hw) (G.over w hw)).1 List.not_mem_nil) all
    fun w hw => (loads w (G.nodup w (there w hw)) (G.over w (there w hw))).2 hw
  rw [kept_size, show cap = 65535 from rfl] at h
  omega

/-! ## Any fields -/

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α}

/-- Seven names have numbers. -/
theorem numbers (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) {g : Nat → α} (inj : ∀ x ≤ 6, ∀ y ≤ 6, g x = g y → x = y) :
    ∃ f : α → Nat, (∀ x ∈ fields, f (g x) = x) ∧ (∀ y, g (f y) = y) ∧ ∀ y, f y ∈ fields := by
  have onto : ∀ y, ∃ x ∈ fields, g x = y := fun y => by
    have n : (fields.map g).Nodup := nodup_map fields_nodup fun x hx y hy => inj x (in_fields.mp hx) y (in_fields.mp hy)
    exact List.mem_map.mp ((Rest.same_fields n (fun x _ => all x) (by rw [h₇, List.length_map]; decide) y).mp (all y))
  let f (y : α) : Nat := ((fields.find? fun x => decide (g x = y)).getD 0)
  have spec (y : α) : f y ∈ fields ∧ g (f y) = y := by
    show ((fields.find? fun x => decide (g x = y)).getD 0) ∈ fields ∧ g ((fields.find? fun x => decide (g x = y)).getD 0) = y
    match e : fields.find? fun x => decide (g x = y) with
    | none =>
      obtain ⟨x, hx, h⟩ := onto y
      exact absurd (decide_eq_true h) (List.find?_eq_none.mp e x hx)
    | some x =>
      have s := List.find?_some e
      exact ⟨List.mem_of_find?_eq_some e, of_decide_eq_true s⟩
  exact ⟨f, fun x hx => inj _ (in_fields.mp (spec _).1) _ (in_fields.mp hx) (spec _).2, fun y => (spec y).2, fun y => (spec y).1⟩

/-- **Tails with these three faces are 1,966 or more**, whatever the names `g` of the fields. -/
theorem kind_least (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (P : Passes ws (wanted xs) xs) (hn : ∀ w ∈ ws, w.Nodup)
    {g : Nat → α} (inj : ∀ x ≤ 6, ∀ y ≤ 6, g x = g y → x = y)
    (tails : ∀ b ∈ kind, ∀ w ∈ face b.1 b.2, w.map g ∈ ws) : 1966 ≤ ws.length := by
  obtain ⟨f, fg, gf, into⟩ := numbers h₇ all inj
  have G := good_map hx P hn fg gf into all
  rw [← List.length_map (f := List.map f) (as := ws)]
  refine least_tails G fun w hw => ?_
  obtain ⟨b, hb, hw⟩ := of_words hw
  refine List.mem_map.mpr ⟨_, tails b hb w hw, ?_⟩
  rw [List.map_map]
  exact (List.map_congr_left fun x h => fg x (mem_without.mp ((face_tight (small b hb).1 (small b hb).2).over w hw x h)).1).trans
    (List.map_id' w)

/-- **No table with 1,961 tails has these three faces.** -/
theorem no_table (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (W : More 4 ws xs)
    {g : Nat → α} (inj : ∀ x ≤ 6, ∀ y ≤ 6, g x = g y → x = y) :
    ¬ ∀ b ∈ kind, ∀ w ∈ face b.1 b.2, w.map g ∈ ws := fun tails => by
  have := kind_least hx h₇ all W.passes W.nodup inj tails
  rw [REP183.size h₇ W] at this
  exact absurd this (by decide)

end

/-! ## The premises can be met -/

/-- The arrangement and all tails that have the three fields. -/
def most : List (List Nat) := kept ++ (seqs fields 7).filter fun w => kind.all fun b => has b.1 w

theorem mem_most {w : List Nat} : w ∈ most ↔ w ∈ kept ∨ (w.Nodup ∧ ∀ x ∈ w, x ∈ fields) ∧ ∀ b ∈ kind, b.1 ∈ w := by
  unfold most
  rw [List.mem_append, List.mem_filter, List.all_eq_true]
  refine or_congr .rfl (and_congr ⟨fun h => ⟨nodup_of_mem_seqs h, of_mem_seqs h⟩, fun h => ?_⟩ ?_)
  · exact mem_seqs_of h.1 h.2 (length_le_of_nodup h.1 h.2)
  · exact forall_congr' fun b => imp_congr .rfl has_iff

/-- A tail of the arrangement lacks one of the three fields. -/
theorem kept_lacks {w : List Nat} (h : w ∈ kept) : ∃ b ∈ kind, b.1 ∉ w :=
  (of_words h).imp fun _ h => ⟨h.1, ((mem_face h.1).mp h.2).2⟩

/-- **There are tails that serve all demands and have these three tight faces.** -/
theorem possible : Good most ∧ (∀ w ∈ kept, w ∈ most) ∧
    ∀ b ∈ kind, Tight (keep (without b.1 fields) most) (without b.1 fields) := by
  have own {w : List Nat} (h : w ∈ kept) : w.Nodup ∧ ∀ x ∈ w, x ∈ fields := by
    obtain ⟨b, hb, h⟩ := of_words h
    have F := face_tight (small b hb).1 (small b hb).2
    exact ⟨F.nodup w h, fun x hx => (mem_without.mp (F.over w h x hx)).1⟩
  have good : ∀ w ∈ most, w.Nodup ∧ ∀ x ∈ w, x ∈ fields := fun w hw => (mem_most.mp hw).elim own And.left
  have nodup : most.Nodup := List.nodup_append.mpr ⟨kept_nodup, (seqs_nodup 7 fields_nodup).sublist List.filter_sublist, fun a ha b hb e => by
    obtain ⟨c, hc, no⟩ := kept_lacks ha
    exact no (e ▸ has_iff.mp (List.all_eq_true.mp (List.mem_filter.mp hb).2 c hc))⟩
  refine ⟨⟨fun w hw => (good w hw).1, fun w hw => (good w hw).2, fun m hm u hu => ?_⟩, fun w hw => mem_most.mpr (.inl hw), fun b hb => ?_⟩
  · obtain ⟨hn, hs⟩ := Extra.mem_targets.mp hu
    by_cases c : ∃ b ∈ kind, b.1 ≠ m ∧ b.1 ∉ u
    · -- a face serves the demand
      obtain ⟨b, hb, ne, no⟩ := c
      obtain ⟨w, hw, e⟩ := (face_tight (small b hb).1 (small b hb).2).each m (mem_without.mpr ⟨hm, ne.symm⟩) u hn fun x hx =>
        ⟨mem_without.mpr ⟨(hs x hx).1, fun e => no (e ▸ hx)⟩, (hs x hx).2⟩
      exact ⟨w, mem_most.mpr (.inl ((mem_face hb).mp hw).1), e⟩
    · -- the demand with its field has all three
      have no : m ∉ u := fun h => (hs m h).2 rfl
      refine ⟨m :: u, mem_most.mpr (.inr ⟨⟨List.nodup_cons.mpr ⟨no, hn⟩, fun x hx => (List.mem_cons.mp hx).elim (· ▸ hm) fun h => (hs x h).1⟩,
        fun b hb => ?_⟩), ?_⟩
      · by_cases e : b.1 = m
        · exact e ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (Decidable.byContradiction fun h => c ⟨b, hb, e, h⟩)
      · unfold without
        rw [List.filter_cons_of_neg (by rw [decide_eq_true rfl]; exact Bool.false_ne_true)]
        exact List.filter_eq_self.mpr fun x hx => by rw [decide_eq_false (hs x hx).2]; rfl
  · refine tight_same (face_tight (small b hb).1 (small b hb).2) (nodup.sublist List.filter_sublist) fun w => ?_
    rw [mem_keep, mem_face hb, mem_most]
    constructor
    · rintro ⟨h, over⟩
      have no : b.1 ∉ w := fun h => (mem_without.mp (over _ h)).2 rfl
      exact ⟨h.resolve_right fun h => no (h.2 b hb), no⟩
    · exact fun ⟨h, no⟩ => ⟨.inl h, fun x hx => mem_without.mpr ⟨(own h).2 x hx, fun e => no (e ▸ hx)⟩⟩

/-! ## Controls -/

/-- **A weight that is too large is refused.** The tail `01234` carries 65,534 of at most 65,535. With two more on its demand `[3, 0, 1, 2, 4]` it carries too much. -/
theorem wrong_weight : weights.getD 209 0 ≠ 0 ∧
    Nat.beq (part cap (trie (weights.set 209 (weights.getD 209 0 + 2 * 2 ^ 48))) kept 0 [] [1, 2, 3, 4, 5, 6]) 0 = true := by decide +kernel

/-- **A tail that isn't in the arrangement is refused** as one that carries nothing. -/
theorem wrong_tail : [0, 1, 2, 3, 4] ∉ kept ∧
    Nat.beq (part cap (trie weights) [[0, 1, 2, 3, 4]] 0 [] [1, 2, 3, 4, 5, 6]) 0 = true := by decide +kernel

/-- Another arrangement with the same missing fields. Its bound is only 1,958, and step REP120 couldn't exclude it. -/
def other : List (List Nat) := words [] [(2, 0), (3, 0), (4, 0)]

/-- **The weights don't exclude a compatible arrangement**: of its tails some carry weight. -/
theorem other_kind : other.length = 799 ∧ Nat.beq (part cap (trie weights) other 0 [] [1, 2, 3, 4, 5, 6]) 0 = true := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP198.root' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.root
/-- info: 'Cleap.Tests.REP198.part0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.part0
/-- info: 'Cleap.Tests.REP198.part1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.part1
/-- info: 'Cleap.Tests.REP198.part2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.part2
/-- info: 'Cleap.Tests.REP198.part3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.part3
/-- info: 'Cleap.Tests.REP198.part4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.part4
/-- info: 'Cleap.Tests.REP198.part5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.part5
/-- info: 'Cleap.Tests.REP198.part6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.part6
/-- info: 'Cleap.Tests.REP198.kept_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.kept_nodup
/-- info: 'Cleap.Tests.REP198.kept_size' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.kept_size
/-- info: 'Cleap.Tests.REP198.of_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.of_words
/-- info: 'Cleap.Tests.REP198.all_whole' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.all_whole
/-- info: 'Cleap.Tests.REP198.small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.small
/-- info: 'Cleap.Tests.REP198.mem_face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.mem_face
/-- info: 'Cleap.Tests.REP198.least_tails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.least_tails
/-- info: 'Cleap.Tests.REP198.numbers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.numbers
/-- info: 'Cleap.Tests.REP198.kind_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.kind_least
/-- info: 'Cleap.Tests.REP198.no_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.no_table
/-- info: 'Cleap.Tests.REP198.mem_most' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.mem_most
/-- info: 'Cleap.Tests.REP198.kept_lacks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.kept_lacks
/-- info: 'Cleap.Tests.REP198.possible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.possible
/-- info: 'Cleap.Tests.REP198.wrong_weight' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.wrong_weight
/-- info: 'Cleap.Tests.REP198.wrong_tail' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.wrong_tail
/-- info: 'Cleap.Tests.REP198.other_kind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP198.other_kind

end Cleap.Tests.REP198
