import Cleap.Tests.REP121Single
import Cleap.Tests.REP126One
import Cleap.Tests.REP126Two
import Cleap.Tests.REP126Three

/-!
# Cleap.Tests.REP126Four: no two extra lists of four fields (step REP126)

doc/TASK-LEAN-AFTER-1201.md; results in doc/reports/REPORT-REP126.md. A table for seven fields with 1,959 tails would have two
absent lists `p` and `q` in one of seven sizes (step REP117). Three of them have four fields in both lists.

* `holds`: the claims about six fields that the kernel has checked.
* `pairs`: the eighteen pairs of lists that step REP121 leaves, up to exchange and mirror image, and why each is impossible.
  **`no_pair`**: a table lacks none of them. `singletons`: the pair with one common field and the one with two.
* **`covered`**: every pair that goes with step REP121 is one of these, or its mirror image, in one order or the other.
* **`no_four`**: so with seven fields at most one of the two lists has four fields. `sizes_left`: four of the seven sizes are left.
* Controls. `real`, `real_words`: a table for six fields that lacks `4321`, and it has the words of the claims. `not_all`: so
  the claim without words doesn't hold. `lost`, `unready`, `other`: a certificate without its last step, a claim without
  those before it, and a wrong reason are refused.
-/

namespace Cleap.Tests.REP126

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Parts
open Absent (Word pos same same_iff)
open Rest (only common Final size)
open REP110 (S₆ good₆ cut)
open REP121 (possible)

/-! ## The claims -/

theorem holds : ∀ d ∈ before14, d.Holds 6 := by
  have next {T : List Claim} {ps : List Proof} {cs : List (List Nat)} (hT : ∀ d ∈ T, d.Holds 6)
      (h : proved S₆ (S₆.masks 11) (S₆.rows 11) 6 T ps cs = true) : ∀ d ∈ ps.map (·.toClaim) ++ T, d.Holds 6 :=
    proved_next good₆ (by decide) rfl (by decide +kernel) hT h
  exact next (next (next (next (next (next (next (next (next (next (next (next (next (next (nofun) proved0) proved1) proved2) proved3) proved4) proved5) proved6) proved7) proved8) proved9) proved10) proved11) proved12) proved13

/-! ## The pairs of lists -/

/-- The pairs, by places, and for each a reason. -/
def pairs : List (List Word × Reason) := [
  ([[3, 2, 1, 0], [5, 4, 3, 2]], ⟨3, [([1, 2, 4, 5, 6], 0)], []⟩),
  ([[3, 2, 1, 0], [4, 2, 1, 0]], ⟨6, [([0, 1, 4, 5, 3], 2), ([0, 2, 4, 5, 3], 1)], []⟩),
  ([[3, 2, 1, 0], [4, 3, 1, 0]], ⟨3, [([1, 2, 4, 5, 6], 0)], []⟩),
  ([[3, 2, 1, 0], [4, 3, 2, 0]], ⟨3, [([1, 2, 4, 5, 6], 0)], []⟩),
  ([[3, 2, 1, 0], [4, 3, 2, 1]], ⟨6, [([0, 1, 4, 5, 2], 3), ([0, 1, 4, 5, 3], 2), ([0, 2, 4, 5, 3], 1)], []⟩),
  ([[4, 2, 1, 0], [4, 3, 1, 0]], ⟨4, [([1, 2, 3, 5, 6], 0)], []⟩),
  ([[4, 2, 1, 0], [4, 3, 2, 0]], ⟨4, [([1, 2, 3, 5, 6], 0)], []⟩),
  ([[4, 2, 1, 0], [4, 3, 2, 1]], ⟨6, [([0, 1, 3, 5, 2], 4), ([0, 1, 4, 5, 3], 2), ([0, 2, 4, 5, 3], 1)], []⟩),
  ([[4, 3, 1, 0], [4, 3, 2, 0]], ⟨3, [([1, 2, 4, 5, 6], 0)], []⟩),
  ([[4, 3, 1, 0], [4, 3, 2, 1]], ⟨6, [([0, 1, 3, 5, 2], 4), ([0, 1, 4, 5, 2], 3), ([0, 2, 4, 5, 3], 1)], []⟩),
  ([[4, 3, 2, 0], [4, 3, 2, 1]], ⟨6, [([0, 1, 3, 5, 2], 4), ([0, 1, 4, 5, 2], 3), ([0, 1, 4, 5, 3], 2)], []⟩),
  ([[4, 3, 2, 1], [5, 3, 2, 1]], ⟨3, [([1, 0, 4, 6, 2], 5)], []⟩),
  ([[4, 3, 2, 1], [5, 4, 2, 1]], ⟨4, [([1, 0, 3, 6, 2], 5)], []⟩),
  ([[4, 3, 2, 1], [5, 4, 3, 1]], ⟨1, [([4, 0, 3, 6, 5], 2)], []⟩),
  ([[4, 3, 2, 1], [5, 4, 3, 2]], ⟨3, [([4, 0, 2, 6, 5], 1)], []⟩),
  ([[5, 3, 2, 1], [5, 4, 2, 1]], ⟨5, [([1, 0, 3, 6, 2], 4)], []⟩),
  ([[5, 3, 2, 1], [5, 4, 3, 1]], ⟨1, [([4, 0, 3, 6, 5], 2)], []⟩),
  ([[3, 2, 1, 0], [6, 5, 4, 3]], ⟨3, [], [([4, 5, 2, 1, 0], 6), ([6, 5, 4, 1, 2], 0)]⟩)]

theorem pairs_dead : (pairs.all fun d => dead 6 before14 d.1 d.2) = true := by decide +kernel

/-- **A table for seven fields lacks none of these pairs.** -/
theorem no_pair : ∀ d ∈ pairs, ∀ ws, ¬ Named 7 ws d.1 := deads_sound holds pairs_dead

/-- The only pair with one common field, and the only one with two. -/
theorem singletons (ws : List Word) :
    ¬ Named 7 ws [[3, 2, 1, 0], [6, 5, 4, 3]] ∧ ¬ Named 7 ws [[3, 2, 1, 0], [5, 4, 3, 2]] := by
  have key (g : List Word) (h : (pairs.any fun d => sames d.1 g) = true) : ¬ Named 7 ws g := by
    obtain ⟨d, hd, e⟩ := List.any_eq_true.mp h
    exact sames_eq e ▸ no_pair d hd ws
  exact ⟨key _ (by decide), key _ (by decide)⟩

/-! ## None is forgotten -/

/-- What step REP121 says of a part that lacks one list of four fields. -/
theorem part_possible {ws : List Word} {q : Word} (N : Named 6 ws [q]) (hq : q.Nodup) (oq : ∀ x ∈ q, x ∈ List.range 6)
    (h₄ : q.length = 4) : q ∈ possible :=
  REP121.ranked_four ⟨N.table, fun v hv => N.words v ((show Single.sure = sure 6 from by decide +kernel) ▸ hv)⟩ hq oq h₄

/-- Whether `q` is possible without the field `z`. -/
def fits (z : Nat) (q : Word) : Bool := possible.any (same (named 6 z q))

/-- Whether `q` is possible in each part without a field that only `p` has. -/
def goes (p q : Word) : Bool := p.all fun z => q.any (Nat.beq z) || fits z q

/-- The lists that are possible in some part. -/
def lists : List Word := (seqs (List.range 7) 4).filter fun q =>
  Nat.beq q.length 4 && (List.range 7).any fun z => !q.any (Nat.beq z) && fits z q

/-- Whether two lists are one of the pairs. -/
def there (p q : Word) : Bool := pairs.any fun d => sames d.1 [p, q]

/-- **Each two lists that are possible in all their parts are one of the pairs**, up to exchange and mirror image, unless
they have the same fields. -/
theorem covered : (lists.all fun p => lists.all fun q =>
    !(goes p q && goes q p) || p.all (fun x => q.any (Nat.beq x)) ||
      there p q || there q p || there (back 7 p) (back 7 q) || there (back 7 q) (back 7 p)) = true := by decide +kernel

theorem mem_any {x : Nat} {v : Word} : v.any (Nat.beq x) = true ↔ x ∈ v :=
  ⟨fun h => by obtain ⟨y, hy, e⟩ := List.any_eq_true.mp h; exact Nat.eq_of_beq_eq_true e ▸ hy,
    fun h => List.any_eq_true.mpr ⟨x, h, Nat.beq_refl x⟩⟩

theorem there_dead {p q : Word} (h : there p q = true) (ws : List Word) : ¬ Named 7 ws [p, q] := by
  obtain ⟨d, hd, e⟩ := List.any_eq_true.mp h
  exact sames_eq e ▸ no_pair d hd ws

/-- **With names**: no table for seven fields lacks two lists of four fields that aren't over the same fields. -/
theorem no_named {ws : List Word} {p q : Word} (N : Named 7 ws [p, q]) (hp : p.Nodup ∧ ∀ x ∈ p, x < 7)
    (hq : q.Nodup ∧ ∀ x ∈ q, x < 7) (lp : p.length = 4) (lq : q.length = 4) {a b : Nat} (ha : a ∈ p) (ha' : a ∉ q)
    (hb : b ∈ q) (hb' : b ∉ p) : False := by
  have S : Named 7 ws [q, p] := ⟨N.table.swap, N.words⟩
  -- a part without a field that only one list has lacks only the other
  have one {p q : Word} (N : Named 7 ws [p, q]) (hp : p.Nodup ∧ ∀ x ∈ p, x < 7) (hq : q.Nodup ∧ ∀ x ∈ q, x < 7)
      (lq : q.length = 4) {z : Nat} (hz : z ∈ p) (no : z ∉ q) : fits z q = true := by
    have le := Nat.lt_succ_iff.mp (hp.2 z hz)
    have P := N.part (n := 6) (fun g hg x hx => Nat.lt_succ_iff.mp (by
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hp.2 x hx
      · exact hq.2 x (List.mem_singleton.mp hg ▸ hx))) le
    have e : Parts.rest 6 z [p, q] = [named 6 z q] := by
      unfold Parts.rest
      rw [List.filter_cons, ite_eq_right fun h => avoids.mp h hz, List.filter_cons, ite_eq_left (avoids.mpr no)]
      rfl
    rw [e] at P
    refine List.any_eq_true.mpr ⟨_, part_possible P (nodup_map hq.1 fun x _ y _ => close_inj le x y) (fun x hx => ?_)
      ((List.length_map _).trans lq), same_iff.mpr rfl⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (close_lt (Nat.lt_succ_iff.mp (hq.2 y hy)) (fun e => no (e ▸ hy)) le)
  have all {p q : Word} (N : Named 7 ws [p, q]) (hp : p.Nodup ∧ ∀ x ∈ p, x < 7) (hq : q.Nodup ∧ ∀ x ∈ q, x < 7)
      (lq : q.length = 4) : goes p q = true := List.all_eq_true.mpr fun z hz => by
    by_cases c : z ∈ q
    · rw [mem_any.mpr c]; rfl
    · rw [one N hp hq lq hz c, Bool.or_true]
  have mem {p q : Word} (N : Named 7 ws [p, q]) (hp : p.Nodup ∧ ∀ x ∈ p, x < 7) (hq : q.Nodup ∧ ∀ x ∈ q, x < 7)
      (lq : q.length = 4) {z : Nat} (hz : z ∈ p) (no : z ∉ q) : q ∈ lists := by
    refine List.mem_filter.mpr ⟨mem_seqs_of hq.1 (fun x hx => List.mem_range.mpr (hq.2 x hx)) (Nat.le_of_eq lq), ?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.symm ▸ lq, List.any_eq_true.mpr ⟨z, List.mem_range.mpr (hp.2 z hz), ?_⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨avoids.mpr no, one N hp hq lq hz no⟩
  have c := List.all_eq_true.mp (List.all_eq_true.mp covered p (mem S hq hp lp hb hb')) q (mem N hp hq lq ha ha')
  rw [all N hp hq lq, all S hq hp lp] at c
  have ne : p.all (fun x => q.any (Nat.beq x)) = false := by
    cases e : p.all fun x => q.any (Nat.beq x) with
    | false => rfl
    | true => exact (ha' (mem_any.mp (List.all_eq_true.mp e a ha))).elim
  rw [ne] at c
  rcases Bool.or_eq_true_iff.mp c with c | c
  · rcases Bool.or_eq_true_iff.mp c with c | c
    · rcases Bool.or_eq_true_iff.mp c with c | c
      · exact there_dead c _ N
      · exact there_dead c _ S
    · exact there_dead c _ N.mirror
  · exact there_dead c _ S.mirror

/-! ## Any seven fields -/

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

/-- A list with four fields, at most three of them common, has one that the other hasn't. -/
theorem other_field (h₄ : p.length = 4) (h₃ : (common p q).length ≤ 3) : ∃ a ∈ p, a ∉ q := by
  have := Rest.only_length (p := p) (q := q)
  match e : only p q with
  | [] => rw [e, h₄, List.length_nil] at this; omega
  | a :: _ => exact ⟨a, Rest.mem_only.mp (e ▸ List.mem_cons_self)⟩

/-- **Of the two extra lists at most one has four fields**, if there are seven fields. No premise is left. -/
theorem no_four (h : Final ws xs p q) (hx : xs.Nodup) (h₇ : xs.length = 7) : p.length ≠ 4 := fun lp => by
  obtain ⟨le, ge, c₃, _⟩ := Rest.size_cases.mp h.size
  have lq : q.length = 4 := Nat.le_antisymm (lp ▸ le) ge
  obtain ⟨a, ha, ha'⟩ := other_field lp c₃
  obtain ⟨b, hb, hb'⟩ := other_field lq (Rest.common_swap h.hp.1 h.hq.1 ▸ c₃)
  obtain ⟨ys, P, _, vs, N⟩ := named_of h.surplus hx h.empty h.distinct (fun g hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨h.hp.1, h.hp.2, Nat.le_of_eq lp.symm, h.absent.1⟩
    · cases List.mem_singleton.mp hg
      exact ⟨h.hq.1, h.hq.2, ge, h.absent.2⟩)
  have on {x : α} (h : x ∈ xs) : x ∈ ys := P.mem_iff.mpr h
  have list {w : List α} (hw : w.Nodup ∧ ∀ x ∈ w, x ∈ xs) :
      (w.map (pos · ys)).Nodup ∧ ∀ k ∈ w.map (pos · ys), k < 7 :=
    ⟨nodup_map hw.1 fun x hx y hy => Absent.pos_inj (on (hw.2 x hx)) (on (hw.2 y hy)), fun k hk => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      exact h₇ ▸ P.length_eq ▸ Single.pos_lt (on (hw.2 x hx))⟩
  have out {w : List α} (hw : ∀ x ∈ w, x ∈ xs) {x : α} (hx : x ∈ xs) (no : x ∉ w) : pos x ys ∉ w.map (pos · ys) := fun h => by
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    exact no (Absent.pos_inj (on (hw y hy)) (on hx) e ▸ hy)
  rw [h₇] at N
  exact no_named N (list h.hp) (list h.hq) ((List.length_map _).trans lp) ((List.length_map _).trans lq)
    (List.mem_map_of_mem ha) (out h.hq.2 (h.hp.2 a ha) ha') (List.mem_map_of_mem hb) (out h.hp.2 (h.hq.2 b hb) hb')

/-- **Four sizes are left** of the seven of step REP117. -/
theorem sizes_left (h : Final ws xs p q) (hx : xs.Nodup) (h₇ : xs.length = 7) :
    size p q ∈ [(5, 4, 2), (5, 4, 3), (5, 5, 3), (6, 4, 3)] := by
  have no := no_four h hx h₇
  have all : ∀ s ∈ Rest.sevenSizes, s.1 ≠ 4 → s ∈ [(5, 4, 2), (5, 4, 3), (5, 5, 3), (6, 4, 3)] := by decide
  exact all _ h.size no

end

/-! ## Controls -/

/-- The second list of step REP121 that is possible, `4321`, with a table for six fields that lacks it. -/
def model : Word × Nat := REP121.models[1]

/-- The table. -/
def table : List Word := REP121.words 6 model.2

/-- **A real table**: it lacks one list, and its fields are named by their places. -/
theorem real : Named 6 table [[4, 3, 2, 1]] := by
  rw [show [4, 3, 2, 1] = model.1 from by decide]
  have h := List.all_eq_true.mp REP121.models_good model (List.getElem_mem _)
  unfold REP121.good at h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨Lacks.single.mpr (REP95.lacks_iff (by decide) h₁), fun v hv => by
    obtain ⟨x, hx, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp h₂ v ((show Single.sure = sure 6 from by decide +kernel) ▸ hv))
    exact same_iff.mp e ▸ hx⟩

/-- It has the words that the claims say it has, and not those that they exclude. -/
theorem real_words : ([[0, 1, 2, 4, 5], [1, 0, 4, 5, 2], [1, 0, 3, 5, 2]].all fun v => table.any (same v)) = true := by
  decide +kernel

/-- So the claim without words doesn't hold: a list alone is no reason. -/
theorem not_all : ¬ Claim.Holds 6 { gone := [[4, 3, 2, 1]] } := fun h => h _ _ (.inr rfl) real nofun nofun

/-- **A certificate without its last step is refused**, -/
theorem lost : proved S₆ (S₆.masks 11) (S₆.rows 11) 6 before13 claims13 (cut (certs13.dropLast.dropLast ++ [0]) []) = false := by
  decide +kernel

/-- and a claim without those before it, -/
theorem unready : proved S₆ (S₆.masks 11) (S₆.rows 11) 6 [] claims13 (cut certs13 []) = false := by decide +kernel

/-- and a reason in another part, or without one of its two words. -/
theorem other : dead 6 before14 [[3, 2, 1, 0], [5, 4, 3, 2]] ⟨1, [([1, 2, 4, 5, 6], 0)], []⟩ = false ∧
    dead 6 before14 [[3, 2, 1, 0], [6, 5, 4, 3]] ⟨3, [], [([4, 5, 2, 1, 0], 6)]⟩ = false := by decide +kernel

end Cleap.Tests.REP126

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.mem_sure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.mem_sure
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.turn_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.turn_inj
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.turn_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.turn_lt
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.turn_turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.turn_turn
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.turn_rev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.turn_rev
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.back_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.back_back
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.back_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.back_inj
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.mem_range_turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.mem_range_turn
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.back_sure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.back_sure
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Lacks.fewer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Lacks.fewer
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.Named.lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.Named.lt
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.mem_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.mem_back
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.Named.mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.Named.mirror
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.close_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.close_inj
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.close_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.close_lt
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.close_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.close_mono
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.avoids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.avoids
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.mem_rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.mem_rest
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.Named.part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.Named.part
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.Claim.Holds.mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.Claim.Holds.mirror
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.sames_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.sames_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.within_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.within_sub
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.Claim.covers_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.Claim.covers_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.follows_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.follows_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.dead_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.dead_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.deads_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.deads_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.fields_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.fields_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.proved_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.proved_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.proved_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.proved_next
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Parts.named_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Parts.named_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.bits_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.bits_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.owns_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.owns_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.clear_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.clear_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.quiet_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.quiet_or
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.Fits.clear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.Fits.clear
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.Fits.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.Fits.add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.fits_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.fits_start
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.fits_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.fits_push
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.walk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.bits_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.bits_own
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.closed_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.closed_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.refuted_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.refuted_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.join_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.join_part
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Quiet.shared_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Quiet.shared_sound
/-- info: 'Cleap.Tests.REP126.holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.holds
/-- info: 'Cleap.Tests.REP126.pairs_dead' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.pairs_dead
/-- info: 'Cleap.Tests.REP126.no_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.no_pair
/-- info: 'Cleap.Tests.REP126.singletons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.singletons
/-- info: 'Cleap.Tests.REP126.part_possible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.part_possible
/-- info: 'Cleap.Tests.REP126.covered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.covered
/-- info: 'Cleap.Tests.REP126.mem_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.mem_any
/-- info: 'Cleap.Tests.REP126.there_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.there_dead
/-- info: 'Cleap.Tests.REP126.no_named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.no_named
/-- info: 'Cleap.Tests.REP126.other_field' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.other_field
/-- info: 'Cleap.Tests.REP126.no_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.no_four
/-- info: 'Cleap.Tests.REP126.sizes_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.sizes_left
/-- info: 'Cleap.Tests.REP126.real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.real
/-- info: 'Cleap.Tests.REP126.real_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.real_words
/-- info: 'Cleap.Tests.REP126.not_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.not_all
/-- info: 'Cleap.Tests.REP126.lost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.lost
/-- info: 'Cleap.Tests.REP126.unready' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.unready
/-- info: 'Cleap.Tests.REP126.other' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.other
/-- info: 'Cleap.Tests.REP126.proved0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved0
/-- info: 'Cleap.Tests.REP126.proved1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved1
/-- info: 'Cleap.Tests.REP126.proved2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved2
/-- info: 'Cleap.Tests.REP126.proved3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved3
/-- info: 'Cleap.Tests.REP126.proved4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved4
/-- info: 'Cleap.Tests.REP126.proved10' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved10
/-- info: 'Cleap.Tests.REP126.proved11' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved11
/-- info: 'Cleap.Tests.REP126.proved12' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved12
/-- info: 'Cleap.Tests.REP126.proved13' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved13
/-- info: 'Cleap.Tests.REP126.proved5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved5
/-- info: 'Cleap.Tests.REP126.proved6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved6
/-- info: 'Cleap.Tests.REP126.proved7' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved7
/-- info: 'Cleap.Tests.REP126.proved8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved8
/-- info: 'Cleap.Tests.REP126.proved9' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP126.proved9
