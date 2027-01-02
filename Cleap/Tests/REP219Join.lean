import Cleap.Tests.REP219Fifth
import Cleap.Tests.REP219Sides

/-!
# Cleap.Tests.REP219Join: four faces that agree, and no fifth one (step REP219)

doc/TASK-LEAN-AFTER-1702.md (#1763), "REP219"; results in doc/reports/REPORT-REP219.md. A table for the fields `0` to `6` lacks `0, 1, 2`, a
list `a` of the fields `0` to `4`, a list `b` of `0, 1, 2, 5, 6`, and other lists that have all of the fields `3` to `6`.

* `part ws o`: the table without field `o`, with the fields `0` to `5` by other names. **`meets`**: two such parts agree on the words
  without either field.
* **`four`**: the parts without `6`, `5`, `4` and `3` are one of 48 quadruples of the 40 tables. `all_pairs`, `all_quads`: these are all
  pairs and quadruples that agree.
* **`no_fifth`**: none of them has a part without field 0, 1 or 2 that lacks nothing.
* **`class_h`**: so there is no table in class `H`, where the fourth list has the fields `3` to `6` and one of `0, 1, 2`. `class_h_any`: the
  same for any seven fields.
* Controls: `accepted`, `wrong_names`, `each_certificate`, `spoiled`.
-/

namespace Cleap.Tests.REP219

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Reuse Open Open.Shared
open Absent (Word)
open REP150 (S₆ good₆)
open REP194 (course turn undo name wordOf words_at unpack)

attribute [-instance] Fin.instLinearOrderPackage

set_option Elab.async false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 2000

/-! ## The parts -/

/-- The new names of the fields 0 to 6 without field `o`, and the fields that have the names 0 to 5. -/
def to (o x : Nat) : Nat := (match o with
  | 6 => [0, 1, 2, 3, 4, 5, 6] | 5 => [0, 1, 2, 3, 4, 7, 5] | 4 => [0, 1, 2, 5, 7, 3, 4] | 3 => [0, 1, 2, 7, 5, 3, 4]
  | 2 => [0, 1, 7, 2, 3, 4, 5] | 1 => [0, 7, 1, 2, 3, 4, 5] | _ => [7, 0, 1, 2, 3, 4, 5]).getD x x
def back (o x : Nat) : Nat := (match o with
  | 6 => [0, 1, 2, 3, 4, 5] | 5 => [0, 1, 2, 3, 4, 6] | 4 => [0, 1, 2, 5, 6, 3] | 3 => [0, 1, 2, 5, 6, 4]
  | 2 => [0, 1, 3, 4, 5, 6] | 1 => [0, 2, 3, 4, 5, 6] | _ => [1, 2, 3, 4, 5, 6]).getD x x

theorem names_right : ∀ o < 7, (∀ x < 7, x ≠ o → to o x < 6 ∧ back o (to o x) = x) ∧
    ∀ x < 6, back o x < 7 ∧ back o x ≠ o ∧ to o (back o x) = x := by
  decide

/-- **The table without field `o`.** -/
def part (ws : List Word) (o : Nat) : List Word := (keep (without o (List.range 7)) ws).map (List.map (to o))

theorem mem_rest {o x : Nat} : x ∈ without o (List.range 7) ↔ x < 7 ∧ x ≠ o := mem_without.trans (and_congr_left' List.mem_range)

theorem mem_part {ws : List Word} {o : Nat} (ho : o < 7) {v : Word} (hv : ∀ x ∈ v, x < 6) : v ∈ part ws o ↔ v.map (back o) ∈ ws := by
  obtain ⟨h₁, h₂⟩ := names_right o ho
  refine ⟨fun h => ?_, fun h => List.mem_map.mpr ⟨_, mem_keep.mpr ⟨h, fun x hx => ?_⟩, ?_⟩⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    obtain ⟨hw, ow⟩ := mem_keep.mp hw
    have e : (w.map (to o)).map (back o) = w := by
      rw [List.map_map]
      exact (List.map_congr_left fun x hx => (h₁ x (mem_rest.mp (ow x hx)).1 (mem_rest.mp (ow x hx)).2).2).trans (List.map_id' w)
    rwa [e]
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact mem_rest.mpr ⟨(h₂ y (hv y hy)).1, (h₂ y (hv y hy)).2.1⟩
  · rw [List.map_map]
    exact (List.map_congr_left fun x hx => (h₂ x (hv x hx)).2.2).trans (List.map_id' v)

theorem part_lacks {ws gone : List Word} (S : Lacks ws gone (List.range 7)) {o : Nat} (ho : o < 7) :
    Lacks (part ws o) ((keep (without o (List.range 7)) gone).map (List.map (to o))) (List.range 6) := by
  obtain ⟨h₁, h₂⟩ := names_right o ho
  refine ((S.part o).rename (f := to o) (fun x hx y hy e => ?_) fun g hg => (mem_keep.mp hg).2).congr fun x => ?_
  · rw [← (h₁ x (mem_rest.mp hx).1 (mem_rest.mp hx).2).2, e, (h₁ y (mem_rest.mp hy).1 (mem_rest.mp hy).2).2]
  · rw [List.mem_map, List.mem_range]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ (h₁ y (mem_rest.mp hy).1 (mem_rest.mp hy).2).1,
      fun hx => ⟨back o x, mem_rest.mpr ⟨(h₂ x hx).1, (h₂ x hx).2.1⟩, (h₂ x hx).2.2⟩⟩

/-! ## When two parts agree -/

/-- Whether two numbers have the same words without field `x`. -/
noncomputable def agree (x m n : Nat) : Bool := Nat.beq (Nat.land m (lacking x)) (Nat.land n (lacking x))

theorem lacking_right : ([3, 4, 5].all fun x => Nat.blt (lacking x) (2 ^ 1957) && (List.range 1957).all fun c =>
    (lacking x).testBit c == !(wordOf c).contains x) = true := by decide +kernel

/-- The names `n` bring the part without `p` to that without `o`, for words without field `x`. -/
def Fit (o p x n : Nat) : Prop := o < 7 ∧ p < 7 ∧ n < 6 ∧ x ∈ [3, 4, 5] ∧
  ∀ y < 6, y ≠ x → name (undo n) y < 6 ∧ back p (name (undo n) y) = back o y

instance {o p x n : Nat} : Decidable (Fit o p x n) := by unfold Fit; infer_instance

theorem same_words {ws : List Word} {o p x n : Nat} (F : Fit o p x n) {v : Word} (hv : v ∈ S₆.words) (hx : x ∉ v) :
    v ∈ part ws o ↔ v ∈ (part ws p).map (turn n) := by
  obtain ⟨ho, hp, hn, _, h⟩ := F
  have ov : ∀ y ∈ v, y < 6 := fun y hy => List.mem_range.mp ((good₆.only v hv).2.1 y hy)
  have h' : ∀ y ∈ v, name (undo n) y < 6 ∧ back p (name (undo n) y) = back o y := fun y hy => h y (ov y hy) fun e => hx (e ▸ hy)
  have lt : n < 12 := Nat.lt_trans hn (by decide)
  have e : turn (undo n) v = v.map (name (undo n)) := ite_eq_left ((REP194.undo_same lt).mpr hn)
  have step : v ∈ (part ws p).map (turn n) ↔ turn (undo n) v ∈ part ws p := by
    rw [List.mem_map]
    refine ⟨fun ⟨w, hw, c⟩ => by rw [← c, REP194.undo_turn lt]; exact hw, fun hw => ⟨_, hw, ?_⟩⟩
    have := REP194.undo_turn (REP194.undo_lt lt) v
    rwa [(by decide : ∀ n < 12, undo (undo n) = n) n lt] at this
  rw [step, e, mem_part ho ov, mem_part hp fun y hy => by obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact (h' z hz).1, List.map_map]
  rw [show v.map (back p ∘ name (undo n)) = v.map (back o) from List.map_congr_left fun y hy => (h' y hy).2]

/-- **Two parts of a table agree.** -/
theorem meets {ws : List Word} {o p x n a b : Nat} (F : Fit o p x n) (ha : Shows a (part ws o)) (hb : Shows b ((part ws p).map (turn n))) :
    agree x a b = true := by
  refine Nat.beq_eq.mpr (Nat.eq_of_testBit_eq fun i => ?_)
  have L := List.all_eq_true.mp lacking_right x F.2.2.2.1
  obtain ⟨small, L⟩ := Bool.and_eq_true_iff.mp L
  show (a &&& lacking x).testBit i = (b &&& lacking x).testBit i
  rw [Nat.testBit_and, Nat.testBit_and]
  cases c : (lacking x).testBit i with
  | false => rw [Bool.and_false, Bool.and_false]
  | true =>
    have lt : i < 1957 := Nat.lt_of_not_le fun le => by
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.blt_eq.mp small) (Nat.pow_le_pow_right (by decide) le))] at c
      cases c
    have l := List.all_eq_true.mp L i (List.mem_range.mpr lt)
    rw [c] at l
    have hx : x ∉ wordOf i := fun h => by rw [List.contains_iff_mem.mpr h] at l; exact absurd l (by decide)
    have m := word_mem lt
    have e : S₆.code (wordOf i) = i := Learn.code_at good₆ (words_at i lt)
    rw [Bool.and_true, Bool.and_true, Bool.eq_iff_iff, ← e]
    exact (ha _ m).trans ((same_words F m hx).trans (hb _ m).symm)

/-! ## All pairs and quadruples -/

def face (i : Nat) : Face := forty.getD i ⟨0, 0, 0, [], 0, 0, 0, 0, 0⟩

/-- Two parts of one side: without 6 and without 5, or without 4 and without 3. -/
noncomputable def pair (e f : Face) : Bool := Absent.same e.list f.list && agree 5 e.table f.table

/-- Two parts of different sides. -/
noncomputable def cross (e f g h : Face) : Bool := agree 4 e.table g.n₅ && (agree 3 e.table h.n₄ && (agree 4 f.table g.n₃ && agree 3 f.table h.n₁))

theorem all_pairs : ((List.range 40).all fun i => (List.range 40).all fun j => pair (face i) (face j) == pairs.contains (i, j)) = true := by
  decide +kernel

/-- Whether `quads` has just the pairs that agree with one of the given ones. -/
noncomputable def complete (ps : List (Nat × Nat)) : Bool := ps.all fun p => pairs.all fun r =>
  cross (face p.1) (face p.2) (face r.1) (face r.2) == quads.contains (p.1, p.2, r.1, r.2)

theorem first_quads : complete (pairs.take 36) = true := by decide +kernel
theorem other_quads : complete (pairs.drop 36) = true := by decide +kernel

theorem all_quads : ∀ p ∈ pairs, ∀ r ∈ pairs, (cross (face p.1) (face p.2) (face r.1) (face r.2) == quads.contains (p.1, p.2, r.1, r.2)) = true := by
  intro p hp r hr
  rw [← List.take_append_drop 36 pairs] at hp
  exact List.all_eq_true.mp ((List.mem_append.mp hp).elim (List.all_eq_true.mp first_quads p) (List.all_eq_true.mp other_quads p)) r hr

/-- **40 tables, 72 pairs, 48 quadruples**, each once. -/
theorem numbers : forty.length = 40 ∧ pairs.length = 72 ∧ quads.length = 48 ∧ pairs.Nodup ∧ quads.Nodup ∧
    (quads.all fun q => pairs.contains (q.1, q.2.1) && pairs.contains (q.2.2.1, q.2.2.2)) = true := by decide +kernel

theorem face_at {e : Face} (h : e ∈ forty) : ∃ i < 40, face i = e := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, hi, (List.getElem_eq_getD (h := hi) _).symm.trans e⟩

section
variable {ws gone : List Word} {a b : Word}

/-- **The four parts are one of the 48 quadruples.** -/
theorem four (S : Lacks ws gone (List.range 7)) (ha : a.Perm [0, 1, 2, 3, 4]) (hb : b.Perm [0, 1, 2, 5, 6])
    (h₆ : keep (without 6 (List.range 7)) gone = [[0, 1, 2], a]) (h₅ : keep (without 5 (List.range 7)) gone = [[0, 1, 2], a])
    (h₄ : keep (without 4 (List.range 7)) gone = [[0, 1, 2], b]) (h₃ : keep (without 3 (List.range 7)) gone = [[0, 1, 2], b]) :
    ∃ q ∈ quads, Shows (face q.1).table (part ws 6) ∧ Shows (face q.2.1).table (part ws 5) ∧ Shows (face q.2.2.1).table (part ws 4) ∧
      Shows (face q.2.2.2).table (part ws 3) := by
  have go {o : Nat} (ho : o < 7) {q : Word} (h : keep (without o (List.range 7)) gone = [[0, 1, 2], q])
      (p : (q.map (to o)).Perm (List.range 5)) (z : [0, 1, 2].map (to o) = [0, 1, 2]) := by
    have T := part_lacks S ho
    rw [h] at T
    replace T : Lacks (part ws o) [[0, 1, 2].map (to o), q.map (to o)] (List.range 6) := T
    rw [z] at T
    exact side T p
  have same {o p : Nat} {q : Word} (oq : ∀ x ∈ q, to o x = to p x) : q.map (to o) = q.map (to p) := List.map_congr_left oq
  obtain ⟨e, he, le, e₀, _⟩ := go (o := 6) (by decide) h₆ (ha.map _) rfl
  obtain ⟨f, hf, lf, f₀, _⟩ := go (o := 5) (by decide) h₅ (ha.map _) rfl
  obtain ⟨g, hg, lg, g₀, g₅, _, g₃, _⟩ := go (o := 4) (by decide) h₄ (hb.map _) rfl
  obtain ⟨h, hh, lh, k₀, _, k₄, _, k₁⟩ := go (o := 3) (by decide) h₃ (hb.map _) rfl
  obtain ⟨i, hi, rfl⟩ := face_at he
  obtain ⟨j, hj, rfl⟩ := face_at hf
  obtain ⟨k, hk, rfl⟩ := face_at hg
  obtain ⟨l, hl, rfl⟩ := face_at hh
  have one {ws : List Word} : ws.map (turn 0) = ws := by
    refine (List.map_congr_left fun w _ => ?_).trans (List.map_id' ws)
    show w.map (name 0) = w
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id' w)
    by_cases c : x < 6
    · exact (by decide : ∀ x < 6, name 0 x = x) x c
    · exact REP194.name_big (by decide) (Nat.le_of_not_lt c)
  have pe : pair (face i) (face j) = true := Bool.and_eq_true_iff.mpr ⟨Absent.same_iff.mpr (le.trans ((same fun x hx =>
    (by decide : ∀ x ∈ [0, 1, 2, 3, 4], to 6 x = to 5 x) x (ha.mem_iff.mp hx)).trans lf.symm)),
    meets (o := 6) (p := 5) (n := 0) (by decide) e₀ (one.symm ▸ f₀)⟩
  have pg : pair (face k) (face l) = true := Bool.and_eq_true_iff.mpr ⟨Absent.same_iff.mpr (lg.trans ((same fun x hx =>
    (by decide : ∀ x ∈ [0, 1, 2, 5, 6], to 4 x = to 3 x) x (hb.mem_iff.mp hx)).trans lh.symm)),
    meets (o := 4) (p := 3) (n := 0) (by decide) g₀ (one.symm ▸ k₀)⟩
  have mem {i j : Nat} (hi : i < 40) (hj : j < 40) (h : pair (face i) (face j) = true) : (i, j) ∈ pairs := by
    have := List.all_eq_true.mp (List.all_eq_true.mp all_pairs i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    rw [h] at this
    exact List.contains_iff_mem.mp (beq_iff_eq.mp this).symm
  have c : cross (face i) (face j) (face k) (face l) = true := Bool.and_eq_true_iff.mpr ⟨meets (o := 6) (p := 4) (by decide) e₀ g₅,
    Bool.and_eq_true_iff.mpr ⟨meets (o := 6) (p := 3) (by decide) e₀ k₄, Bool.and_eq_true_iff.mpr ⟨meets (o := 5) (p := 4) (by decide) f₀ g₃,
      meets (o := 5) (p := 3) (by decide) f₀ k₁⟩⟩⟩
  have := all_quads _ (mem hi hj pe) _ (mem hk hl pg)
  rw [c] at this
  exact ⟨_, List.contains_iff_mem.mp (beq_iff_eq.mp this).symm, e₀, f₀, g₀, k₀⟩

end

/-! ## The fifth face -/

/-- The number of a word of the part without `o` in the part without `x`, if the word is there, at the place `d - 1` of the number `n`. -/
noncomputable def moved (x o n d : Nat) : Nat × Bool :=
  (code S₆ ((wordOf (Nat.pred d)).map fun y => to x (back o y)), Nat.blt (Nat.pred d) 1957 && n.testBit (Nat.pred d) && !(wordOf (Nat.pred d)).contains x)

/-- What a certificate takes from each part, and its demands. -/
noncomputable def taken (q : Nat × Nat × Nat × Nat) (x : Nat) (l : List Nat) : List (Nat × Bool) × List Nat :=
  ((before l).map (moved x 6 (face q.1).table) ++ ((before (after l)).map (moved x 5 (face q.2.1).table) ++
    ((before (after (after l))).map (moved x 4 (face q.2.2.1).table) ++ (before (after (after (after l)))).map (moved x 3 (face q.2.2.2).table))),
    (after (after (after (after l)))).map (Nat.mul 2))

/-- **Whether a certificate shows that no part without field `x` that lacks nothing agrees with the quadruple.** -/
noncomputable def excludes_ (q : Nat × Nat × Nat × Nat) (x : Nat) (l : List Nat) : Bool :=
  (fun t => t.1.all (·.2) && Tight.tight S₆ REP194.maskOf REP194.rowOf (t.1.map (·.1)) t.2) (taken q x l)
noncomputable def excludes (q : Nat × Nat × Nat × Nat) (x : Nat) (cert : List Nat) : Bool := excludes_ q x (unpack cert)

/-- The same for the quadruples from number `i` on, each with the fields 0, 1 and 2. -/
noncomputable def excluded (i : Nat) (certs : List (List Nat)) : Bool :=
  (List.range 12).all fun j => [0, 1, 2].all fun x => excludes (quads.getD (i + j) (0, 0, 0, 0)) x (certs.getD (3 * j + x) [])

theorem out0 : excluded 0 fifth0 = true := by decide +kernel
theorem out1 : excluded 12 fifth1 = true := by decide +kernel
theorem out2 : excluded 24 fifth2 = true := by decide +kernel
theorem out3 : excluded 36 fifth3 = true := by decide +kernel

theorem all_out {q : Nat × Nat × Nat × Nat} (hq : q ∈ quads) {x : Nat} (hx : x ∈ [0, 1, 2]) : ∃ cert, excludes q x cert = true := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hq
  have hi' : i < 48 := hi
  have e : quads.getD i (0, 0, 0, 0) = q := (List.getElem_eq_getD (h := hi) _).symm.trans e
  have go {k : Nat} {cs : List (List Nat)} (h : excluded k cs = true) (h₁ : k ≤ i) (h₂ : i < k + 12) : ∃ cert, excludes q x cert = true := by
    have := List.all_eq_true.mp (List.all_eq_true.mp h (i - k) (List.mem_range.mpr (by omega))) x hx
    rw [Nat.add_sub_cancel' h₁, e] at this
    exact ⟨_, this⟩
  rcases Nat.lt_or_ge i 12 with h | h
  · exact go out0 (Nat.zero_le _) (by omega)
  rcases Nat.lt_or_ge i 24 with h' | h'
  · exact go out1 h (by omega)
  rcases Nat.lt_or_ge i 36 with h'' | h''
  · exact go out2 h' (by omega)
  · exact go out3 h'' (by omega)

theorem moved_right {ws : List Word} {x o n d : Nat} (hx : x ∈ [0, 1, 2]) (ho : o ∈ [6, 5, 4, 3]) (hs : Shows n (part ws o))
    (h : (moved x o n d).2 = true) : (moved x o n d).1 < 1957 ∧ wordOf (moved x o n d).1 ∈ part ws x := by
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  have lt := Nat.blt_eq.mp h₁
  have m := word_mem lt
  obtain ⟨n₀, o₀, _⟩ := good₆.only _ m
  have o₀ : ∀ y ∈ wordOf (Nat.pred d), y < 6 := fun y hy => List.mem_range.mp (o₀ y hy)
  have nx : x ∉ wordOf (Nat.pred d) := fun h => by rw [List.contains_iff_mem.mpr h] at h₃; cases h₃
  have ho7 : o < 7 := (by decide : ∀ o ∈ [6, 5, 4, 3], o < 7) o ho
  have hx7 : x < 7 := (by decide : ∀ x ∈ [0, 1, 2], x < 7) x hx
  have e : S₆.code (wordOf (Nat.pred d)) = Nat.pred d := Learn.code_at good₆ (words_at _ lt)
  have there := (mem_part ho7 o₀).mp ((hs _ m).mp (by rw [e]; exact h₂))
  have R := names_right o ho7
  have Q := names_right x hx7
  have off : ∀ y ∈ wordOf (Nat.pred d), back o y < 7 ∧ back o y ≠ x := fun y hy =>
    ⟨(R.2 y (o₀ y hy)).1, fun c => nx ((by decide :
      ∀ x ∈ [0, 1, 2], ∀ o ∈ [6, 5, 4, 3], ∀ y < 6, back o y = x → y = x) x hx o ho y (o₀ y hy) c ▸ hy)⟩
  have small : ∀ z ∈ (wordOf (Nat.pred d)).map (fun y => to x (back o y)), z < 6 := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact (Q.1 _ (off y hy).1 (off y hy).2).1
  have mv : (wordOf (Nat.pred d)).map (fun y => to x (back o y)) ∈ S₆.words := by
    refine word_of good₆ (by decide) (List.pairwise_map.mpr (n₀.imp_of_mem fun {y z} hy hz ne c => ne ?_)) fun z hz => List.mem_range.mpr (small z hz)
    have a := congrArg (back x) c
    rw [(Q.1 _ (off y hy).1 (off y hy).2).2, (Q.1 _ (off z hz).1 (off z hz).2).2] at a
    rw [← (R.2 y (o₀ y hy)).2.2, a, (R.2 z (o₀ z hz)).2.2]
  show code S₆ _ < 1957 ∧ wordOf (code S₆ _) ∈ part ws x
  rw [code_eq, word_code good₆ words_at mv, mem_part hx7 small, List.map_map]
  refine ⟨code_lt good₆ mv, ?_⟩
  rwa [show (wordOf (Nat.pred d)).map (back x ∘ fun y => to x (back o y)) = (wordOf (Nat.pred d)).map (back o) from
    List.map_congr_left fun y hy => (Q.1 _ (off y hy).1 (off y hy).2).2]

section
variable {ws gone : List Word} {a b : Word}

/-- **No fifth face.** If the absent lists are as in `four`, each of the fields 0, 1 and 2 is missing in some absent list. -/
theorem no_fifth (S : Lacks ws gone (List.range 7)) (ha : a.Perm [0, 1, 2, 3, 4]) (hb : b.Perm [0, 1, 2, 5, 6])
    (h₆ : keep (without 6 (List.range 7)) gone = [[0, 1, 2], a]) (h₅ : keep (without 5 (List.range 7)) gone = [[0, 1, 2], a])
    (h₄ : keep (without 4 (List.range 7)) gone = [[0, 1, 2], b]) (h₃ : keep (without 3 (List.range 7)) gone = [[0, 1, 2], b])
    {x : Nat} (hx : x ∈ [0, 1, 2]) : keep (without x (List.range 7)) gone ≠ [] := fun h => by
  obtain ⟨q, hq, s₆, s₅, s₄, s₃⟩ := four S ha hb h₆ h₅ h₄ h₃
  obtain ⟨cert, c⟩ := all_out hq hx
  have T := part_lacks S (o := x) ((by decide : ∀ x ∈ [0, 1, 2], x < 7) x hx)
  rw [h] at T
  obtain ⟨c₁, c₂⟩ := Bool.and_eq_true_iff.mp c
  refine Tight.tight_sound good₆ (show S₆.xs.length ≤ S₆.long by decide) words_at (REP194.right_ sets_).mask_ (REP194.right_ sets_).rows c₂ T
    fun n hn => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn
  have k := List.all_eq_true.mp c₁ y hy
  have one {o m : Nat} (ho : o ∈ [6, 5, 4, 3]) (hs : Shows m (part ws o)) {l : List Nat} (h : y ∈ l.map (moved x o m)) :
      y.1 < S₆.size ∧ wordOf y.1 ∈ part ws x := by
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp h
    exact moved_right hx ho hs k
  rcases List.mem_append.mp hy with h | h
  · exact one (by decide) s₆ h
  rcases List.mem_append.mp h with h | h
  · exact one (by decide) s₅ h
  rcases List.mem_append.mp h with h | h
  · exact one (by decide) s₄ h
  · exact one (by decide) s₃ h

/-- **Class `H` has no table.** The fields are 0 to 6. The first list is `0, 1, 2`, two lists have these and two others each, and the fourth
one has these four others and one of the three. -/
theorem class_h {d : Word} {x : Nat} (hx : x ∈ [0, 1, 2]) (ha : a.Perm [0, 1, 2, 3, 4]) (hb : b.Perm [0, 1, 2, 5, 6]) (hd : d.Perm [x, 3, 4, 5, 6]) :
    ¬ Lacks ws [[0, 1, 2], a, b, d] (List.range 7) := fun S => by
  have yes {o : Nat} {l r : Word} (p : l.Perm r) (h : ∀ y ∈ r, y ∈ without o (List.range 7)) :
      (l.all fun y => decide (y ∈ without o (List.range 7))) = true :=
    List.all_eq_true.mpr fun y hy => decide_eq_true (h y (p.mem_iff.mp hy))
  have no {o : Nat} {l r : Word} (p : l.Perm r) (h : o ∈ r) : (l.all fun y => decide (y ∈ without o (List.range 7))) = false := by
    cases c : l.all fun y => decide (y ∈ without o (List.range 7)) with
    | false => rfl
    | true => exact ((mem_rest.mp (of_decide_eq_true (List.all_eq_true.mp c o (p.mem_iff.mpr h)))).2 rfl).elim
  have tail (o : Nat) (h : o ∈ [3, 4, 5, 6]) := no hd (o := o) (.tail _ h)
  have pick (o : Nat) (i j k l : Bool) (h₀ : ([0, 1, 2].all fun y => decide (y ∈ without o (List.range 7))) = i)
      (h₁ : (a.all fun y => decide (y ∈ without o (List.range 7))) = j) (h₂ : (b.all fun y => decide (y ∈ without o (List.range 7))) = k)
      (h₃ : (d.all fun y => decide (y ∈ without o (List.range 7))) = l) : FieldsEnv.keep (without o (List.range 7)) [[0, 1, 2], a, b, d] =
      (if i then [[0, 1, 2]] else []) ++ ((if j then [a] else []) ++ ((if k then [b] else []) ++ if l then [d] else [])) := by
    unfold FieldsEnv.keep
    simp only [List.filter_cons, h₀, h₁, h₂, h₃]
    cases i <;> cases j <;> cases k <;> cases l <;> rfl
  refine no_fifth S ha hb (pick 6 true true false false (by decide) (yes ha (by decide)) (no hb (by decide)) (tail 6 (by decide)))
    (pick 5 true true false false (by decide) (yes ha (by decide)) (no hb (by decide)) (tail 5 (by decide)))
    (pick 4 true false true false (by decide) (no ha (by decide)) (yes hb (by decide)) (tail 4 (by decide)))
    (pick 3 true false true false (by decide) (no ha (by decide)) (yes hb (by decide)) (tail 3 (by decide))) hx
    (pick x false false false false (no (.refl _) hx) (no ha ?_) (no hb ?_) (no hd (.head _)))
  · exact (by decide : ∀ x ∈ [0, 1, 2], x ∈ [0, 1, 2, 3, 4]) x hx
  · exact (by decide : ∀ x ∈ [0, 1, 2], x ∈ [0, 1, 2, 5, 6]) x hx

/-- The places of the fields of a list in this list. -/
theorem own_places {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) : l.map (fun x => Absent.pos x l) = List.range l.length :=
  ((List.map_congr_left fun _ _ => (Nat.zero_add _).symm).trans (Absent.pos_list h)).trans List.range_eq_range'.symm

/-- **The same for any seven fields.** `p` has three, `s` and `t` have the others, two each, and `x` is one of `p`. -/
theorem class_h_any {α : Type} [DecidableEq α] {ws : List (List α)} {xs p s t a b d : List α} {x : α} (hn : xs.Nodup)
    (e : xs.Perm (p ++ (s ++ t))) (lp : p.length = 3) (ls : s.length = 2) (lt : t.length = 2) (hx : x ∈ p) (ha : a.Perm (p ++ s))
    (hb : b.Perm (p ++ t)) (hd : d.Perm (x :: (s ++ t))) : ¬ Lacks ws [p, a, b, d] xs := fun S => by
  match p, lp, s, ls, t, lt with
  | [p₀, p₁, p₂], _, [s₀, s₁], _, [t₀, t₁], _ =>
  have nL : [p₀, p₁, p₂, s₀, s₁, t₀, t₁].Nodup := e.nodup_iff.mp hn
  generalize hf : (fun y => Absent.pos y [p₀, p₁, p₂, s₀, s₁, t₀, t₁]) = f
  have all : [p₀, p₁, p₂, s₀, s₁, t₀, t₁].map f = List.range 7 := hf ▸ (own_places nL)
  injection all with e₀ all
  injection all with e₁ all
  injection all with e₂ all
  injection all with e₃ all
  injection all with e₄ all
  injection all with e₅ all
  injection all with e₆ _
  have inj : ∀ y ∈ xs, ∀ z ∈ xs, f y = f z → y = z := fun y hy z hz c => by
    rw [← hf] at c
    exact Absent.pos_inj (e.mem_iff.mp hy) (e.mem_iff.mp hz) c
  have over {l r : List α} (h : l.Perm r) (o : ∀ y ∈ r, y ∈ [p₀, p₁, p₂, s₀, s₁, t₀, t₁]) : ∀ y ∈ l, y ∈ xs :=
    fun y hy => e.mem_iff.mpr (o y (h.mem_iff.mp hy))
  have T := (S.rename inj (List.forall_mem_cons.mpr ⟨over (.refl _) (by simp +contextual), List.forall_mem_cons.mpr ⟨over ha (by simp +contextual),
    List.forall_mem_cons.mpr ⟨over hb (by simp +contextual), List.forall_mem_singleton.mpr (over hd fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right [p₀, p₁, p₂] hy)⟩⟩⟩)).congr (ys := List.range 7) fun y => by
    rw [(e.map f).mem_iff, show ([p₀, p₁, p₂] ++ ([s₀, s₁] ++ [t₀, t₁])).map f = List.range 7 from (by rw [← hf]; exact own_places nL)]
  have mx : f x ∈ [0, 1, 2] := by
    have := List.mem_map_of_mem (f := f) hx
    rwa [show [p₀, p₁, p₂].map f = [0, 1, 2] by rw [List.map_cons, List.map_cons, List.map_cons, e₀, e₁, e₂]; rfl] at this
  refine class_h (ws := ws.map (List.map f)) (x := f x) (a := a.map f) (b := b.map f) (d := d.map f) mx ?_ ?_ ?_ ?_
  · exact (ha.map f).trans (.of_eq (by simp only [List.map_cons, List.map_append, List.map_nil, e₀, e₁, e₂, e₃, e₄]; rfl))
  · exact (hb.map f).trans (.of_eq (by simp only [List.map_cons, List.map_append, List.map_nil, e₀, e₁, e₂, e₅, e₆]; rfl))
  · exact (hd.map f).trans (.of_eq (by simp only [List.map_cons, List.map_append, List.map_nil, e₃, e₄, e₅, e₆]; rfl))
  · rwa [show [[p₀, p₁, p₂], a, b, d].map (List.map f) = [[0, 1, 2], a.map f, b.map f, d.map f] by
      simp only [List.map_cons, List.map_nil, e₀, e₁, e₂]] at T

end

/-! ## Controls -/

/-- **A quadruple that is accepted**: table 4 without 6 and without 5, and table 34 without 4 and without 3, under their own names. -/
theorem accepted : quads.head? = some (4, 4, 34, 34) ∧ pair (face 4) (face 4) = true ∧ pair (face 34) (face 34) = true ∧
    cross (face 4) (face 4) (face 34) (face 34) = true := by decide +kernel

/-- **With a wrong change of names** none of the 48 is accepted: the other rotation of fields 3 to 5, or no change, for the parts without 6 and 4. -/
theorem wrong_names : (quads.all fun q => agree 4 (face q.1).table (face q.2.2.1).n₅ && !agree 4 (face q.1).table (face q.2.2.1).n₄ &&
    !agree 4 (face q.1).table (face q.2.2.1).table) = true := by decide +kernel

/-- **A certificate is refused** without any one of its first ten steps or words, and for the last quadruple. -/
theorem spoiled : excludes (4, 4, 34, 34) 0 (fifth0.headD []) = true ∧ excludes (39, 39, 35, 35) 0 (fifth0.headD []) = false ∧
    ((List.range 10).all fun i => !excludes_ (4, 4, 34, 34) 0 ((unpack (fifth0.headD [])).eraseIdx i)) = true := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP219.listed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms listed
/-- info: 'Cleap.Tests.REP219.side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms side
/-- info: 'Cleap.Tests.REP219.four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four
/-- info: 'Cleap.Tests.REP219.no_fifth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_fifth
/-- info: 'Cleap.Tests.REP219.class_h_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms class_h_any
/-- info: 'Cleap.Tests.REP219.all_quads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms all_quads
/-- info: 'Cleap.Tests.REP219.numbers' does not depend on any axioms -/
#guard_msgs in #print axioms numbers
/-- info: 'Cleap.Tests.REP219.wrong_names' depends on axioms: [propext] -/
#guard_msgs in #print axioms wrong_names

end Cleap.Tests.REP219
