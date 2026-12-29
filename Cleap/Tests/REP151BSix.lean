import Cleap.Tests.REP128Six
import Cleap.Tests.REP151BSearch1
import Cleap.Tests.REP152Seven

/-!
# Cleap.Tests.REP151BSix: words that no table has if it lacks some lists (step REP151B)

doc/trace/REP151B.md; results in doc/reports/REPORT-REP151B.md. A lesson is a set of words over six or seven fields. It is for tables that
lack some lists. Of each of these either the list itself is known, or only which fields it has. No such table has all words of the lesson.

* **`six_right`**, **`seven_right`**: the kernel accepts the searches, by the modules `REP151BSearch0` and `REP151BSearch1`.
* `Fit`: that the absent lists are as the lesson says.
* `Lesson`, `sixes`, `sevens`: the lessons of the module `REP151BData`, those for six fields also read backwards. **`six_dead`**,
  **`seven_dead`**: they are right.
-/

namespace Cleap.Tests.REP151B

open Cleap.Trace.Obs.FieldsEnv Reuse Open
open Absent (Word)
open REP150 (S₆ good₆)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The searches -/

theorem right_of {Z : Setup} {k : Nat} {os : List Nat} : ∀ {l : List (List Nat × List Nat)}, right Z k os l = true → ∀ x ∈ l,
    Several.refuted₁ Z (Tree.build k Z.words) os x.1 x.2 = true
  | y :: l, h, x, hx => by
    replace h : (Bool.rec false (right Z k os l) (Several.refuted₁ Z (Tree.build k Z.words) os y.1 y.2) : Bool) = true := h
    cases e : Several.refuted₁ Z (Tree.build k Z.words) os y.1 y.2 with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact e
      · exact right_of h x hx

theorem rights_of {Z : Setup} {k : Nat} : ∀ {l : Lessons Nat}, rights Z k l = true → ∀ x ∈ l,
    right Z k (x.1.map (candidates Z)) x.2 = true
  | y :: l, h, x, hx => by
    replace h : (Bool.rec false (rights Z k l) (right Z k (y.1.map (candidates Z)) y.2) : Bool) = true := h
    cases e : right Z k (y.1.map (candidates Z)) y.2 with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact e
      · exact rights_of h x hx

theorem of_part {Z : Setup} {k i n j : Nat} {l : Lessons Nat} (h : piece Z k i n l = true) (hj : j < l.length) (h₁ : i ≤ j) (h₂ : j < i + n) :
    right Z k (l[j].1.map (candidates Z)) l[j].2 = true := by
  refine rights_of h _ (List.mem_iff_getElem?.mpr ⟨j - i, ?_⟩)
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h₁, List.getElem?_eq_getElem hj]

/-- **The kernel accepts all searches over six fields.** -/
theorem six_right : ∀ x ∈ six, right S₆ 11 (x.1.map (candidates S₆)) x.2 = true := fun x hx => by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have : six.length = 99 := by decide +kernel
  by_cases h₁ : j < 12
  · exact of_part six₀ hj (by omega) (by omega)
  by_cases h₂ : j < 46
  · exact of_part six₁ hj (by omega) (by omega)
  exact of_part six₂ hj (by omega) (by omega)

/-- **The kernel accepts all searches over seven fields.** -/
theorem seven_right : ∀ x ∈ sevenCodes, right S₇ 14 (x.1.map (candidates S₇)) x.2 = true := fun x hx => by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have : sevenCodes.length = 6 := by decide +kernel
  by_cases h₁ : j < 1
  · exact of_part seven₀ hj (by omega) (by omega)
  by_cases h₂ : j < 2
  · exact of_part seven₁ hj (by omega) (by omega)
  exact of_part seven₂ hj (by omega) (by omega)

/-! ## What is known about the absent lists -/

/-- A list fits what is known: it has these fields, and it is the list itself if that is known. -/
def Is (a : Known) (g : Word) : Prop := g.Perm a.2 ∧ (a.1 = true → g = a.2)

/-- Each list fits. -/
def Fit : List Known → List Word → Prop
  | [], [] => True
  | a :: l, g :: gs => Is a g ∧ Fit l gs
  | _, _ => False

/-- The order doesn't matter. -/
theorem Fit.perm {l l' : List Known} (h : l.Perm l') : ∀ {gs : List Word}, Fit l gs → ∃ gs', gs.Perm gs' ∧ Fit l' gs' := by
  induction h with
  | nil => exact fun {gs} h => ⟨gs, .refl _, h⟩
  | cons a _ ih =>
    intro gs h
    match gs, h with
    | g :: gs, ⟨h, hs⟩ =>
      obtain ⟨gs', p, h'⟩ := ih hs
      exact ⟨g :: gs', p.cons g, h, h'⟩
  | swap a b l =>
    intro gs h
    match gs, h with
    | g :: g' :: gs, ⟨h, h', hs⟩ => exact ⟨g' :: g :: gs, .swap .., h', h, hs⟩
  | trans _ _ ih ih' =>
    intro gs h
    obtain ⟨gs', p, h⟩ := ih h
    obtain ⟨gs'', p', h⟩ := ih' h
    exact ⟨gs'', p.trans p', h⟩

theorem mem_orders : ∀ {l g : Word}, l.Nodup → g.Nodup → (∀ x, x ∈ g ↔ x ∈ l) → g ∈ orders l
  | [], [], _, _, _ => List.mem_singleton_self _
  | [], x :: _, _, _, h => nomatch (h x).mp List.mem_cons_self
  | x :: l, g, hl, hg, h => by
    obtain ⟨nx, hl⟩ := List.nodup_cons.mp hl
    have m : without x g ∈ orders l := mem_orders hl (without_nodup hg) fun y => by
      rw [mem_without, h, List.mem_cons]
      exact ⟨fun ⟨a, b⟩ => a.resolve_left b, fun a => ⟨.inr a, fun e => nx (e ▸ a)⟩⟩
    refine List.mem_flatMap.mpr ⟨_, m, ins_eq ▸ (List.mem_cons.mp (mem_inserts hg)).resolve_left fun e => ?_⟩
    exact (mem_without.mp (e ▸ (h x).mpr List.mem_cons_self)).2 rfl

theorem candidates_sound {Z : Setup} {a : Known} {g : Word} (h : Is a g) (hg : g.Nodup) :
    (candidates Z a).testBit (Z.code g) = true := by
  obtain ⟨b, w⟩ := a
  cases b with
  | true =>
    have e : g = w := h.2 rfl
    exact bit_iff.mpr (by rw [e]; exact code_eq.symm)
  | false =>
    show (List.rec 0 (fun w _ s => Nat.lor (bit (code Z w)) s) (orders w) : Nat).testBit _ = true
    exact (union_bit (f := fun w => bit (code Z w))).mpr ⟨g, mem_orders (h.1.nodup_iff.mp hg) hg fun x => h.1.mem_iff, bit_iff.mpr code_eq.symm⟩

theorem each_of {Z : Setup} : ∀ {l : List Known} {gs : List Word}, Fit l gs → (∀ g ∈ gs, g.Nodup) →
    Several.Each Z (l.map (candidates Z)) gs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩, hg => ⟨candidates_sound h (hg _ List.mem_cons_self), each_of hs fun g h => hg g (List.mem_cons_of_mem _ h)⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-! ## The lessons -/

/-- A lesson: what is known about the absent lists, and the words, as the bits of a number. -/
abbrev Lesson := List Known × Nat

/-- The words with these numbers. -/
noncomputable def union (l : List Nat) : Nat := List.rec 0 (fun n _ s => Nat.lor (bit n) s) l

theorem mem_union {l : List Nat} {n : Nat} : (union l).testBit n = true ↔ n ∈ l :=
  (union_bit (f := bit)).trans ⟨fun ⟨_, h, e⟩ => bit_iff.mp e ▸ h, fun h => ⟨n, h, bit_iff.mpr rfl⟩⟩

/-- The lessons of the data. -/
noncomputable def lessons (l : Lessons Nat) : List Lesson := l.flatMap fun x => x.2.map fun y => (x.1, union y.1)

/-- **No table that lacks such lists has all words of a lesson.** -/
theorem dead {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {k : Nat} {data : Lessons Nat}
    (h : ∀ x ∈ data, right Z k (x.1.map (candidates Z)) x.2 = true) {e : Lesson} (he : e ∈ lessons data) {ws gs : List Word} (S : Lacks ws gs Z.xs)
    (hg : ∀ g ∈ gs, g.Nodup ∧ ∀ x ∈ g, x ∈ Z.xs) (F : Fit e.1 gs) :
    ¬ ∀ w ∈ Z.words, e.2.testBit (Z.code w) = true → w ∈ ws := by
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp he
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
  exact fun hw => Several.refuted_sound G S hl hg (Several.refuted₁_eq.symm.trans (right_of (h x hx) y hy))
    (each_of F fun g h => (hg g h).1) fun v hv hc => hw v hv (mem_union.mpr hc)

/-! ## Read backwards -/

theorem turn_turn (x : Nat) : Single.turn (Single.turn x) = x := by
  unfold Single.turn
  by_cases h : x < 6
  · rw [ite_eq_left h, ite_eq_left (by omega)]; omega
  · rw [ite_eq_right h, ite_eq_right h]

theorem back_back (v : Word) : Single.back (Single.back v) = v := by
  unfold Single.back
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  exact (List.map_congr_left fun x _ => turn_turn x).trans (List.map_id' v)

/-- A word backwards is a word. -/
theorem back_word {w : Word} (hw : w ∈ S₆.words) : Single.back w ∈ S₆.words := by
  have g := good₆.only w hw
  exact good₆.all _ (REP128.back_nodup g.1) (REP128.back_over g.2.1)
    (by rw [show (Single.back w).length = w.length by unfold Single.back; rw [List.length_map, List.length_reverse]]; exact g.2.2)

theorem flip_bit {n : Nat} {w : Word} (hw : w ∈ S₆.words) :
    (REP152.flip n).testBit (S₆.code w) = n.testBit (S₆.code (Single.back w)) := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hw
  have c := Open.Learn.code_at good₆ (List.getElem?_eq_some_iff.mpr ⟨hi, e⟩)
  show (REP152.pick _ _).testBit _ = _
  rw [REP152.pick_bit, c, show REP152.backward[i]? = some (S₆.code (Single.back w)) by
    unfold REP152.backward; rw [List.getElem?_map, List.getElem?_eq_getElem hi, e]; rfl]

/-- The number of the word backwards. The tree is of `REP152.backward`. -/
noncomputable def turned (t : Tree Nat) (n : Nat) : Nat := (get t n).getD (REP152.backward.getD n 0)

theorem turned_code {k : Nat} {w : Word} (hw : w ∈ S₆.words) :
    turned (Tree.build k REP152.backward) (S₆.code w) = S₆.code (Single.back w) := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hw
  have c := Open.Learn.code_at good₆ (List.getElem?_eq_some_iff.mpr ⟨hi, e⟩)
  have b : REP152.backward[i]? = some (S₆.code (Single.back w)) := by
    unfold REP152.backward; rw [List.getElem?_map, List.getElem?_eq_getElem hi, e]; rfl
  unfold turned
  rw [get_eq, c]
  cases g : (Tree.build k REP152.backward).get i with
  | none => rw [List.getD_eq_getElem?_getD, b]; rfl
  | some x => exact Option.some.inj ((Tree.get_at g).symm.trans b)

/-- The lessons of the data, read backwards. -/
noncomputable def mirrored (l : Lessons Nat) : List Lesson :=
  (fun t => l.flatMap fun x => x.2.map fun y => (x.1.map fun a => (a.1, Single.back a.2), union (y.1.map (turned t))))
    (Tree.build 11 REP152.backward)

theorem Fit.back : ∀ {l : List Known} {gs : List Word}, Fit (l.map fun a => (a.1, Single.back a.2)) gs → Fit l (gs.map Single.back)
  | [], [], _ => trivial
  | a :: l, g :: gs, ⟨h, hs⟩ => by
    refine ⟨⟨?_, fun e => ?_⟩, Fit.back hs⟩
    · have q : (Single.back g).Perm (Single.back (Single.back a.2)) := ((List.reverse_perm _).trans (h.1.trans (List.reverse_perm _).symm)).map _
      rwa [back_back] at q
    · rw [h.2 e]; exact back_back _
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- All lessons over six fields: as they are, and read backwards. -/
noncomputable def sixes : List Lesson := lessons six ++ mirrored six

/-- **No table for six fields that lacks such lists has all words of a lesson.** -/
theorem six_dead {e : Lesson} (he : e ∈ sixes) {ws gs : List Word} (S : Lacks ws gs (List.range 6))
    (hg : ∀ g ∈ gs, g.Nodup ∧ ∀ x ∈ g, x ∈ List.range 6) (F : Fit e.1 gs) :
    ¬ ∀ w ∈ S₆.words, e.2.testBit (S₆.code w) = true → w ∈ ws := by
  rcases List.mem_append.mp he with he | he
  · exact dead good₆ (by decide) six_right he S hg F
  · obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
    have T := (S.mirror.map Single.turn_inj).congr (ys := List.range 6) fun x => by
      rw [show (List.range 6).map Single.turn = (List.range 6).reverse from rfl, List.mem_reverse]
    rw [List.map_map, List.map_map] at T
    refine fun hw => dead good₆ (by decide) six_right (e := (x.1, union y.1))
      (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩) T (fun g h => ?_) F.back fun w h b =>
        List.mem_map.mpr ⟨_, hw _ (back_word h) (mem_union.mpr (List.mem_map.mpr ⟨_, mem_union.mp b, turned_code h⟩)), back_back w⟩
    obtain ⟨g, h', rfl⟩ := List.mem_map.mp h
    exact ⟨REP128.back_nodup (hg g h').1, REP128.back_over (hg g h').2⟩

/-- The lessons over seven fields, with their words. -/
def sevens : List (List Known × List Word) := seven.flatMap fun x => x.2.map fun y => (x.1, y.1)

/-- They are words: no field twice, and only the seven fields. -/
theorem seven_tidy : (seven.all fun x => x.2.all fun y => y.1.all fun w => decide w.Nodup && w.all (Nat.blt · 7)) = true := by decide +kernel

theorem sevens_tidy {e : List Known × List Word} (he : e ∈ sevens) {w : Word} (hw : w ∈ e.2) : w.Nodup ∧ ∀ x ∈ w, x < 7 := by
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp he
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
  obtain ⟨n, o⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp seven_tidy x hx) y hy) w hw)
  exact ⟨of_decide_eq_true n, fun x hx => Nat.blt_eq.mp (List.all_eq_true.mp o x hx)⟩

/-- **No table for seven fields that lacks such lists has all words of a lesson.** -/
theorem seven_dead {e : List Known × List Word} (he : e ∈ sevens) {ws gs : List Word} (S : Lacks ws gs (List.range 7))
    (hg : ∀ g ∈ gs, g.Nodup ∧ ∀ x ∈ g, x ∈ List.range 7) (F : Fit e.1 gs) : ¬ ∀ w ∈ e.2, w ∈ ws := by
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp he
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
  refine fun hw => dead good₇ (by decide) seven_right (e := (x.1, union (y.1.map (code S₇))))
    (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hx, List.mem_map.mpr ⟨_, List.mem_map_of_mem hy, rfl⟩⟩) S hg F fun v hv hc => ?_
  obtain ⟨w, m, e⟩ := List.mem_map.mp (mem_union.mp hc)
  obtain ⟨n, o⟩ := sevens_tidy (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩) m
  have mw := word_of good₇ (by decide) n fun x hx => List.mem_range.mpr (o x hx)
  exact code_inj good₇ mw hv (code_eq.symm.trans e) ▸ hw w m

end Cleap.Tests.REP151B
