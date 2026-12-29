import Cleap.Tests.REP159Cover

/-!
# Cleap.Tests.REP159Long: two absent lists of five fields come down to 106 searches on six fields (step REP159)

doc/TASK-LEAN-AFTER-1379.md; doc/NOTE-LEAN-1379-FACES.md; results in doc/reports/REPORT-REP159.md.

* **`Excluded`**: what step REP161 has to prove about the 106 arrangements. It is the only premise here.
* `middle_of`: which of the letters `0 1 2` is in the middle.
* **`named`**: with the lists on `0 1 2 3 4` and `0 1 2 5 6` there is no table. **`no_five`**: so no table for seven fields has the empty
  list and two absent lists of five fields, with three in common, as its extra lists.
-/

namespace Cleap.Tests.REP159

set_option maxRecDepth 100000

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Bij Reuse Cleap.Tests.REP111Empty Cleap.Tests.REP158
open Absent (Word pos)
open Rest (With₀ common mem_common)

/-- **What step REP161 has to prove**: no table for six fields has one of these arrangements if its extra lists are the empty one and
`0 1 2 3 4`, and this one is absent. -/
def Excluded : Prop := ∀ c ∈ codes, ∀ F : Word → Prop, Exact [0, 1, 2, 3, 4] (List.range 6) F → ¬ ∀ w ∈ words c, F w

/-! ## The middle letter of the common fields -/

/-- **One of the letters `0 1 2` is in the middle.** Without `3` and `5` the table is a bijective one. -/
theorem middle_of {ws : List Word} {p q : Word} (T : With₀ ws (List.range 7) p q) (h₃ : 3 ∈ p) (h₅ : 5 ∉ p) (h₅' : 5 ∈ q) :
    ∃ m ∈ [0, 1, 2], ∀ w ∈ middle m [0, 1, 2], w ∈ ws := by
  have F := (T.lone (nodup_range 7) h₅ h₅' (by decide)).face h₃
  have m₀ : 0 ∈ without 3 (without 5 (List.range 7)) := by decide
  have m₁ : 1 ∈ without 3 (without 5 (List.range 7)) := by decide
  have m₂ : 2 ∈ without 3 (without 5 (List.range 7)) := by decide
  have out {w : Word} (h : w ∈ (keep (without 5 (List.range 7)) ws).erase [] ∧ 3 ∉ w) : w ∈ ws := (mem_keep.mp (List.mem_of_mem_erase h.1)).1
  have two {a m b : Nat} (h : [a, m, b] ∈ (keep (without 5 (List.range 7)) ws).erase [] ∧ 3 ∉ [a, m, b]) :
      ∀ w ∈ [[a, m, b], [b, m, a]], w ∈ ws :=
    List.forall_mem_cons.mpr ⟨out h, List.forall_mem_cons.mpr ⟨out (F.turned h), List.forall_mem_nil _⟩⟩
  obtain ⟨w, hw, e⟩ := F.some 2 m₂ [0, 1] (by decide) (List.forall_mem_cons.mpr ⟨⟨m₀, by decide⟩, List.forall_mem_cons.mpr
    ⟨⟨m₁, by decide⟩, List.forall_mem_nil _⟩⟩)
  rcases Lone.from_two (F.word w hw).1 e with rfl | rfl | rfl | rfl
  · exact (F.no_pair _ _ hw).elim
  · exact ⟨0, .head _, two (F.turned hw)⟩
  · exact ⟨2, .tail _ (.tail _ (.head _)), two hw⟩
  · exact ⟨1, .tail _ (.head _), two hw⟩

/-! ## Names for six fields -/

/-- The names `p` and then `r` are what they should be. -/
theorem names_ok : ∀ p ∈ fives, ∀ r ∈ [5, 6], let ys := p ++ [r]
    [0, 1, 2, 3, 4].map (fun i => ys.getD i 0) = p ∧
    (∀ x ∈ List.range 6, ∀ y ∈ List.range 6, ys.getD x 0 = ys.getD y 0 → x = y) ∧
    (∀ x ∈ without (11 - r) (List.range 7), ∃ y ∈ List.range 6, ys.getD y 0 = x) ∧
    ∀ y ∈ List.range 6, ys.getD y 0 ∈ without (11 - r) (List.range 7) := by decide +kernel

theorem words_ok : ∀ c ∈ codes, ∀ w ∈ words c, ∀ x ∈ w, x ∈ List.range 6 := by decide +kernel

theorem five_lt : ∀ p ∈ fives, p.reverse ∈ fives ∧ ∀ x ∈ p, x < 5 := by decide +kernel

theorem mem_fives {p : Word} (hn : p.Nodup) (hl : p.length = 5) (hs : ∀ x ∈ p, x < 5) : p ∈ fives :=
  List.mem_filter.mpr ⟨mem_seqs_of hn (fun x hx => List.mem_range.mpr (hs x hx)) (Nat.le_of_eq hl), hl ▸ Nat.beq_refl _⟩

/-- **One table for six fields**, from the one for seven. -/
theorem face_void (no : Excluded) {F : Word → Prop} {p c : Word} {r : Nat} (hp : p ∈ fives) (hr : r ∈ [5, 6]) (hc : c ∈ codes)
    (E : Exact p (without (11 - r) (List.range 7)) F) (h : ∀ w ∈ words c, F (w.map fun i => (p ++ [r]).getD i 0)) : False := by
  obtain ⟨e, inj, sub, sub'⟩ := names_ok p hp r hr
  have E := (Exact.onto (σ := fun i => (p ++ [r]).getD i 0) (ys := List.range 6) (q := [0, 1, 2, 3, 4]) (e.symm ▸ E) inj sub sub'
    (by decide))
  exact no c hc _ E fun w hw => ⟨words_ok c hc w hw, h w hw⟩

/-- **With these names for the common fields and the others.** -/
theorem named (no : Excluded) {ws : List Word} {p q : Word} (T : With₀ ws (List.range 7) p q) (hl : p.length = 5)
    (hp : ∀ x, x ∈ p ↔ x < 5) (hq : ∀ x ∈ List.range 7, x ∈ q ↔ x ∉ [3, 4]) : False := by
  have mq (x : Nat) (h : x ∈ [0, 1, 2, 5, 6]) : x ∈ q :=
    have h := (by decide : ∀ x ∈ [0, 1, 2, 5, 6], x ∈ List.range 7 ∧ x ∉ [3, 4]) x h
    (hq x h.1).mpr h.2
  obtain ⟨m, hm, mid⟩ := middle_of T ((hp 3).mpr (by decide)) (fun h => absurd ((hp 5).mp h) (by decide)) (mq 5 (by decide))
  refine arranged T (fun x hx => ⟨(hp x).mpr (Nat.lt_trans hx (by decide)), mq x ((by decide : ∀ x ∈ List.range 3, x ∈ [0, 1, 2, 5, 6]) x
    (List.mem_range.mpr hx))⟩) fun J hJ hw => ?_
  -- The set of words, and that all of them are tails.
  obtain ⟨S, hS, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp sets_all J hJ) m hm)
  obtain rfl := Nat.eq_of_beq_eq_true e
  have there {w : Word} (sm : Small w) (b : (Nat.lor J (marks (middle m [0, 1, 2]))).testBit (REP111Empty.code w) = true) : w ∈ ws := by
    rcases lor_bit.mp b with b | b
    · exact hw w sm b
    · exact mid w (marks_word ((by decide +kernel : ∀ m ∈ [0, 1, 2], ∀ w ∈ middle m [0, 1, 2], w.length = 3 ∧ ∀ x ∈ w, x < 7) m hm) sm b)
  generalize Nat.lor J (marks (middle m [0, 1, 2])) = S at hS there
  have back {w : Word} (sm : Small w) (b : S.testBit (REP111Empty.code w) = true) : S.testBit (REP111Empty.code w.reverse) = true := by
    match w, sm with
    | [x, y, z], ⟨_, s⟩ =>
      have lt {i : Nat} (h : i ∈ [x, y, z]) := List.mem_range.mpr (s i h)
      have a := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp sets_back S hS) x (lt (.head _))) y
        (lt (.tail _ (.head _)))) z (lt (.tail _ (.tail _ (.head _))))
      exact of_or a (by rw [show has S x y z = true from b]; rfl)
  have np := (T.clean p (.head _)).1
  have fp : p ∈ fives := mem_fives np hl fun x hx => (hp x).mp hx
  -- What the check gives for `p` or for its reverse.
  have key : ∃ c ∈ codes, ∃ r ∈ [5, 6], all S (p ++ [r]) triples₆ c = true ∨ all S (p.reverse ++ [r]) triples₆ c = true := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp fives_all p fp) with h | h
    · exact case_of hS (List.contains_iff_mem.mp h)
    · obtain ⟨c, hc, r, hr, h⟩ := case_of hS (List.contains_iff_mem.mp h)
      exact ⟨c, hc, r, hr, by rw [List.reverse_reverse] at h; exact h.symm⟩
  obtain ⟨c, hc, r, hr, h⟩ := key
  have hr' : 11 - r ∉ p ∧ 11 - r ∈ q := by
    refine ⟨fun h => ?_, mq _ ((by decide : ∀ r ∈ [5, 6], 11 - r ∈ [0, 1, 2, 5, 6]) r hr)⟩
    exact (by decide : ∀ r ∈ [5, 6], ¬ 11 - r < 5) r hr ((hp _).mp h)
  have E := T.exact (nodup_range 7) hr'.1 hr'.2 ((by decide : ∀ r ∈ [5, 6], without (11 - r) (List.range 7) ≠ []) r hr)
  -- The words of the arrangement are words of the face, in both directions.
  have face {ys : List Nat} (sub : ∀ i ∈ List.range 6, ys.getD i 0 ∈ without (11 - r) (List.range 7)) (h : all S ys triples₆ c = true) :
      ∀ w ∈ words c, (w.map fun i => ys.getD i 0) ∈ (keep (without (11 - r) (List.range 7)) ws).erase [] ∧
        (w.map fun i => ys.getD i 0).reverse ∈ (keep (without (11 - r) (List.range 7)) ws).erase [] := fun w hw => by
    obtain ⟨l, b⟩ := all_words h w hw
    have o : ∀ x ∈ w.map fun i => ys.getD i 0, x ∈ without (11 - r) (List.range 7) := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact sub i (words_ok c hc w hw i hi)
    have sm : Small (w.map fun i => ys.getD i 0) :=
      ⟨(List.length_map _).trans l, fun x hx => List.mem_range.mp (mem_without.mp (o x hx)).1⟩
    have sm' : Small (w.map fun i => ys.getD i 0).reverse := ⟨List.length_reverse.trans sm.1, fun x hx => sm.2 x (List.mem_reverse.mp hx)⟩
    have both : S.testBit (REP111Empty.code (w.map fun i => ys.getD i 0)) = true ∧
        S.testBit (REP111Empty.code (w.map fun i => ys.getD i 0).reverse) = true := by
      rcases b with b | b
      · exact ⟨b, back sm b⟩
      · exact ⟨by have := back sm' b; rwa [List.reverse_reverse] at this, b⟩
    have stay {v : Word} (n : v ≠ []) (h : v ∈ keep (without (11 - r) (List.range 7)) ws) :
        v ∈ (keep (without (11 - r) (List.range 7)) ws).erase [] :=
      (List.mem_cons.mp ((perm_front (mem_keep.mpr ⟨(T.empty (nodup_range 7) (by decide)).1, nofun⟩)).mem_iff.mp h)).resolve_left n
    have ne {v : Word} (h : Small v) : v ≠ [] := fun e => by rw [e] at h; cases h.1
    exact ⟨stay (ne sm) (mem_keep.mpr ⟨there sm both.1, o⟩),
      stay (ne sm') (mem_keep.mpr ⟨there sm' both.2, fun x hx => o x (List.mem_reverse.mp hx)⟩)⟩
  rcases h with h | h
  · exact face_void no fp hr hc E fun w hw => (face (names_ok p fp r hr).2.2.2 h w hw).1
  · have fp' := (five_lt p fp).1
    exact face_void no fp' hr hc E.back fun w hw => (face (names_ok _ fp' r hr).2.2.2 h w hw).2

/-! ## Tables for any seven fields -/

/-- **No table for seven fields has the empty list and two absent lists of five fields, with three in common, as its extra lists**, if
step REP161 excludes the 106 arrangements. -/
theorem no_five (no : Excluded) {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α} (h : With₀ ws xs p q)
    (hx : xs.Nodup) (h₇ : xs.length = 7) (hp : p.length = 5) (hq : q.length = 5) (h₃ : (common p q).length = 3) : False := by
  obtain ⟨np, op⟩ := h.clean p (.head _)
  obtain ⟨nq, oq⟩ := h.clean q (.tail _ (.head _))
  let A := common p q
  let B := p.filter fun x => !decide (x ∈ q)
  let C := q.filter fun x => !decide (x ∈ p)
  have mA {x : α} : x ∈ A ↔ x ∈ p ∧ x ∈ q := mem_common
  have mB {x : α} : x ∈ B ↔ x ∈ p ∧ x ∉ q := by
    show x ∈ p.filter _ ↔ _
    rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  have mC {x : α} : x ∈ C ↔ x ∈ q ∧ x ∉ p := by
    show x ∈ q.filter _ ↔ _
    rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  have nAB : (A ++ B).Nodup := List.nodup_append.mpr ⟨np.sublist List.filter_sublist, np.sublist List.filter_sublist, fun x hx y hy e =>
    (mB.mp hy).2 (e ▸ (mA.mp hx).2)⟩
  have mAB {x : α} : x ∈ A ++ B ↔ x ∈ p := by
    rw [List.mem_append, mA, mB]
    exact ⟨fun h => h.elim And.left And.left, fun h => (Decidable.em (x ∈ q)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have mAC {x : α} : x ∈ A ++ C ↔ x ∈ q := by
    rw [List.mem_append, mA, mC]
    exact ⟨fun h => h.elim And.right And.left, fun h => (Decidable.em (x ∈ p)).imp (⟨·, h⟩) (⟨h, ·⟩)⟩
  have nAC : (A ++ C).Nodup := List.nodup_append.mpr ⟨np.sublist List.filter_sublist, nq.sublist List.filter_sublist, fun x hx y hy e =>
    (mC.mp hy).2 (e ▸ (mA.mp hx).1)⟩
  have lA : A.length = 3 := h₃
  have lB : B.length = 2 := by
    have := (Extra.same_length nAB np fun _ => mAB)
    rw [List.length_append] at this; omega
  have lC : C.length = 2 := by
    have := (Extra.same_length nAC nq fun _ => mAC)
    rw [List.length_append] at this; omega
  have nY : (A ++ B ++ C).Nodup := List.nodup_append.mpr ⟨nAB, nq.sublist List.filter_sublist, fun x hx y hy e =>
    (mC.mp hy).2 (e ▸ mAB.mp hx)⟩
  have oY : ∀ x ∈ A ++ B ++ C, x ∈ xs := fun x hx => (List.mem_append.mp hx).elim (fun h => op x (mAB.mp h)) fun h => oq x (mC.mp h).1
  have P : (A ++ B ++ C).Perm xs := by
    obtain ⟨R, hR⟩ := Extra.cover_perm nY oY
    have l := hR.length_eq
    rw [List.length_append, List.length_append, List.length_append] at l
    obtain rfl := List.eq_nil_of_length_eq_zero (show R.length = 0 by omega)
    exact (List.append_nil _ ▸ hR).symm
  have T := h.listed hx P h₇
  have e := Absent.pos_list (s := 0) nY
  rw [P.length_eq, h₇] at e
  have e : (A ++ B ++ C).map (fun x => pos x (A ++ B ++ C)) = List.range 7 :=
    (List.map_congr_left fun _ _ => (Nat.zero_add _).symm).trans e
  generalize hf : (fun x => pos x (A ++ B ++ C)) = f at T e
  rw [List.map_append] at e
  have e₁ : (A ++ B).map f = List.range 5 := by
    have := congrArg (List.take 5) e
    rwa [List.take_append_of_le_length (by rw [List.length_map, List.length_append]; omega),
      List.take_of_length_le (by rw [List.length_map, List.length_append]; omega)] at this
  have e₂ : C.map f = [5, 6] := by
    have := congrArg (List.drop 5) e
    rwa [List.drop_append_of_le_length (by rw [List.length_map, List.length_append]; omega),
      List.drop_of_length_le (by rw [List.length_map, List.length_append]; omega), List.nil_append] at this
  have e₃ : A.map f = [0, 1, 2] := by
    rw [List.map_append] at e₁
    have := congrArg (List.take 3) e₁
    rwa [List.take_append_of_le_length (by rw [List.length_map]; omega), List.take_of_length_le (by rw [List.length_map]; omega)] at this
  refine named no T ((List.length_map _).trans hp) (fun x => ?_) fun x hx => ?_
  · rw [← List.mem_range, ← e₁, List.mem_map, List.mem_map]
    exact exists_congr fun y => and_congr mAB.symm Iff.rfl
  · have : x ∈ q.map f ↔ x ∈ [0, 1, 2] ++ [5, 6] := by
      rw [← e₃, ← e₂, ← List.map_append, List.mem_map, List.mem_map]
      exact exists_congr fun y => and_congr mAC.symm Iff.rfl
    exact this.trans ((by decide : ∀ x ∈ List.range 7, x ∈ [0, 1, 2] ++ [5, 6] ↔ x ∉ [3, 4]) x hx)

end Cleap.Tests.REP159

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP159.covered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.covered
/-- info: 'Cleap.Tests.REP159.all_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.all_ok
/-- info: 'Cleap.Tests.REP159.all_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.all_words
/-- info: 'Cleap.Tests.REP159.rights_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.rights_ok
/-- info: 'Cleap.Tests.REP159.covers_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.covers_ok
/-- info: 'Cleap.Tests.REP159.case_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.case_of
/-- info: 'Cleap.Tests.REP159.sets_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.sets_all
/-- info: 'Cleap.Tests.REP159.sets_back' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.sets_back
/-- info: 'Cleap.Tests.REP159.fives_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.fives_all
/-- info: 'Cleap.Tests.REP159.wrong' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.wrong
/-- info: 'Cleap.Tests.REP159.changed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.changed
/-- info: 'Cleap.Tests.REP159.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.counts
/-- info: 'Cleap.Tests.REP159.middle_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.middle_of
/-- info: 'Cleap.Tests.REP159.names_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.names_ok
/-- info: 'Cleap.Tests.REP159.words_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.words_ok
/-- info: 'Cleap.Tests.REP159.five_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.five_lt
/-- info: 'Cleap.Tests.REP159.mem_fives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.mem_fives
/-- info: 'Cleap.Tests.REP159.face_void' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.face_void
/-- info: 'Cleap.Tests.REP159.named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.named
/-- info: 'Cleap.Tests.REP159.no_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP159.no_five
