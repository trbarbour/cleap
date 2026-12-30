import Cleap.Bridge.REP94Faces
import Cleap.Bridge.REP111One
import Cleap.Bridge.REP121Near
import Cleap.Bridge.REP139Present

/-!
# Cleap.Bridge.REP173Lone: one surplus word lacks fields and the others have all (step REP173)

doc/TASK-LEAN-AFTER-1440.md (#1508), "REP173"; results in doc/reports/REPORT-REP173.md. `Over ws xs P` (step REP139)
says that in the view without `m` the tails `ws` give each demand once, and the words `P m` besides. Any number of
tails and of surplus words is allowed, and equal words count as often as they come.

* `Split`: in each view one surplus word lacks two of the other fields, and the others have all of them.
* **`Split.single`**: if any two views agree, the words that lack fields are the views of one word.
* **`Single.tight`, `Single.face`**: the face without a field of this word is a tight table. The face without any
  other field has the word as its only surplus.
* `Single.all_tight`: if the word is one of the tails, all faces are tight without it.
* `empty_fam`: the empty word as the only surplus of a face leaves a table of step REP111, without the empty tail.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Alone

open Bij (nodup_map_inj perm_front)
open Present (Over Fit)

variable {α : Type} [DecidableEq α] {ws : List (List α)} {P : α → List (List α)} {xs s : List α}

/-! ## The pattern -/

/-- Two fields other than `m` aren't in the word. -/
def Thin (xs : List α) (m : α) (w : List α) : Prop := 2 ≤ (xs.filter fun x => decide (x ≠ m ∧ x ∉ w)).length
instance {m : α} {w : List α} : Decidable (Thin xs m w) := inferInstanceAs (Decidable (_ ≤ _))

/-- All fields other than `m` are in the word. -/
def Full (xs : List α) (m : α) (w : List α) : Prop := ∀ x ∈ xs, x ≠ m → x ∈ w

/-- **The pattern**: in each view one word lacks two fields besides `m`, and the others have all of them. -/
def Split (P : α → List (List α)) (xs : List α) : Prop :=
  ∀ m ∈ xs, ∃ u T, (P m).Perm (u :: T) ∧ Thin xs m u ∧ ∀ t ∈ T, Full xs m t

/-- **One word `s` for all views**: without `m` it is one of them, and the others have all fields. -/
def Single (P : α → List (List α)) (xs s : List α) : Prop :=
  ∀ m ∈ xs, ∃ T, (P m).Perm (without m s :: T) ∧ ∀ t ∈ T, Full xs m t

theorem Thin.other {m : α} {w : List α} (h : Thin xs m w) (hn : xs.Nodup) (n : α) :
    ∃ x ∈ xs, x ≠ m ∧ x ≠ n ∧ x ∉ w := by
  unfold Thin at h
  match e : xs.filter fun x => decide (x ≠ m ∧ x ∉ w), h with
  | a :: b :: r, _ =>
    have hd : (a :: b :: r).Nodup := e ▸ hn.sublist List.filter_sublist
    have ab : a ≠ b := fun h => (List.nodup_cons.mp hd).1 (h ▸ List.mem_cons_self)
    have ha := List.mem_filter.mp (e ▸ List.mem_cons_self : a ∈ xs.filter fun x => decide (x ≠ m ∧ x ∉ w))
    have hb := List.mem_filter.mp (e ▸ List.mem_cons_of_mem _ List.mem_cons_self :
      b ∈ xs.filter fun x => decide (x ≠ m ∧ x ∉ w))
    by_cases c : a = n
    · exact ⟨b, hb.1, (of_decide_eq_true hb.2).1, fun h => ab (c.trans h.symm), (of_decide_eq_true hb.2).2⟩
    · exact ⟨a, ha.1, (of_decide_eq_true ha.2).1, c, (of_decide_eq_true ha.2).2⟩

/-- **The thin words are one word.** Only the thin word of a view still lacks a field when another field is erased. -/
theorem Split.single (h : Split P xs) (A : Fit P xs) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length)
    (clean : ∀ m ∈ xs, ∀ w ∈ P m, w.Nodup ∧ ∀ x ∈ w, x ∈ xs ∧ x ≠ m) :
    ∃ s : List α, (s.Nodup ∧ ∀ x ∈ s, x ∈ xs) ∧ Single P xs s := by
  let u : α → List α := fun m => ((P m).find? fun w => decide (Thin xs m w)).getD []
  have full_thin {m : α} {t : List α} (f : Full xs m t) : ¬ Thin xs m t := fun h => by
    obtain ⟨x, hx, ne, _, no⟩ := h.other hn m
    exact no (f x hx ne)
  have hu : ∀ m ∈ xs, Thin xs m (u m) ∧ ∃ T, (P m).Perm (u m :: T) ∧ ∀ t ∈ T, Full xs m t := fun m hm => by
    obtain ⟨v, T, p, hv, hT⟩ := h m hm
    have : u m = v := by
      show ((P m).find? fun w => decide (Thin xs m w)).getD [] = v
      match e : (P m).find? fun w => decide (Thin xs m w) with
      | none => exact (List.find?_eq_none.mp e v (p.mem_iff.mpr List.mem_cons_self) (decide_eq_true hv)).elim
      | some w =>
        have hw : Thin xs m w :=
          of_decide_eq_true (p := Thin xs m w) (List.find?_some (p := fun w => decide (Thin xs m w)) e)
        refine (List.mem_cons.mp (p.mem_iff.mp (List.mem_of_find?_eq_some e))).resolve_right fun h => ?_
        exact full_thin (hT w h) hw
    exact this ▸ ⟨hv, T, p, hT⟩
  have agree : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → without j (u i) = without i (u j) := fun i hi j hj ne => by
    obtain ⟨ti, T, p, _⟩ := hu i hi
    obtain ⟨_, T', p', hT'⟩ := hu j hj
    have m := (((p.map (without j)).symm.trans (A i hi j hj ne)).trans (p'.map (without i))).mem_iff.mp
      List.mem_cons_self
    refine (List.mem_cons.mp m).resolve_right fun h => ?_
    obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    obtain ⟨x, hx, xi, xj, no⟩ := ti.other hn j
    exact no (mem_without.mp (e ▸ mem_without.mpr ⟨hT' t ht x hx xj, xi⟩ : x ∈ without j (u i))).1
  have parts : Extra.Parts u xs := by
    have ok := fun m hm => clean m hm (u m) (by
      obtain ⟨_, T, p, _⟩ := hu m hm; exact p.mem_iff.mpr List.mem_cons_self)
    exact ⟨fun m hm => (ok m hm).1, fun m hm => (ok m hm).2, agree⟩
  exact ⟨Extra.glue u xs, Extra.glue_nodup hn h₄ parts, fun m hm => by
    rw [Extra.glue_fits hn h₄ parts m hm]; exact (hu m hm).2⟩

/-! ## The faces -/

/-- **A field that the word has gives a tight face.** -/
theorem Single.tight (h : Single P xs s) (O : Over ws xs P) (hn : xs.Nodup) (h₃ : 3 ≤ xs.length) {x : α} (hx : x ∈ xs)
    (hs : x ∈ s) : Tight (keep (without x xs) ws) (without x xs) := O.tight hn h₃ hx fun m hm ne w hw => by
  obtain ⟨T, p, hT⟩ := h m hm
  rcases List.mem_cons.mp (p.mem_iff.mp hw) with rfl | hw
  · exact mem_without.mpr ⟨hs, ne.symm⟩
  · exact hT w hw x hx ne.symm

/-- **A field that the word lacks leaves this word as the only surplus on its face.** -/
theorem Single.face (h : Single P xs s) (O : Over ws xs P) (clean : ∀ w ∈ ws, w.Nodup) (hn : xs.Nodup)
    (os : ∀ x ∈ s, x ∈ xs) {x : α} (hx : x ∈ xs) (no : x ∉ s) :
    Rest.Surplus (keep (without x xs) ws) (without x xs) [s] where
  nodup w hw := clean w (mem_keep.mp hw).1
  over w hw := (mem_keep.mp hw).2
  all m hm := by
    obtain ⟨mx, ne⟩ := mem_without.mp hm
    obtain ⟨T, p, hT⟩ := h m mx
    have a := Rest.keep_perm (ys := without x xs) ((O.all m mx).trans ((p.append_left _)))
    have none : keep (without x xs) T = [] := by
      match e : keep (without x xs) T with
      | [] => rfl
      | t :: _ =>
        obtain ⟨ht, a⟩ := mem_keep.mp (e ▸ List.mem_cons_self : t ∈ keep (without x xs) T)
        exact ((mem_without.mp (a x (hT t ht x hx ne.symm))).2 rfl).elim
    have one : ∀ y ∈ without m s, y ∈ without x xs := fun y hy =>
      mem_without.mpr ⟨os y (mem_without.mp hy).1, fun e => no (e ▸ (mem_without.mp hy).1)⟩
    rw [Rest.keep_map hm, Rest.keep_append, Rest.keep_cons, ite_eq_left one, none] at a
    have t := Rest.keep_targets (ys := without x xs) hn (hn.sublist List.filter_sublist)
      (fun y hy => (mem_without.mp hy).1) m
    exact (a.trans (t.append_right _)).trans List.perm_append_comm

/-! ## The word is no tail -/

/-- Without the word as a tail, the full words are the surplus. -/
theorem Single.rest (h : Single P xs s) (O : Over ws xs P) (hs : s ∈ ws) (ho : [] ∈ ws.erase s) :
    Over (ws.erase s) xs (fun m => (P m).erase (without m s)) ∧
      ∀ m ∈ xs, ∀ t ∈ (P m).erase (without m s), Full xs m t := by
  have front {m : α} (hm : m ∈ xs) : ∃ T, (P m).Perm (without m s :: T) ∧ ((P m).erase (without m s)).Perm T ∧
      ∀ t ∈ T, Full xs m t := by
    obtain ⟨T, p, hT⟩ := h m hm
    exact ⟨T, p, ((perm_front (p.mem_iff.mpr List.mem_cons_self)).symm.trans p).cons_inv, hT⟩
  refine ⟨⟨ho, fun m hm => ?_⟩, fun m hm t ht => ?_⟩
  · obtain ⟨T, p, e, _⟩ := front hm
    have a := ((perm_front hs).map (without m)).symm.trans ((O.all m hm).trans (p.append_left _))
    rw [List.map_cons] at a
    exact (a.trans List.perm_middle).cons_inv.trans (e.symm.append_left _)
  · obtain ⟨T, _, e, hT⟩ := front hm
    exact hT t (e.mem_iff.mp ht)

/-- **If the word is a tail, and not the only empty one, all faces are tight** once it is left out. -/
theorem Single.all_tight (h : Single P xs s) (O : Over ws xs P) (hn : xs.Nodup) (h₃ : 3 ≤ xs.length) (hs : s ∈ ws)
    (ho : [] ∈ ws.erase s) : ∀ x ∈ xs, Tight (keep (without x xs) (ws.erase s)) (without x xs) := fun x hx =>
  have ⟨O', full⟩ := h.rest O hs ho
  O'.tight hn h₃ hx fun m hm ne w hw => full m hm w hw x hx ne.symm

/-! ## The empty word -/

/-- The other tails on a face, if the empty word is the only surplus there and one tail is empty: each demand has one,
and the empty one isn't there. This is what step REP111 has for a field of its absent list. -/
theorem empty_fam (S : Rest.Surplus ws xs [[]]) (hn : xs.Nodup) (ho : [] ∈ ws) (one : ws.count [] ≤ 1) :
    Bij.Fam xs fun w => w ∈ ws ∧ w ≠ [] := by
  have f := perm_front ho
  have n : [] ∉ ws.erase [] := fun h => by
    have c := f.count_eq []
    rw [List.count_cons_self] at c
    have := List.count_pos_iff.mpr h
    omega
  have inside {w : List α} : w ∈ ws.erase [] ↔ w ∈ ws ∧ w ≠ [] :=
    ⟨fun h => ⟨f.mem_iff.mpr (List.mem_cons_of_mem _ h), fun e => n (e ▸ h)⟩,
      fun h => (List.mem_cons.mp (f.mem_iff.mp h.1)).resolve_left h.2⟩
  have all {m : α} (hm : m ∈ xs) : ((ws.erase []).map (without m)).Perm (Extra.targets xs m) :=
    ((f.map _).symm.trans (S.all m hm)).cons_inv
  refine ⟨fun w h => ⟨S.nodup w h.1, S.over w h.1⟩, fun m hm u hu hs => ?_, fun m hm w v hw hv e => ?_,
    fun h => h.2 rfl⟩
  · obtain ⟨w, hw, e⟩ := List.mem_map.mp ((all hm).mem_iff.mpr (Extra.mem_targets.mpr ⟨hu, hs⟩))
    exact ⟨w, inside.mp hw, e⟩
  · exact nodup_map_inj ((all hm).nodup_iff.mpr (Extra.targets_nodup hn m)) w (inside.mpr hw) v (inside.mpr hv) e

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Alone.Split.single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Split.single
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Alone.Single.tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Single.tight
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Alone.Single.face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Single.face
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Alone.Single.all_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Single.all_tight
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Alone.empty_fam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms empty_fam

end Cleap.Trace.Obs.FieldsEnv.Alone
