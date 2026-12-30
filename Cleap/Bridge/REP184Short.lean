import Cleap.Bridge.REP94Faces
import Cleap.Bridge.REP121Near
import Cleap.Bridge.REP139Present

/-!
# Cleap.Bridge.REP184Short: one short spare word, and one field that the others may lack (step REP184)

doc/TASK-LEAN-AFTER-1508.md (#1570), "REP184"; results in doc/reports/REPORT-REP184.md. `Over ws xs P` (step REP139)
says that in the view without `m` the tails `ws` give each demand once, and the words `P m` besides. Step REP173 has the
case that one of these words is short and the others have all fields. Here the others may lack the field `g`, which the
brief calls exceptional.

* `Short`: in each view one word lacks two of the fields other than `g`, and the others have all of these.
* **`Short.word`**: if any two views agree, the short words are the views of one word `s`. The order of its fields is
  found too, and so is whether it has `g`. **`Lone`** says that `s` is this word.
* **`Lone.tight`, `Lone.face`**: the face without a field of `s` other than `g` is a tight table. The face without any
  other field but `g` has `s` as its only surplus. About the face without `g` itself nothing is said.
* `Lone.all_tight`: if `s` is one of the tails, all faces but that of `g` are tight without it.
* `Lone.mirror`: all words read backwards.
* **`ordered`**: the pairs of the tails put all fields in a row, with those of `s` next to each other and backwards.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Slot

open Bij (nodup_map_inj perm_front perm_same)
open Present (Over Fit)
open Single (Near)

variable {α : Type} [DecidableEq α] {ws : List (List α)} {P : α → List (List α)} {xs s : List α} {g : α}

/-! ## The pattern -/

/-- Two fields other than `m` and `g` aren't in the word. -/
def Thin (xs : List α) (g m : α) (w : List α) : Prop := 2 ≤ (xs.filter fun x => decide (x ≠ m ∧ x ≠ g ∧ x ∉ w)).length
instance {m : α} {w : List α} : Decidable (Thin xs g m w) := inferInstanceAs (Decidable (_ ≤ _))

/-- All fields other than `m` and `g` are in the word. -/
def Wide (xs : List α) (g m : α) (w : List α) : Prop := ∀ x ∈ xs, x ≠ m → x ≠ g → x ∈ w

/-- **The pattern**: in each view one word lacks two fields besides `m` and `g`, and the others have all of them. -/
def Short (P : α → List (List α)) (xs : List α) (g : α) : Prop :=
  ∀ m ∈ xs, ∃ u T, (P m).Perm (u :: T) ∧ Thin xs g m u ∧ ∀ t ∈ T, Wide xs g m t

/-- **One word `s` for all views**: without `m` it is one of them, and the others have all fields but `g`. -/
def Lone (P : α → List (List α)) (xs : List α) (g : α) (s : List α) : Prop :=
  ∀ m ∈ xs, ∃ T, (P m).Perm (without m s :: T) ∧ ∀ t ∈ T, Wide xs g m t

theorem Thin.other {m : α} {w : List α} (h : Thin xs g m w) (hn : xs.Nodup) (n : α) :
    ∃ x ∈ xs, x ≠ m ∧ x ≠ g ∧ x ≠ n ∧ x ∉ w := by
  unfold Thin at h
  match e : xs.filter fun x => decide (x ≠ m ∧ x ≠ g ∧ x ∉ w), h with
  | a :: b :: r, _ =>
    have hd : (a :: b :: r).Nodup := e ▸ hn.sublist List.filter_sublist
    have ab : a ≠ b := fun h => (List.nodup_cons.mp hd).1 (h ▸ List.mem_cons_self)
    have ha := List.mem_filter.mp (e ▸ List.mem_cons_self : a ∈ xs.filter fun x => decide (x ≠ m ∧ x ≠ g ∧ x ∉ w))
    have hb := List.mem_filter.mp (e ▸ List.mem_cons_of_mem _ List.mem_cons_self :
      b ∈ xs.filter fun x => decide (x ≠ m ∧ x ≠ g ∧ x ∉ w))
    obtain ⟨a₁, a₂, a₃⟩ := of_decide_eq_true ha.2
    obtain ⟨b₁, b₂, b₃⟩ := of_decide_eq_true hb.2
    by_cases c : a = n
    · exact ⟨b, hb.1, b₁, b₂, fun h => ab (c.trans h.symm), b₃⟩
    · exact ⟨a, ha.1, a₁, a₂, c, a₃⟩

/-- **The thin words are one word.** Only the thin word of a view still lacks a field when another field is erased. -/
theorem Short.word (h : Short P xs g) (A : Fit P xs) (hn : xs.Nodup) (h₄ : 4 ≤ xs.length)
    (clean : ∀ m ∈ xs, ∀ w ∈ P m, w.Nodup ∧ ∀ x ∈ w, x ∈ xs ∧ x ≠ m) :
    ∃ s : List α, (s.Nodup ∧ ∀ x ∈ s, x ∈ xs) ∧ Lone P xs g s := by
  let u : α → List α := fun m => ((P m).find? fun w => decide (Thin xs g m w)).getD []
  have wide_thin {m : α} {t : List α} (f : Wide xs g m t) : ¬ Thin xs g m t := fun h => by
    obtain ⟨x, hx, ne, ng, _, no⟩ := h.other hn m
    exact no (f x hx ne ng)
  have hu : ∀ m ∈ xs, Thin xs g m (u m) ∧ ∃ T, (P m).Perm (u m :: T) ∧ ∀ t ∈ T, Wide xs g m t := fun m hm => by
    obtain ⟨v, T, p, hv, hT⟩ := h m hm
    have : u m = v := by
      show ((P m).find? fun w => decide (Thin xs g m w)).getD [] = v
      match e : (P m).find? fun w => decide (Thin xs g m w) with
      | none => exact (List.find?_eq_none.mp e v (p.mem_iff.mpr List.mem_cons_self) (decide_eq_true hv)).elim
      | some w =>
        have hw : Thin xs g m w :=
          of_decide_eq_true (p := Thin xs g m w) (List.find?_some (p := fun w => decide (Thin xs g m w)) e)
        refine (List.mem_cons.mp (p.mem_iff.mp (List.mem_of_find?_eq_some e))).resolve_right fun h => ?_
        exact wide_thin (hT w h) hw
    exact this ▸ ⟨hv, T, p, hT⟩
  have agree : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → without j (u i) = without i (u j) := fun i hi j hj ne => by
    obtain ⟨ti, T, p, _⟩ := hu i hi
    obtain ⟨_, T', p', hT'⟩ := hu j hj
    have m := (((p.map (without j)).symm.trans (A i hi j hj ne)).trans (p'.map (without i))).mem_iff.mp
      List.mem_cons_self
    refine (List.mem_cons.mp m).resolve_right fun h => ?_
    obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    obtain ⟨x, hx, xi, xg, xj, no⟩ := ti.other hn j
    exact no (mem_without.mp (e ▸ mem_without.mpr ⟨hT' t ht x hx xj xg, xi⟩ : x ∈ without j (u i))).1
  have parts : Extra.Parts u xs := by
    have ok := fun m hm => clean m hm (u m) (by
      obtain ⟨_, T, p, _⟩ := hu m hm; exact p.mem_iff.mpr List.mem_cons_self)
    exact ⟨fun m hm => (ok m hm).1, fun m hm => (ok m hm).2, agree⟩
  exact ⟨Extra.glue u xs, Extra.glue_nodup hn h₄ parts, fun m hm => by
    rw [Extra.glue_fits hn h₄ parts m hm]; exact (hu m hm).2⟩

/-! ## The faces -/

/-- **A field of the word gives a tight face**, unless it is `g`. -/
theorem Lone.tight (h : Lone P xs g s) (O : Over ws xs P) (hn : xs.Nodup) (h₃ : 3 ≤ xs.length) {x : α} (hx : x ∈ xs)
    (ng : x ≠ g) (hs : x ∈ s) : Tight (keep (without x xs) ws) (without x xs) := O.tight hn h₃ hx fun m hm ne w hw => by
  obtain ⟨T, p, hT⟩ := h m hm
  rcases List.mem_cons.mp (p.mem_iff.mp hw) with rfl | hw
  · exact mem_without.mpr ⟨hs, ne.symm⟩
  · exact hT w hw x hx ne.symm ng

/-- **Each other field but `g` leaves this word as the only surplus on its face.** -/
theorem Lone.face (h : Lone P xs g s) (O : Over ws xs P) (clean : ∀ w ∈ ws, w.Nodup) (hn : xs.Nodup)
    (os : ∀ x ∈ s, x ∈ xs) {x : α} (hx : x ∈ xs) (ng : x ≠ g) (no : x ∉ s) :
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
        exact ((mem_without.mp (a x (hT t ht x hx ne.symm ng))).2 rfl).elim
    have one : ∀ y ∈ without m s, y ∈ without x xs := fun y hy =>
      mem_without.mpr ⟨os y (mem_without.mp hy).1, fun e => no (e ▸ (mem_without.mp hy).1)⟩
    rw [Rest.keep_map hm, Rest.keep_append, Rest.keep_cons, ite_eq_left one, none] at a
    have t := Rest.keep_targets (ys := without x xs) hn (hn.sublist List.filter_sublist)
      (fun y hy => (mem_without.mp hy).1) m
    exact (a.trans (t.append_right _)).trans List.perm_append_comm

/-- **If the word is a tail, and not the only empty one, all faces but that of `g` are tight** once it is left out. -/
theorem Lone.all_tight (h : Lone P xs g s) (O : Over ws xs P) (hn : xs.Nodup) (h₃ : 3 ≤ xs.length) (hs : s ∈ ws)
    (ho : [] ∈ ws.erase s) : ∀ x ∈ xs, x ≠ g → Tight (keep (without x xs) (ws.erase s)) (without x xs) := by
  have front {m : α} (hm : m ∈ xs) : ∃ T, (P m).Perm (without m s :: T) ∧ ((P m).erase (without m s)).Perm T ∧
      ∀ t ∈ T, Wide xs g m t := by
    obtain ⟨T, p, hT⟩ := h m hm
    exact ⟨T, p, ((perm_front (p.mem_iff.mpr List.mem_cons_self)).symm.trans p).cons_inv, hT⟩
  have O' : Over (ws.erase s) xs (fun m => (P m).erase (without m s)) := ⟨ho, fun m hm => by
    obtain ⟨T, p, e, _⟩ := front hm
    have a := ((perm_front hs).map (without m)).symm.trans ((O.all m hm).trans (p.append_left _))
    rw [List.map_cons] at a
    exact (a.trans List.perm_middle).cons_inv.trans (e.symm.append_left _)⟩
  intro x hx ng
  refine O'.tight hn h₃ hx fun m hm ne w hw => ?_
  obtain ⟨T, _, e, hT⟩ := front hm
  exact hT w (e.mem_iff.mp hw) x hx ne.symm ng

/-! ## Read backwards -/

theorem without_reverse {m : α} {w : List α} : without m w.reverse = (without m w).reverse := List.filter_reverse

/-- **All tails read backwards.** -/
theorem over_mirror (O : Over ws xs P) (hn : xs.Nodup) : Over (ws.map List.reverse) xs fun m =>
    (P m).map List.reverse where
  empty := List.mem_map.mpr ⟨[], O.empty, rfl⟩
  all m hm := by
    have e : (ws.map List.reverse).map (without m) = (ws.map (without m)).map List.reverse := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun w _ => without_reverse
    have t : ((Extra.targets xs m).map List.reverse).Perm (Extra.targets xs m) := by
      refine perm_same (nodup_map (Extra.targets_nodup hn m) fun _ _ _ _ e => List.reverse_inj.mp e)
        (Extra.targets_nodup hn m) fun w => ?_
      have back {u : List α} (h : u ∈ Extra.targets xs m) : u.reverse ∈ Extra.targets xs m := by
        obtain ⟨a, b⟩ := Extra.mem_targets.mp h
        exact Extra.mem_targets.mpr ⟨u.reverse_perm.nodup_iff.mpr a, fun x hx => b x (List.mem_reverse.mp hx)⟩
      refine ⟨fun h => ?_, fun h => List.mem_map.mpr ⟨_, back h, List.reverse_reverse w⟩⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact back hu
    rw [e]
    refine ((O.all m hm).map List.reverse).trans ?_
    rw [List.map_append]
    exact t.append_right _

theorem Lone.mirror (h : Lone P xs g s) : Lone (fun m => (P m).map List.reverse) xs g s.reverse := fun m hm => by
  obtain ⟨T, p, hT⟩ := h m hm
  refine ⟨T.map List.reverse, ?_, fun t ht x hx ne ng => ?_⟩
  · rw [without_reverse]; exact p.map List.reverse
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact List.mem_reverse.mpr (hT u hu x hx ne ng)

/-! ## The order of all fields -/

/-- **The fields stand in a row along the pairs**, those of `s` next to each other. The faces say where each field
stands: the tight one without `x` orders all others, and by `near` each field that `s` lacks comes before all of `s` or
after all of it. -/
theorem ordered (hn : xs.Nodup) (os : ∀ y ∈ s, y ∈ xs) (hs : s.Nodup) {x : α}
    (T : Tight (keep (without x xs) ws) (without x xs)) (hx : x ∈ s)
    (h₂ : 2 ≤ s.length) (near : Near ws (xs.filter fun z => decide (z ∉ s)) s) :
    ∃ A B : List α, (A ++ (s.reverse ++ B)).Perm xs ∧ Runs ws (A ++ (s.reverse ++ B)) := by
  obtain ⟨z, hz, zx⟩ : ∃ z ∈ s, z ≠ x := by
    match s, h₂, hs with
    | a :: b :: _, _, hs =>
      by_cases c : a = x
      · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, fun e =>
          (List.nodup_cons.mp hs).1 ((c.trans e.symm) ▸ List.mem_cons_self)⟩
      · exact ⟨a, List.mem_cons_self, c⟩
  obtain ⟨q, p, r⟩ : ∃ q : List α, q.Perm (without x xs) ∧ Runs (keep (without x xs) ws) q :=
    ⟨_, arrange_perm _ _, T.arrange_runs (hn.sublist List.filter_sublist) fun _ h => h⟩
  have r : Runs ws q := r.imp fun h => (mem_keep.mp h).1
  have hq : q.Nodup := p.nodup_iff.mpr (hn.sublist List.filter_sublist)
  have mq {y : α} : y ∈ q ↔ y ∈ xs ∧ y ≠ x := p.mem_iff.trans mem_without
  -- Along `q` two fields come in the order of their pair.
  let first : α → Bool := fun y => decide (y ∉ s) && decide ([y, z] ∈ ws)
  let last : α → Bool := fun y => decide (y ∉ s) && !decide ([y, z] ∈ ws)
  have mf {y : α} : y ∈ q.filter first ↔ (y ∈ xs ∧ y ∉ s) ∧ [y, z] ∈ ws := by
    rw [List.mem_filter, mq, Bool.and_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.2.2⟩, fun h => ⟨⟨h.1.1, fun e => h.1.2 (e ▸ hx)⟩, h.1.2, h.2⟩⟩
  have ml {y : α} : y ∈ q.filter last ↔ (y ∈ xs ∧ y ∉ s) ∧ [y, z] ∉ ws := by
    rw [List.mem_filter, mq, Bool.and_eq_true_iff, decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.2.2⟩, fun h => ⟨⟨h.1.1, fun e => h.1.2 (e ▸ hx)⟩, h.1.2, h.2⟩⟩
  have free {y : α} (h : y ∈ xs ∧ y ∉ s) : y ∈ xs.filter fun z => decide (z ∉ s) :=
    List.mem_filter.mpr ⟨h.1, decide_eq_true h.2⟩
  have mz : z ∈ without x xs := mem_without.mpr ⟨os z hz, zx⟩
  have inner {a b : α} (ha : a ∈ without x xs) (hb : b ∈ without x xs) (h : [a, b] ∈ ws) : [a, b] ∈ keep
      (without x xs) ws :=
    mem_keep.mpr ⟨h, fun y hy => (List.mem_cons.mp hy).elim (· ▸ ha) fun hy => List.mem_singleton.mp hy ▸ hb⟩
  have one {y : α} (h : y ∈ xs ∧ y ∉ s) (a : [y, z] ∈ ws) (b : [z, y] ∈ ws) : False := by
    have my : y ∈ without x xs := mem_without.mpr ⟨h.1, fun e => h.2 (e ▸ hx)⟩
    exact (T.one_way my mz fun e => h.2 (e ▸ hz)).2 ⟨inner my mz a, inner mz my b⟩
  have before {y : α} (h : (y ∈ xs ∧ y ∉ s) ∧ [y, z] ∈ ws) : ∀ v ∈ s, [y, v] ∈ ws :=
    (near.out y (free h.1) h.1.2).resolve_left fun a => one h.1 h.2 (a z hz)
  have after {y : α} (h : (y ∈ xs ∧ y ∉ s) ∧ [y, z] ∉ ws) : ∀ v ∈ s, [v, y] ∈ ws :=
    (near.out y (free h.1) h.1.2).resolve_right fun a => h.2 (a z hz)
  have R : Runs ws (q.filter first ++ (s.reverse ++ q.filter last)) := by
    refine List.pairwise_append.mpr ⟨r.sublist List.filter_sublist, List.pairwise_append.mpr
      ⟨List.pairwise_reverse.mpr near.back, r.sublist List.filter_sublist, fun v hv y hy => ?_⟩, fun a ha b hb => ?_⟩
    · exact after (ml.mp hy) v (List.mem_reverse.mp hv)
    · have ha := mf.mp ha
      rcases List.mem_append.mp hb with hb | hb
      · exact before ha b (List.mem_reverse.mp hb)
      · have hb := ml.mp hb
        have ma : a ∈ without x xs := mem_without.mpr ⟨ha.1.1, fun e => ha.1.2 (e ▸ hx)⟩
        have mb : b ∈ without x xs := mem_without.mpr ⟨hb.1.1, fun e => hb.1.2 (e ▸ hx)⟩
        exact (mem_keep.mp (T.trans (inner ma mz ha.2) (inner mz mb (after hb z hz)))).1
  refine ⟨_, _, perm_same ?_ hn fun y => ?_, R⟩
  · refine List.nodup_append.mpr ⟨hq.sublist List.filter_sublist, List.nodup_append.mpr
      ⟨s.reverse_perm.nodup_iff.mpr hs, hq.sublist List.filter_sublist, fun v hv y hy e => ?_⟩, fun a ha b hb e => ?_⟩
    · exact (ml.mp hy).1.2 (e ▸ List.mem_reverse.mp hv)
    · have ha := mf.mp ha
      rcases List.mem_append.mp hb with hb | hb
      · exact ha.1.2 (e ▸ List.mem_reverse.mp hb)
      · exact (ml.mp hb).2 (e ▸ ha.2)
  · rw [List.mem_append, List.mem_append, mf, ml, List.mem_reverse]
    constructor
    · rintro (h | h | h)
      · exact h.1.1
      · exact os y h
      · exact h.1.1
    · intro h
      by_cases c : y ∈ s
      · exact .inr (.inl c)
      · by_cases d : [y, z] ∈ ws
        · exact .inl ⟨⟨h, c⟩, d⟩
        · exact .inr (.inr ⟨⟨h, c⟩, d⟩)

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Slot.Short.word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Short.word
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Slot.Lone.tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lone.tight
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Slot.Lone.face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lone.face
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Slot.Lone.all_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lone.all_tight
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Slot.over_mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms over_mirror
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Slot.Lone.mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lone.mirror
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Slot.ordered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ordered

end Cleap.Trace.Obs.FieldsEnv.Slot
