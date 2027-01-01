import Cleap.Bridge.REP195Orders
import Cleap.Tests.REP186Sound

/-!
# Cleap.Tests.REP197Check: known faces and orders of the absent lists together (step REP197)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP197"; results in doc/reports/REPORT-REP197.md. A table for seven fields lacks four lists. Its
fields have the names 0 to 6, along the pairs of the table (step REP186). A field that one list lacks at most has a face among step
REP152's tables, which gives this list with its order. A field that just two lists lack has a rule (step REP195).

* **`refuted`**: goes through all ways to give the pattern's fields these names, and to choose tables for the faces, such that the
  faces agree in pairs. A list that one face gives is the same list for all other fields. In the end the rules are tried, with the lists
  that the faces give. True if nothing is left.
* **`refuted_sound`**: then no table has this pattern. Without rules this needs no premise.
-/

namespace Cleap.Tests.REP197

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Orders
open Cleap.Trace.Obs.FieldsEnv.Rest (left mem_left)
open Rest.Lists (mask pattern miss miss_map miss_mask Extras)
open Open.Several.Bare (every of_every)
open Absent (Word pos)
open Seven (raise)
open REP186 (Face Shows agree faces faceOf tables cut heeds mark face_of)
open REP152 (key named fit)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The check -/

/-- How many fields list `j` has. -/
def size (ms : List (List Bool)) (j : Nat) : Nat := (ms.filter fun m => m.getD j false).length

/-- What is chosen so far. -/
structure Chosen where
  /-- The names, the last one first, and which lists have them. -/
  masks : List (Nat × List Bool)
  faces : List Face
  /-- The lists that a face gives. -/
  lists : List (Nat × Word)

/-- Can the field `a` be in the lists that `m` says? Those that are known decide. -/
def Chosen.takes (C : Chosen) (a : Nat) (m : List Bool) : Bool := C.lists.all fun l => l.2.elem a == m.getD l.1 false

/-- Can list `j` be the one that this face lacks? -/
def Chosen.gives (ms : List (List Bool)) (C : Chosen) (j : Nat) (x : Face) : Bool :=
  Nat.beq x.lack.length (size ms j) && ((C.masks.all fun c => x.lack.elem c.1 == c.2.getD j false) &&
    C.lists.all fun l => !Nat.beq l.1 j || Absent.same l.2 x.lack)

/-- Do no orders of the other lists fit? -/
def Chosen.unfit (T : List Rule) (C : Chosen) : Bool :=
  (fun q => (fun es => !solve es (((Orders.lists q es).filter fun i => (C.lists.lookup i).isNone).map fun i =>
    (i, orders (support q i))) C.lists) (edges T q)) (C.masks.reverse.map (·.2))

/-- **Is there no way** to give the fields `bag` the names `as`, with faces that agree, and with orders that fit? -/
noncomputable def refuted (T : List Rule) (ms : List (List Bool)) : List Nat → List (List Bool) → Chosen → Bool
  | [], _, C => C.unfit T
  | a :: as, bag, C => every (fun m => !C.takes a m || match miss m [0, 1, 2, 3] with
    | [] => every (fun x => !x.lack.isEmpty || (!every (agree x) C.faces ||
        refuted T ms as (bag.erase m) ⟨(a, m) :: C.masks, x :: C.faces, C.lists⟩)) (faces a)
    | [j] => every (fun x => !C.gives ms j x || (!every (agree x) C.faces ||
        refuted T ms as (bag.erase m) ⟨(a, m) :: C.masks, x :: C.faces, (j, x.lack) :: C.lists⟩)) (faces a)
    | _ => refuted T ms as (bag.erase m) ⟨(a, m) :: C.masks, C.faces, C.lists⟩) bag.eraseDups

/-- **The check of a pattern**: each list has four fields or more, and there is no way. -/
noncomputable def excludes (T : List Rule) (ms : List (List Bool)) : Bool :=
  ((List.range 4).all fun j => Nat.ble 4 (size ms j)) && refuted T ms (List.range 7) ms ⟨[], [], []⟩

/-! ## Two faces of one table agree -/

noncomputable def full (a : Nat) (x : Word × Nat) : Face := faceOf a (x, (List.range 6).map (key x.2))

section
variable {ws rs : List Word} {a b : Nat} {x y : Word × Nat}

theorem heeded (hx : Shows ws rs a x) (hy : Shows ws rs b y) : heeds (full a x).lack b = true ∨ (full a x).lack = (full b y).lack := by
  rcases hx.2.1 with ⟨_, e⟩ | ⟨e, _⟩
  · exact .inl (by show heeds (x.1.map _) b = true; rw [e]; rfl)
  by_cases m : b ∈ (full a x).lack
  · exact .inl (Bool.or_eq_true_iff.mpr (.inr (List.elem_iff.mpr m)))
  have hr : (full a x).lack ∈ left b rs := mem_left.mpr ⟨(mem_left.mp (e ▸ .head _ : x.1.map (raise a) ∈ left a rs)).1, m⟩
  rcases hy.2.1 with ⟨e', _⟩ | ⟨e', _⟩
  · rw [e'] at hr; cases hr
  · rw [e'] at hr; exact .inr (List.mem_singleton.mp hr)

/-- Step REP186's `agreed` for two faces, whatever the other fields are. -/
theorem agreed (ha : a < 7) (hb : b < 7) (ne : a ≠ b) (hx : Shows ws rs a x) (hy : Shows ws rs b y) : agree (full a x) (full b y) = true := by
  have at_ {a k : Nat} {x : Word × Nat} (hk : k < 6) : (full a x).keys.getD k 0 = key x.2 k := by
    show ((List.range 6).map _).getD k 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · show Nat.beq ((full a x).keys.getD (named a b) 0) ((full b y).keys.getD (named b a) 0) = true
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · have f := fit hb l hy.2.2 hx.2.2
      rw [show named b a = a from ite_eq_left l, show named a b = b - 1 from ite_eq_right (by omega), at_ (by omega), at_ (by omega), f]
      exact Nat.beq_refl _
    · have f := fit ha l hx.2.2 hy.2.2
      rw [show named a b = b from ite_eq_left l, show named b a = a - 1 from ite_eq_right (by omega), at_ (by omega), at_ (by omega), f]
      exact Nat.beq_refl _
  · show (Nat.beq (mark (full a x).lack) (mark (full b y).lack) || (heeds (full a x).lack b && heeds (full b y).lack a)) = true
    by_cases e : (full a x).lack = (full b y).lack
    · rw [e, Nat.beq_refl]; rfl
    · rw [(heeded hx hy).resolve_right e, (heeded hy hx).resolve_right (Ne.symm e)]; exact Bool.or_true _

theorem full_mem (hx : Shows ws rs a x) : full a x ∈ faces a := List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hx.1, rfl⟩, rfl⟩

end

/-! ## The check is right -/

theorem every_of {β : Type} {f : β → Bool} : ∀ {l : List β}, (∀ x ∈ l, f x = true) → every f l = true
  | [], _ => rfl
  | x :: l, h => by
    show (Bool.rec false (every f l) (f x) : Bool) = true
    rw [h x (.head _)]; exact every_of fun y hy => h y (.tail _ hy)

theorem mem_lookup {β : Type} {i : Nat} {w : β} : ∀ {l : List (Nat × β)}, l.lookup i = some w → (i, w) ∈ l
  | (j, v) :: l, h => by
    rw [List.lookup_cons] at h
    cases b : i == j with
    | true => rw [b] at h; cases h; rw [show i = j from of_decide_eq_true b]; exact .head _
    | false => rw [b] at h; exact .tail _ (mem_lookup h)

theorem skip {x y : Bool} (h : (!x || y) = true) (e : x = true) : y = true := by rw [e] at h; exact h

section
variable {ws rs : List Word} (N : Parts.Named 7 ws rs) (c : ∀ r ∈ rs, r.Nodup ∧ (∀ x ∈ r, x < 7) ∧ 4 ≤ r.length) (h₄ : rs.length = 4)
  {T : List Rule} {ms : List (List Bool)} (H : Obeys T ((List.range 7).map (mask rs)) fun i => rs.getD i [])
  (hs : ∀ j, (rs.getD j []).length = size ms j)
include N c h₄ H hs

/-- **A table refutes no pattern of its own**, whatever part of it is chosen already. -/
theorem never : ∀ (as : List Nat) (bag : List (List Bool)) (C : Chosen) (done : List Nat), done ++ as = List.range 7 →
    (as.map (mask rs)).Perm bag → C.masks = (done.map fun a => (a, mask rs a)).reverse →
    (∀ x ∈ C.faces, ∃ a ∈ done, ∃ y, Shows ws rs a y ∧ x = full a y) → (∀ l ∈ C.lists, l.2 = rs.getD l.1 []) → refuted T ms as bag C ≠ true
  | [], bag, C, done, hd, _, hm, _, hl, h => by
    rw [List.append_nil] at hd
    have q : C.masks.reverse.map (·.2) = (List.range 7).map (mask rs) := by
      rw [hm, List.reverse_reverse, List.map_map, hd]; rfl
    have h : C.unfit T = true := h
    unfold Chosen.unfit at h
    rw [q] at h
    have h : (!solve (edges T ((List.range 7).map (mask rs))) (((Orders.lists _ _).filter fun i => (C.lists.lookup i).isNone).map fun i =>
      (i, orders (support ((List.range 7).map (mask rs)) i))) C.lists) = true := h
    rw [solve_of H.1 H.2 _ _ fun i p e => hl _ (mem_lookup e)] at h
    cases h
  | a :: as, bag, C, done, hd, hb, hm, hf, hl, h => by
    have hd' : (done ++ [a]) ++ as = List.range 7 := by rw [List.append_assoc]; exact hd
    have a₇ : a < 7 := List.mem_range.mp (hd ▸ List.mem_append_right _ (.head _))
    have dis : ∀ b ∈ done, b < 7 ∧ a ≠ b := fun b hb => ⟨List.mem_range.mp (hd ▸ List.mem_append_left _ hb), fun e =>
      (List.nodup_append.mp (hd ▸ Absent.range_nodup 7 : (done ++ a :: as).Nodup)).2.2 b hb a (.head _) e.symm⟩
    have mb : mask rs a ∈ bag := hb.mem_iff.mp (.head _)
    have hb' : (as.map (mask rs)).Perm (bag.erase (mask rs a)) := (hb.trans (Extra.take_out mb)).cons_inv
    have hm' : (a, mask rs a) :: C.masks = ((done ++ [a]).map fun a => (a, mask rs a)).reverse := by
      rw [List.map_append, List.reverse_append, hm]; rfl
    have h : every _ bag.eraseDups = true := h
    have h := skip (of_every h (mask rs a) (List.mem_eraseDups.mpr mb)) (List.all_eq_true.mpr fun l hl' => by
      rw [mask_bit, hl l hl']; exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr (List.elem_iff.trans decide_eq_true_iff.symm)))
    have all : [0, 1, 2, 3].map (fun i => rs.getD i []) = rs := match rs, h₄ with
      | [_, _, _, _], _ => rfl
    have l : left a rs = (miss (mask rs a) [0, 1, 2, 3]).map fun i => rs.getD i [] := by
      rw [← miss_map, all, miss_mask]
    have more {y : Word × Nat} (hy : Shows ws rs a y) : ∀ x ∈ full a y :: C.faces, ∃ b ∈ done ++ [a], ∃ y, Shows ws rs b y ∧ x = full b y :=
      List.forall_mem_cons.mpr ⟨⟨a, List.mem_append_right _ (.head _), y, hy, rfl⟩, fun x hx =>
        have ⟨b, hb, y⟩ := hf x hx; ⟨b, List.mem_append_left _ hb, y⟩⟩
    have fits {y : Word × Nat} (hy : Shows ws rs a y) : every (agree (full a y)) C.faces = true := every_of fun x hx => by
      obtain ⟨b, hb, z, hz, rfl⟩ := hf x hx
      exact agreed a₇ (dis b hb).1 (dis b hb).2 hy hz
    split at h
    next e =>
      rw [e] at l
      obtain ⟨y, hy⟩ := face_of N c a₇ (l ▸ Nat.zero_le _)
      have none : (full a y).lack.isEmpty = true := by
        rcases hy.2.1 with ⟨_, e⟩ | ⟨e, _⟩
        · show (y.1.map _).isEmpty = true; rw [e]; rfl
        · rw [l] at e; cases e
      have h := skip (of_every h _ (full_mem hy)) none
      exact never as _ ⟨_, _ :: _, _⟩ _ hd' hb' hm' (more hy) hl (skip h (fits hy))
    next j e =>
      rw [e] at l
      obtain ⟨y, hy⟩ := face_of N c a₇ (l ▸ Nat.le_refl _)
      have own : (full a y).lack = rs.getD j [] := by
        rcases hy.2.1 with ⟨e, _⟩ | ⟨e, _⟩
        · rw [l] at e; cases e
        · rw [l] at e; exact (List.cons.inj e).1.symm
      have gives : C.gives ms j (full a y) = true := by
        refine Bool.and_eq_true_iff.mpr ⟨Nat.beq_eq.mpr (own ▸ hs j), Bool.and_eq_true_iff.mpr
          ⟨List.all_eq_true.mpr fun m hc => ?_, List.all_eq_true.mpr fun l hl' => ?_⟩⟩
        · rw [hm, List.mem_reverse] at hc
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
          rw [own, mask_bit]; exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr (List.elem_iff.trans decide_eq_true_iff.symm))
        · cases b : Nat.beq l.1 j with
          | false => rfl
          | true => exact Absent.same_iff.mpr ((hl l hl').trans (Nat.eq_of_beq_eq_true b ▸ own.symm))
      have h := skip (of_every h _ (full_mem hy)) gives
      exact never as _ ⟨_, _ :: _, (j, _) :: _⟩ _ hd' hb' hm' (more hy) (List.forall_mem_cons.mpr ⟨own, hl⟩) (skip h (fits hy))
    next =>
      exact never as _ ⟨_, _, _⟩ _ hd' hb' hm' (fun x hx => have ⟨b, hb, y⟩ := hf x hx; ⟨b, List.mem_append_left _ hb, y⟩) hl h

end

/-! ## Any table -/

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

theorem size_own (hy : ys.Nodup) (n : ∀ i, (rs.getD i []).Nodup) (o : ∀ i, ∀ x ∈ rs.getD i [], x ∈ ys) (j : Nat) :
    (rs.getD j []).length = size (pattern ys rs) j := by
  unfold size pattern
  rw [List.filter_map, List.length_map]
  refine (Extra.same_perm (hy.sublist List.filter_sublist) (n j) fun x => ?_).length_eq
  rw [List.mem_filter]
  exact ⟨fun h => ⟨o j x h, (mask_bit rs x j).trans (decide_eq_true h)⟩, fun h => of_decide_eq_true ((mask_bit rs x j).symm.trans h.2)⟩

/-- **A pattern that the check refuses has no table**, in any order of the fields, if the rules hold. -/
theorem refuted_sound {T : List Rule} (known : ∀ r ∈ T, r.Holds) (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7)
    (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs) : excludes T (pattern ys rs) ≠ true := fun h => by
  obtain ⟨long, h⟩ := Bool.and_eq_true_iff.mp h
  have hr (i : Nat) : (rs.getD i []).Nodup ∧ ∀ x ∈ rs.getD i [], x ∈ xs := by
    rw [List.getD_eq_getElem?_getD]
    cases e : rs[i]? with
    | none => exact ⟨.nil, nofun⟩
    | some r => exact E.clean r (List.mem_of_getElem? e)
  have hs := size_own (hy.nodup_iff.mpr hx) (fun i => (hr i).1) fun i x h => hy.mem_iff.mpr ((hr i).2 x h)
  have long : ∀ r ∈ rs, 4 ≤ r.length := fun r hr' => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'
    have := Nat.ble_eq.mp (List.all_eq_true.mp long i (List.mem_range.mpr (h₄ ▸ hi)))
    rwa [← hs i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
  obtain ⟨zs, P, _, vs, N⟩ := Parts.named_of E.surplus hx E.empty E.distinct fun r hr =>
    ⟨(E.clean r hr).1, (E.clean r hr).2, long r hr, E.absent r hr (ne r hr)⟩
  have nz := P.nodup_iff.mpr hx
  have inj : ∀ x ∈ xs, ∀ y ∈ xs, pos x zs = pos y zs → x = y := fun x hx y hy => Absent.pos_inj (P.mem_iff.mpr hx) (P.mem_iff.mpr hy)
  have names : zs.map (pos · zs) = List.range 7 := by
    have e := (List.map_congr_left fun x _ => (Nat.zero_add _).symm).trans (Absent.pos_list nz)
    rw [e, P.length_eq, h₇, List.range_eq_range']
  have get (i : Nat) : (rs.map (List.map (pos · zs))).getD i [] = (rs.getD i []).map (pos · zs) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases rs[i]? <;> rfl
  -- the pattern doesn't depend on the names
  have same : (List.range 7).map (mask (rs.map (List.map (pos · zs)))) = pattern zs rs := by
    rw [← names, List.map_map]
    refine List.map_congr_left fun x hx' => ?_
    show (rs.map _).map _ = rs.map _
    rw [List.map_map]
    exact List.map_congr_left fun r hr => decide_eq_decide.mpr
      ⟨fun h => by obtain ⟨y, hy, e⟩ := List.mem_map.mp h; exact inj y ((E.clean r hr).2 y hy) x (P.mem_iff.mp hx') e ▸ hy, List.mem_map_of_mem⟩
  rw [h₇] at N
  refine never N (fun r hr => ?_) ((List.length_map _).trans h₄) (T := T) (ms := pattern ys rs) ?_ (fun j => ?_) (List.range 7) _ _ [] rfl ?_ rfl (List.forall_mem_nil _) (List.forall_mem_nil _) h
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    refine ⟨List.pairwise_map.mpr ((E.clean r hr').1.imp_of_mem fun ha hb n e => n (inj _ ((E.clean r hr').2 _ ha) _ ((E.clean r hr').2 _ hb) e)),
      fun x hx => ?_, by rw [List.length_map]; exact long r hr'⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h₇ ▸ P.length_eq ▸ Single.pos_lt (P.mem_iff.mpr ((E.clean r hr').2 y hy))
  · rw [same, funext get]
    exact own_orders known E hx h₇ h₄ ne P
  · rw [get, List.length_map]; exact hs j
  · rw [same]; exact (P.trans hy.symm).map _

end

end Cleap.Tests.REP197
