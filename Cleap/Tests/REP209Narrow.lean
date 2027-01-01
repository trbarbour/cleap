import Cleap.Tests.REP120Kinds
import Cleap.Tests.REP197Check

/-!
# Cleap.Tests.REP209Narrow: which tight faces a pattern of four absent lists allows (step REP209)

doc/TASK-LEAN-AFTER-1635.md (#1702), "REP209"; results in doc/reports/REPORT-REP209.md. A field that all four lists have gives a tight face: one of
six tables (step REP74). Three such fields give an arrangement of step REP120. Which ones are possible depends on the other faces.

* **`allows`**: step REP197's search through all names of the fields and all tables for the faces that agree in pairs. But in the end it asks whether `ok`
  holds for the tight faces that were chosen. So it goes through every allowed arrangement.
* **`narrowed`**: if it says yes, `ok` holds for the tight faces of each table with this pattern. The fields have any names.
* **`has_kind`**: the same with the arrangements of step REP120. This is the premise of the bounds of step REP198.
-/

namespace Cleap.Tests.REP209

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Orders
open Cleap.Trace.Obs.FieldsEnv.Rest (left mem_left)
open Rest.Lists (mask pattern miss miss_map miss_mask Extras)
open Open.Several.Bare (every of_every)
open Absent (Word pos)
open Seven (raise lower)
open REP150 (S₆ good₆)
open REP152 (Is none₆)
open REP186 (Face Shows agree faces face_of)
open REP197 (Chosen size full every_of mem_lookup skip agreed full_mem size_own)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The check -/

/-- The tight faces among these: the field and the table of each. -/
def tights (l : List Face) : List (Nat × Nat) := l.filterMap fun x => bif x.lack.isEmpty then some (x.at_, x.table) else none

/-- One way to give the field of `bag` that is in the lists `m` the name `a`: with each face that agrees with those before, `go` has to hold. -/
noncomputable def branch (ms : List (List Bool)) (a : Nat) (bag : List (List Bool)) (C : Chosen) (go : List (List Bool) → Chosen → Bool) (m : List Bool) :
    Bool :=
  !C.takes a m || match miss m [0, 1, 2, 3] with
    | [] => every (fun x => !x.lack.isEmpty || (!every (agree x) C.faces ||
        go (bag.erase m) ⟨(a, m) :: C.masks, x :: C.faces, C.lists⟩)) (faces a)
    | [j] => every (fun x => !C.gives ms j x || (!every (agree x) C.faces ||
        go (bag.erase m) ⟨(a, m) :: C.masks, x :: C.faces, (j, x.lack) :: C.lists⟩)) (faces a)
    | _ => go (bag.erase m) ⟨(a, m) :: C.masks, C.faces, C.lists⟩

/-- **Does `ok` hold for the tight faces** of every way to give the fields `bag` the names `as`, with faces that agree and orders that fit? -/
noncomputable def narrow (T : List Rule) (ok : List (Nat × Nat) → Bool) (ms : List (List Bool)) : List Nat → List (List Bool) → Chosen → Bool
  | [], _, C => ok (tights C.faces) || C.unfit T
  | a :: as, bag, C => every (branch ms a bag C (narrow T ok ms as)) bag.eraseDups

/-- **The check of a pattern**: each list has four fields or more, and `ok` holds for each way. -/
noncomputable def allows (T : List Rule) (ok : List (Nat × Nat) → Bool) (ms : List (List Bool)) : Bool :=
  ((List.range 4).all fun j => Nat.ble 4 (size ms j)) && narrow T ok ms (List.range 7) ms ⟨[], [], []⟩

/-! ## The check is right -/

theorem mem_tights {x : Nat × Nat} {l : List Face} (h : x ∈ tights l) : ∃ f ∈ l, (f.at_, f.table) = x := by
  obtain ⟨f, hf, e⟩ := List.mem_filterMap.mp h
  refine ⟨f, hf, ?_⟩
  cases c : f.lack.isEmpty with
  | true => rw [c] at e; exact Option.some.inj e
  | false => rw [c] at e; cases e

section
variable {ws rs : List Word} (N : Parts.Named 7 ws rs) (c : ∀ r ∈ rs, r.Nodup ∧ (∀ x ∈ r, x < 7) ∧ 4 ≤ r.length) (h₄ : rs.length = 4)
  {T : List Rule} {ok : List (Nat × Nat) → Bool} {ms : List (List Bool)} (H : Obeys T ((List.range 7).map (mask rs)) fun i => rs.getD i [])
  (hs : ∀ j, (rs.getD j []).length = size ms j)
include N c h₄ H hs

/-- **If the check says yes, `ok` holds for the tight faces of the table**, whatever part of it is chosen already. -/
theorem some_way : ∀ (as : List Nat) (bag : List (List Bool)) (C : Chosen) (done : List Nat), done ++ as = List.range 7 →
    (as.map (mask rs)).Perm bag → C.masks = (done.map fun a => (a, mask rs a)).reverse →
    (∀ x ∈ C.faces, ∃ a ∈ done, ∃ y, Shows ws rs a y ∧ x = full a y) → (∀ l ∈ C.lists, l.2 = rs.getD l.1 []) → narrow T ok ms as bag C = true →
    ∃ l, ok l = true ∧ ∀ x ∈ l, Is ws x.1 x.2 ∧ x.1 < 7
  | [], bag, C, done, hd, _, hm, hf, hl, h => by
    have h : (ok (tights C.faces) || C.unfit T) = true := h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · refine ⟨_, h, fun x hx => ?_⟩
      obtain ⟨f, m, rfl⟩ := mem_tights hx
      obtain ⟨a, ha, y, hy, rfl⟩ := hf f m
      exact ⟨hy.2.2, List.mem_range.mp (hd ▸ List.mem_append_left _ ha)⟩
    rw [List.append_nil] at hd
    have q : C.masks.reverse.map (·.2) = (List.range 7).map (mask rs) := by
      rw [hm, List.reverse_reverse, List.map_map, hd]; rfl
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
      exact some_way as _ ⟨_, _ :: _, _⟩ _ hd' hb' hm' (more hy) hl (skip h (fits hy))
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
      exact some_way as _ ⟨_, _ :: _, (j, _) :: _⟩ _ hd' hb' hm' (more hy) (List.forall_mem_cons.mpr ⟨own, hl⟩) (skip h (fits hy))
    next =>
      exact some_way as _ ⟨_, _, _⟩ _ hd' hb' hm' (fun x hx => have ⟨b, hb, y⟩ := hf x hx; ⟨b, List.mem_append_left _ hb, y⟩) hl h

end

/-! ## Any table -/

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- Step REP126's `named_of`, and the table with the names is this one. -/
theorem own_names {gone : List (List α)} (S : Rest.Surplus ws xs gone) (hx : xs.Nodup) (ho : [] ∈ ws) (hd : ws.Nodup)
    (lists : ∀ g ∈ gone, g.Nodup ∧ (∀ x ∈ g, x ∈ xs) ∧ 4 ≤ g.length ∧ g ∉ ws) :
    ∃ ys : List α, ys.Perm xs ∧ Runs ws ys ∧ Parts.Named xs.length (ws.map (List.map (pos · ys))) (gone.map (List.map (pos · ys))) := by
  have long : ∀ r ∈ gone, r.Nodup ∧ 4 ≤ r.length := fun r hr => ⟨(lists r hr).1, (lists r hr).2.2.1⟩
  have L := S.line hx ho long
  have p := arrange_perm ws xs
  have R := L.runs hx fun _ h => h
  generalize arrange ws xs = ys at p R
  have hy := p.nodup_iff.mpr hx
  have hf : ∀ x ∈ xs, ∀ y ∈ xs, pos x ys = pos y ys → x = y := fun x hx y hy =>
    Absent.pos_inj (p.mem_iff.mpr hx) (p.mem_iff.mpr hy)
  have e : ys.map (fun x => pos x ys) = List.range xs.length := by
    have h := Absent.pos_list (s := 0) hy
    rw [p.length_eq] at h
    exact (List.map_congr_left fun _ _ => (Nat.zero_add _).symm).trans (h.trans List.range_eq_range'.symm)
  have T := S.map hx (fun r hr => (lists r hr).2.1) hf
  have T := Lacks.of_surplus T (nodup_map hx hf) (List.mem_map.mpr ⟨[], ho, rfl⟩)
    (List.pairwise_map.mpr (hd.imp_of_mem fun ha hb ne e => ne (Rest.names_inj hf (S.over _ ha) (S.over _ hb) e)))
    (fun g hg => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
      intro h
      obtain ⟨v, hv, e⟩ := List.mem_map.mp h
      exact (lists r hr).2.2.2 (Rest.names_inj hf (S.over _ hv) (lists r hr).2.1 e ▸ hv))
  refine ⟨ys, p, R, T.congr fun x => ?_, fun v hv => ?_⟩
  · rw [← e, (p.map _).mem_iff]
  · have len : ys.length = xs.length := p.length_eq
    have at_ {i : Nat} (hi : i < ys.length) : pos ys[i] ys = i := by
      have := congrArg (·[i]?) e
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        List.getElem?_range (len ▸ hi : i < xs.length)] at this
      exact Option.some.inj this
    have pair {i j : Nat} (h : i < j) (hj : j < xs.length) : [ys[i], ys[j]] ∈ ws :=
      List.pairwise_iff_getElem.mp R i j _ _ h
    rcases Parts.mem_sure.mp hv with rfl | ⟨a, b, h₁, h₂, rfl⟩ | ⟨a, b, c, h₁, h₂, h₃, rfl⟩
    · exact List.mem_map.mpr ⟨[], ho, rfl⟩
    · exact List.mem_map.mpr ⟨_, pair h₁ h₂, by rw [List.map_cons, List.map_cons, at_, at_]; rfl⟩
    · exact List.mem_map.mpr ⟨_, S.line_three hx ho long (pair h₁ (Nat.lt_trans h₂ h₃)) (pair h₂ h₃), by
        rw [List.map_cons, List.map_cons, List.map_cons, at_, at_, at_]; rfl⟩


/-- **What the check says about a table** with this pattern, in any order of the fields, if the rules hold: its fields get names `g` along the
pairs, and `ok` holds for some of its faces. Each of these is a field with a table of step REP152, and the table has all its tails. -/
theorem narrowed {T : List Rule} {ok : List (Nat × Nat) → Bool} (known : ∀ r ∈ T, r.Holds) (E : Extras ws xs rs) (hx : xs.Nodup)
    (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs) (h : allows T ok (pattern ys rs) = true) :
    ∃ g : Nat → α, (∀ x ≤ 6, ∀ y ≤ 6, g x = g y → x = y) ∧ (∀ a b, a < b → b < 7 → [g a, g b] ∈ ws) ∧
      ∃ l, ok l = true ∧ ∀ x ∈ l, ∀ w ∈ S₆.words, x.2.testBit (S₆.code w) = true → (w.map (raise x.1)).map g ∈ ws := by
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
  obtain ⟨zs, P, R, N⟩ := own_names E.surplus hx E.empty E.distinct fun r hr =>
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
  have W := some_way N (fun r hr => ?_) ((List.length_map _).trans h₄) (T := T) (ms := pattern ys rs) ?_ (fun j => ?_) (List.range 7) _ _ [] rfl ?_ rfl (List.forall_mem_nil _) (List.forall_mem_nil _) h
  · obtain ⟨l, hl, his⟩ := W
    have seven : zs.length = 7 := P.length_eq.trans h₇
    obtain ⟨d, _⟩ : ∃ d, d ∈ zs := ⟨zs[0]'(by omega), List.getElem_mem _⟩
    have at_ {i : Nat} (hi : i < zs.length) : zs.getD i d = zs[i] := (List.getElem_eq_getD (h := hi) d).symm
    refine ⟨(zs.getD · d), fun x hx y hy e => ?_, fun a b h h' => ?_, l, hl, fun x hx w hw b => ?_⟩
    · have e := (at_ (i := x) (by omega)).symm.trans (e.trans (at_ (i := y) (by omega)))
      exact nz.getElem_inj.mp e
    · show [zs.getD a d, zs.getD b d] ∈ ws
      rw [at_ (i := a) (by omega), at_ (i := b) (by omega)]
      exact List.pairwise_iff_getElem.mp R a b _ _ h
    · obtain ⟨hI, lt⟩ := his x hx
      have o : ∀ y ∈ w, y < 6 := fun y hy => List.mem_range.mp ((good₆.only w hw).2.1 y hy)
      obtain ⟨v, hv, e⟩ := List.mem_map.mp ((Seven.mem_face lt o).mp ((hI w hw).mpr b))
      have back : (w.map (raise x.1)).map (zs.getD · d) = v := by
        rw [← e, List.map_map]
        refine (List.map_congr_left fun y hy => ?_).trans (List.map_id' v)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (P.mem_iff.mpr (E.surplus.over v hv y hy))
        show zs.getD (pos zs[i] zs) d = zs[i]
        rw [pos_get nz hi, at_ hi]
      exact back ▸ hv
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    refine ⟨List.pairwise_map.mpr ((E.clean r hr').1.imp_of_mem fun ha hb n e => n (inj _ ((E.clean r hr').2 _ ha) _ ((E.clean r hr').2 _ hb) e)),
      fun x hx => ?_, by rw [List.length_map]; exact long r hr'⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h₇ ▸ P.length_eq ▸ Single.pos_lt (P.mem_iff.mpr ((E.clean r hr').2 y hy))
  · rw [same, funext get]
    exact own_orders known E hx h₇ h₄ ne P
  · rw [get, List.length_map]; exact hs j
  · rw [same]; exact (P.trans hy.symm).map _

/-! ## The arrangements of step REP120 -/

/-- The tables of an arrangement, in the order in which the check finds them. -/
def numbered (k : Absent.Kind) : List (Nat × Nat) := (k.map fun b => (b.1, none₆.getD b.2 0)).reverse

/-- Whether these are the same faces. -/
def sameFaces : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | x :: l, y :: l' => Nat.beq x.1 y.1 && (Nat.beq x.2 y.2 && sameFaces l l')
  | _, _ => false

theorem sameFaces_eq : ∀ {l l' : List (Nat × Nat)}, sameFaces l l' = true → l = l'
  | [], [], _ => rfl
  | x :: l, y :: l', h => by
    obtain ⟨h₁, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₂, h⟩ := Bool.and_eq_true_iff.mp h
    rw [sameFaces_eq h, show x = y from Prod.ext (Nat.eq_of_beq_eq_true h₁) (Nat.eq_of_beq_eq_true h₂)]

/-- Whether the tails of each face in step REP120's form are those of its number. -/
def readable (k : Absent.Kind) : Bool := k.all fun b => Nat.blt b.1 7 && (REP120.face b.1 b.2).all fun w => (fun v =>
  (v.all (Nat.blt · 6) && decide v.Nodup) && (Absent.same (v.map (raise b.1)) w && (none₆.getD b.2 0).testBit (S₆.code v))) (w.map (lower b.1))

/-- **Each table with this pattern has one of these arrangements**, if the check finds no other. -/
theorem has_kind {T : List Rule} {K : List Absent.Kind} (known : ∀ r ∈ T, r.Holds) (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7)
    (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs) (hk : K.all readable = true)
    (h : allows T (fun l => K.any fun k => sameFaces l (numbered k)) (pattern ys rs) = true) :
    ∃ g : Nat → α, (∀ x ≤ 6, ∀ y ≤ 6, g x = g y → x = y) ∧ (∀ a b, a < b → b < 7 → [g a, g b] ∈ ws) ∧
      ∃ k ∈ K, ∀ b ∈ k, ∀ w ∈ REP120.face b.1 b.2, w.map g ∈ ws := by
  obtain ⟨g, inj, line, l, hl, all⟩ := narrowed known E hx h₇ h₄ ne hy h
  obtain ⟨k, mk, e⟩ := List.any_eq_true.mp hl
  refine ⟨g, inj, line, k, mk, fun b hb w hw => ?_⟩
  have m : (b.1, none₆.getD b.2 0) ∈ l := sameFaces_eq e ▸ List.mem_reverse.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩)
  have s := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hk k mk) b hb)).2 w hw
  obtain ⟨s₁, s₂⟩ := Bool.and_eq_true_iff.mp s
  obtain ⟨o, n⟩ := Bool.and_eq_true_iff.mp s₁
  obtain ⟨e', t⟩ := Bool.and_eq_true_iff.mp s₂
  rw [← Absent.same_iff.mp e']
  exact all _ m _ (Open.word_of good₆ (by decide) (of_decide_eq_true n) fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp o x hx))) t

end

end Cleap.Tests.REP209
