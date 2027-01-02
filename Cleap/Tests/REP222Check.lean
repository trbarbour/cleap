import Cleap.Bridge.REP222Many
import Cleap.Tests.REP208Check

/-!
# Cleap.Tests.REP222Check: known faces, orders, and a field that several lists lack (step REP222)

doc/TASK-LEAN-AFTER-1702.md (#1763), "REP222"; results in doc/reports/REPORT-REP222.md. Step REP208's check asks about the table without a
field that exactly two lists lack. This one asks about any field without a face, also one that three or all four lists lack.

* **`Lesson`**: what is known of the table without a field: the words without some other fields, and its lists, each known or in any
  order. **`Lesson.Holds`**: there is no such table. `Lesson.ends`: the check of step REP222's search.
* **`excludes`**: there is no way to name the fields, with faces that agree, orders that fit the rules, and without a lesson that applies.
* **`excludes_sound`**: then no table has this pattern, if the rules and the lessons hold.
-/

namespace Cleap.Tests.REP222

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Orders
open Cleap.Trace.Obs.FieldsEnv.Rest (left mem_left)
open Rest.Lists (mask pattern miss miss_map miss_mask Extras)
open Open Open.Sets.Many
open Absent (Word pos)
open Seven (raise lower face)
open REP150 (S₆ good₆)
open REP152 (named)
open REP186 (rest_face rest_left)
open REP192 (wordOf words_at)
open REP197 (Chosen size size_own)
open REP202 (sorted front_perm arranged facesFirst lookup_map)
open REP208 (Side chosen numbers clean clean_iff Own given_sound unfit_sound refuted)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Lessons -/

/-- **What is known of a table for six fields.** `given` has pairs: a field, and which words without it are in the table. -/
structure Lesson where
  given : List (Nat × Nat)
  sides : List Side

/-- The numbers of the known words. -/
def Lesson.words (l : Lesson) : List Nat := l.given.flatMap fun g => chosen g.2 0 (numbers.getD g.1 [])

/-- **There is no such table.** -/
def Lesson.Holds (l : Lesson) : Prop := (∀ s ∈ l.sides, s.word.Nodup ∧ ∀ x ∈ s.word, x < 6) ∧
  ∀ (ws gone : List Word), Each gone (l.sides.map Side.lists) → Lacks ws gone (List.range 6) → (∀ n ∈ l.words, wordOf n ∈ ws) → False

/-- **Whether a plan shows that a lesson holds.** -/
noncomputable def Lesson.ends (l : Lesson) (t : Plan) : Bool :=
  (l.sides.all fun s => clean s.word && s.lists.all clean) &&
    (l.words.all (Nat.blt · 1957) && refutes S₆ wordOf (l.sides.map Side.lists) l.words t)

theorem Lesson.ends_sound {l : Lesson} {t : Plan} (h : l.ends t = true) : l.Holds := by
  obtain ⟨c, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨small, h⟩ := Bool.and_eq_true_iff.mp h
  have c := fun s hs => Bool.and_eq_true_iff.mp (List.all_eq_true.mp c s hs)
  refine ⟨fun s hs => clean_iff (c s hs).1, fun ws gone each S hn =>
    refutes_sound good₆ (by decide) words_at (fun P hP p hp => ?_) h each S fun n hm => ⟨Nat.blt_eq.mp (List.all_eq_true.mp small n hm), hn n hm⟩⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hP
  have h := clean_iff (List.all_eq_true.mp (c s hs).2 p hp)
  exact ⟨h.1, fun x hx => List.mem_range.mpr (h.2 x hx)⟩

/-! ## The check -/

/-- Can the lists `js` be these ones, without the field `b`, in some order? -/
def match_ (C : Chosen) (b : Nat) : List Side → List Nat → Bool
  | [], js => js.isEmpty
  | s :: ss, js => js.any fun j => s.fits C b j && match_ C b ss (js.erase j)

/-- Is this lesson about the table without `b`, whose lists are `js`? -/
def Lesson.applies (l : Lesson) (C : Chosen) (b : Nat) (js : List Nat) : Bool :=
  (l.given.all fun g => C.faces.any fun x => Nat.beq x.at_ (raise b g.1) && Nat.beq (x.keys.getD (named x.at_ b) 0) g.2) && match_ C b l.sides js

/-- **Does one of the lessons apply?** -/
def hopeless (ls : List Lesson) (C : Chosen) : Bool := (List.range 7).any fun b =>
  (fun js => ls.any fun l => l.applies C b js) (miss ((C.masks.lookup b).getD []) [0, 1, 2, 3])

/-- A lesson applies, or no orders fit the rules. -/
def stop (T : List Rule) (ls : List Lesson) (C : Chosen) : Bool := hopeless ls C || (sorted C).unfit T

/-- **The check of a pattern**: each list has four fields or more, and there is no way. -/
noncomputable def excludes (T : List Rule) (ls : List Lesson) (ms : List (List Bool)) : Bool :=
  ((List.range 4).all fun j => Nat.ble 4 (size ms j)) && refuted (stop T ls) ms (facesFirst ms) (List.range 7) ⟨[], [], []⟩

/-! ## The check is right -/

section
variable {vs rs : List Word} {C : Chosen} (O : Own vs rs C)
include O

/-- If the lists can be these ones, some order of them is. -/
theorem match_sound {b : Nat} (hb : b < 7) : ∀ {ss : List Side} {js : List Nat}, (∀ s ∈ ss, s.word.Nodup ∧ ∀ x ∈ s.word, x < 6) →
    (∀ j ∈ js, ((rs.getD j []).Nodup ∧ ∀ x ∈ rs.getD j [], x < 7) ∧ b ∉ rs.getD j []) → match_ C b ss js = true →
    ∃ ks : List Nat, js.Perm ks ∧ Each (ks.map fun j => (rs.getD j []).map (lower b)) (ss.map Side.lists)
  | [], js, _, _, h => ⟨[], List.isEmpty_iff.mp h ▸ .nil, trivial⟩
  | s :: ss, js, hs, hj, h => by
    obtain ⟨j, mj, h⟩ := List.any_eq_true.mp h
    obtain ⟨f, h⟩ := Bool.and_eq_true_iff.mp h
    have p := Extra.take_out mj
    obtain ⟨ks, q, e⟩ := match_sound hb (fun s m => hs s (.tail _ m)) (fun k m => hj k (p.mem_iff.mpr (.tail _ m))) h
    exact ⟨j :: ks, p.trans (.cons _ q), REP208.Side.fits_sound O (hs s (.head _)) hb (hj j mj).1 (hj j mj).2 f, e⟩

variable (N : Parts.Named 7 vs rs) (c : ∀ r ∈ rs, r.Nodup ∧ (∀ x ∈ r, x < 7) ∧ 4 ≤ r.length) (h₄ : rs.length = 4)
include N c h₄

/-- **No lesson that holds applies to a table.** -/
theorem hopeless_sound {ls : List Lesson} (hl : ∀ l ∈ ls, l.Holds) : hopeless ls C ≠ true := fun h => by
  obtain ⟨b, hb, h⟩ := List.any_eq_true.mp h
  have hb := List.mem_range.mp hb
  obtain ⟨done, e, all⟩ := O.masks
  rw [e, lookup_map (mask rs) ((all b).mpr hb)] at h
  have all : [0, 1, 2, 3].map (fun i => rs.getD i []) = rs := match rs, h₄ with
    | [_, _, _, _], _ => rfl
  have l : left b rs = (miss (mask rs b) [0, 1, 2, 3]).map fun i => rs.getD i [] := by
    rw [← miss_map, all, miss_mask]
  have P := N.part (n := 6) (fun g hg x hx => Nat.le_of_lt_succ ((c g hg).2.1 x hx)) (Nat.le_of_lt_succ hb)
  rw [rest_face fun v hv x hx => N.lt hv x hx, rest_left, l, List.map_map] at P
  have h : (ls.any fun l => l.applies C b (miss (mask rs b) [0, 1, 2, 3])) = true := h
  obtain ⟨t, ht, h⟩ := List.any_eq_true.mp h
  obtain ⟨clean, holds⟩ := hl t ht
  obtain ⟨g, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ks, q, each⟩ := match_sound O hb clean (fun j hj => by
    have ⟨m, no⟩ := mem_left.mp (l ▸ List.mem_map_of_mem hj : rs.getD j [] ∈ left b rs)
    exact ⟨⟨(c _ m).1, (c _ m).2.1⟩, no⟩) h
  have T : Lacks (face b vs) ((miss (mask rs b) [0, 1, 2, 3]).map fun j => (rs.getD j []).map (lower b)) (List.range 6) := P.table
  refine holds _ _ each (T.perm (q.map _)) fun n hn => ?_
  obtain ⟨x, hx, hn⟩ := List.mem_flatMap.mp hn
  exact given_sound O hb (List.all_eq_true.mp g x hx) n hn

end

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys : List α}

/-- **A pattern that the check refuses has no table**, in any order of the fields, if the rules and the lessons hold. Step REP208's proof. -/
theorem excludes_sound {T : List Rule} (known : ∀ r ∈ T, r.Holds) {ls : List Lesson} (taught : ∀ l ∈ ls, l.Holds) (E : Extras ws xs rs)
    (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ []) (hy : ys.Perm xs) :
    excludes T ls (pattern ys rs) ≠ true := fun h => by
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
  have clean : ∀ r ∈ rs.map (List.map (pos · zs)), r.Nodup ∧ (∀ x ∈ r, x < 7) ∧ 4 ≤ r.length := fun r hr => by
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    refine ⟨nodup_map (E.clean r hr').1 fun x hx y hy => inj x ((E.clean r hr').2 x hx) y ((E.clean r hr').2 y hy),
      fun x hx => ?_, by rw [List.length_map]; exact long r hr'⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h₇ ▸ P.length_eq ▸ Single.pos_lt (P.mem_iff.mpr ((E.clean r hr').2 y hy))
  have four := (List.length_map (as := rs) (List.map (pos · zs))).trans h₄
  obtain ⟨as, q, e, up⟩ := arranged (mask (rs.map (List.map (pos · zs)))) (l := facesFirst (pattern ys rs)) (by decide : (List.range 7).Pairwise (· < ·))
    (((front_perm _ _).trans (front_perm _ _)).trans (by rw [same]; exact (hy.trans P.symm).map _))
  refine REP208.never N clean four (fun C O => ?_) (ms := pattern ys rs) (fun j => ?_) as _ _ _ [] up q e q rfl
    (List.forall_mem_nil _) (List.forall_mem_nil _) h
  · intro h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact hopeless_sound O N clean four taught h
    · refine unfit_sound O (T := T) ?_ h
      rw [same, funext get]
      exact own_orders known E hx h₇ h₄ ne P
  · rw [get, List.length_map]; exact hs j

end

end Cleap.Tests.REP222
