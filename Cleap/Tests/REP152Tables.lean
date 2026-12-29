import Cleap.Bridge.REP152Faces
import Cleap.Tests.REP127Single
import Cleap.Tests.REP128Six
import Cleap.Tests.REP152Four
import Cleap.Tests.REP94Four

/-!
# Cleap.Tests.REP152Tables: all six-field tables that lack one long list at most (step REP152)

doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP152.md. Steps REP121, REP127 and REP128 say which list of four fields
or more a table for six fields can lack if it lacks no other: 38 lists. Here are the tables themselves.

* `known`: 26 of the lists, with all 55 tables that lack one. The other 12 are these read backwards (`known_all`).
* `one`, `others`, `none₆`: the 55 tables, the 26 that they are read backwards, and the 6 that lack no list (step REP94).
* **`one_of`**, **`tight_of`**: a table that lacks one long list, or none, is one of these, word by word.
-/

namespace Cleap.Tests.REP152

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Reuse Open.Learn Seven
open Absent (Word)
open REP150 (S₆ good₆)
open REP74 (tails six_tight)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## All tables for six fields that lack one list at most -/

/-- The lists of the certificates, with their tables. -/
def known : List (Word × List Nat) := [
  ([3, 2, 1, 0], t3210), ([4, 3, 2, 1], t4321), ([0, 1, 4, 3, 5], t01435), ([0, 2, 1, 3, 4], t02134),
  ([0, 2, 4, 5, 3], t02453), ([3, 2, 5, 0, 1], t32501), ([3, 4, 0, 1, 2], t34012), ([3, 4, 5, 0, 1], t34501),
  ([4, 3, 2, 1, 0], t43210), ([0, 1, 2, 3, 4, 5], t012345), ([0, 1, 2, 5, 3, 4], t012534), ([1, 0, 2, 3, 5, 4], t102354),
  ([1, 0, 3, 2, 5, 4], t103254), ([1, 0, 5, 2, 3, 4], t105234), ([1, 2, 5, 0, 3, 4], t125034), ([2, 0, 4, 1, 5, 3], t204153),
  ([2, 1, 0, 5, 4, 3], t210543), ([3, 0, 4, 1, 5, 2], t304152), ([3, 2, 4, 1, 5, 0], t324150), ([3, 2, 5, 4, 1, 0], t325410),
  ([4, 5, 2, 3, 0, 1], t452301), ([4, 5, 3, 2, 0, 1], t453201), ([5, 1, 3, 2, 4, 0], t513240), ([5, 2, 4, 1, 3, 0], t524130),
  ([5, 3, 4, 1, 2, 0], t534120), ([5, 4, 3, 2, 1, 0], t543210)]

theorem known_only : ∀ k ∈ known, Only k.1 k.2 := by
  simp only [known, List.forall_mem_cons]
  exact ⟨of3210, of4321, of01435, of02134, of02453, of32501, of34012, of34501, of43210, of012345, of012534, of102354, of103254,
    of105234, of125034, of204153, of210543, of304152, of324150, of325410, of452301, of453201, of513240, of524130, of534120,
    of543210, nofun⟩

/-- The other lists are these backwards, by steps REP121, REP127 and REP128. -/
theorem known_all : ((REP121.possible ++ (REP127.five ++ REP128.six)).all fun q => known.any fun k =>
    Absent.same q k.1 || Absent.same (Single.back q) k.1) = true := by decide +kernel

/-- The numbers of the words backwards. -/
def backward : List Nat := S₆.words.map fun w => S₆.code (Single.back w)

/-- The bits of `n` at some places, as a number. In this form the kernel is quick. -/
noncomputable def pick (n : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun i _ s => Nat.add (Nat.mul 2 s) (Nat.land (Nat.shiftRight n i) 1)) l

theorem pick_bit {n : Nat} : ∀ {l : List Nat} {i : Nat}, (pick n l).testBit i = match l[i]? with
    | some x => n.testBit x
    | none => false
  | [], i => by rw [show pick n [] = 0 from rfl, Nat.zero_testBit]; rfl
  | x :: l, i => by
    have e : Nat.land (Nat.shiftRight n x) 1 = (n >>> x) % 2 := Nat.and_one_is_mod _
    have h : pick n (x :: l) = 2 * pick n l + (n >>> x) % 2 := congrArg (2 * pick n l + ·) e
    have hx : n.testBit x = decide ((n >>> x) % 2 = 1) := by
      rw [← Nat.testBit_zero, Nat.testBit_shiftRight]; rfl
    cases i with
    | zero =>
      show _ = n.testBit x
      rw [h, hx, Nat.testBit_zero, Nat.mul_add_mod, Nat.mod_mod]
    | succ i =>
      show _ = match l[i]? with | some x => n.testBit x | none => false
      rw [h, Nat.testBit_succ, show (2 * pick n l + (n >>> x) % 2) / 2 = pick n l by omega]
      exact pick_bit

/-- The table backwards. -/
noncomputable def flip (n : Nat) : Nat := pick n backward

/-- The tables for one absent list. -/
def one : List Nat := known.flatMap (·.2)

/-- The bits of a table of step REP74. -/
def packed (t : Absent.Tree Word) : Nat := (tails t).foldr (fun w s => Open.bit (S₆.code w) ||| s) 0

/-- The tight tables of step REP62. -/
def none₆ : List Nat := REP74.six.map packed

/-- The other tables: those backwards that aren't there yet. -/
noncomputable def others : List Nat := (one.map flip).filter fun n => !one.contains n

/-- **All tables**, first the tight ones. `true`: a list is absent. -/
noncomputable def nodes : List (Bool × Nat) := none₆.map (false, ·) ++ (one ++ others).map (true, ·)

/-- Each is a whole table: there is no room for another word. -/
theorem known_whole : (known.all fun k => apart S₆.xs [k.1] && k.2.all (whole S₆ 11 [k.1])) = true := by decide +kernel

theorem none_whole : none₆.all (whole S₆ 11 []) = true := by decide +kernel

/-- **A table for six fields that is tight or lacks one list is one of these.** -/
theorem one_of {ws : List Word} {q : Word} (R : Single.Ranked ws q) (hq : q.Nodup) (oq : ∀ x ∈ q, x ∈ List.range 6)
    (h₄ : 4 ≤ q.length) : ∃ n ∈ one ++ others, ∀ w ∈ S₆.words, w ∈ ws ↔ n.testBit (S₆.code w) = true := by
  have here {ws : List Word} {k : Word × List Nat} (hk : k ∈ known) (R : Single.Ranked ws k.1) :
      ∃ n ∈ one, ∀ w ∈ S₆.words, w ∈ ws ↔ n.testBit (S₆.code w) = true := by
    obtain ⟨n, hn, hs⟩ := known_only k hk ws R
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp known_whole k hk)
    exact ⟨n, List.mem_flatMap.mpr ⟨k, hk, hn⟩, fun w hw => whole_sound good₆ R.table (by decide) a (List.all_eq_true.mp b n hn) hs hw⟩
  have le := length_le_of_nodup hq oq
  have mq : q ∈ REP121.possible ++ (REP127.five ++ REP128.six) := by
    rw [List.length_range] at le
    have : q.length = 4 ∨ q.length = 5 ∨ q.length = 6 := by omega
    rcases this with l | l | l
    · exact List.mem_append_left _ (REP121.ranked_four R hq oq l)
    · exact List.mem_append_right _ (List.mem_append_left _ (REP127.ranked_five R hq oq l))
    · exact List.mem_append_right _ (List.mem_append_right _ (REP128.ranked_six R hq oq l))
  obtain ⟨k, hk, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp known_all q mq)
  rcases Bool.or_eq_true_iff.mp e with e | e
  · obtain ⟨n, hn, h⟩ := here hk (Absent.same_iff.mp e ▸ R)
    exact ⟨n, List.mem_append_left _ hn, h⟩
  · obtain ⟨n, hn, h⟩ := here hk (Absent.same_iff.mp e ▸ R.mirror)
    have hf : ∀ w ∈ S₆.words, w ∈ ws ↔ (flip n).testBit (S₆.code w) = true := fun w hw => by
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hw
      have c := code_at good₆ (List.getElem?_eq_some_iff.mpr ⟨hi, e⟩)
      have g := good₆.only w hw
      have hb : Single.back w ∈ S₆.words := good₆.all _ (REP128.back_nodup g.1) (REP128.back_over g.2.1)
        (by rw [show (Single.back w).length = w.length by unfold Single.back; rw [List.length_map, List.length_reverse]]; exact g.2.2)
      have b : (flip n).testBit (S₆.code w) = n.testBit (S₆.code (Single.back w)) := by
        show (pick _ _).testBit _ = _
        rw [pick_bit, c, show backward[i]? = some (S₆.code (Single.back w)) by
          unfold backward; rw [List.getElem?_map, List.getElem?_eq_getElem hi, e]; rfl]
      rw [b, ← h _ hb]
      have back_back {v : Word} (hv : ∀ x ∈ v, x ∈ List.range 6) : Single.back (Single.back v) = v := by
        unfold Single.back
        rw [← List.map_reverse, List.reverse_reverse, List.map_map]
        refine (List.map_congr_left fun x hx => ?_).trans (List.map_id' v)
        have := List.mem_range.mp (hv x hx)
        show Single.turn (Single.turn x) = x
        unfold Single.turn
        rw [ite_eq_left this, ite_eq_left (by omega)]; omega
      constructor
      · exact fun m => List.mem_map.mpr ⟨w, m, rfl⟩
      · intro m
        obtain ⟨v, hv, e⟩ := List.mem_map.mp m
        have := congrArg Single.back e
        rw [back_back (R.table.over v hv), back_back g.2.1] at this
        exact this ▸ hv
    by_cases c : flip n ∈ one
    · exact ⟨_, List.mem_append_left _ c, hf⟩
    · refine ⟨_, List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨n, hn, rfl⟩, ?_⟩), hf⟩
      cases d : one.contains (flip n) with
      | false => rfl
      | true => exact (c (List.contains_iff_mem.mp d)).elim

theorem nth_in {β : Type} {d : β} : ∀ {l : List β} {b : Nat}, b < l.length → Absent.nth d l b ∈ l
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: _, _ + 1, h => List.mem_cons_of_mem _ (nth_in (Nat.lt_of_succ_lt_succ h))

theorem tight_of {ws : List Word} (T : Tight ws (List.range 6)) (R : Runs ws (List.range 6)) (S : Lacks ws [] (List.range 6)) :
    ∃ n ∈ none₆, ∀ w ∈ S₆.words, w ∈ ws ↔ n.testBit (S₆.code w) = true := by
  obtain ⟨b, hb, hw⟩ := REP94.complete ws T R
  have mt := nth_in (d := .leaf []) hb
  have mn : packed (Absent.nth (.leaf []) REP74.six b) ∈ none₆ := List.mem_map.mpr ⟨_, mt, rfl⟩
  refine ⟨_, mn, fun w hw' => whole_sound good₆ S (by decide) (by decide) (List.all_eq_true.mp none_whole _ mn) (fun v hv hc => ?_) hw'⟩
  have bits {k : Nat} : ∀ {l : List Word}, (l.foldr (fun w s => Open.bit (S₆.code w) ||| s) 0).testBit k = true →
      ∃ w ∈ l, S₆.code w = k := by
    intro l
    induction l with
    | nil => intro h; rw [show (List.foldr (fun w s => Open.bit (S₆.code w) ||| s) 0 [] : Nat) = 0 from rfl, Nat.zero_testBit] at h; cases h
    | cons w l ih =>
      intro h
      rcases lor_bit.mp h with h | h
      · exact ⟨w, List.mem_cons_self, (Open.bit_iff.mp h).symm⟩
      · obtain ⟨v, hv, e⟩ := ih h
        exact ⟨v, List.mem_cons_of_mem _ hv, e⟩
  obtain ⟨u, hu, e⟩ := bits hc
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
  exact code_inj good₆ (Pairs.in_words good₆ S (by decide) (hw i)) hv e ▸ hw i

end Cleap.Tests.REP152
