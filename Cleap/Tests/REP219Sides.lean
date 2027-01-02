import Cleap.Tests.REP150Six
import Cleap.Tests.REP194Five
import Cleap.Tests.REP219Lessons
import Cleap.Tests.REP219Tables

/-!
# Cleap.Tests.REP219Sides: all tables of a face with two absent lists (step REP219)

doc/TASK-LEAN-AFTER-1702.md (#1763), "REP219"; results in doc/reports/REPORT-REP219.md. A table for the fields `0` to `5` lacks just
`0, 1, 2` and a list `q` of the fields `0` to `4`.

* **`listed`**: for four such `q`, all tables. There are ten.
* **`side`**: for each `q` the table is one of the 40 in `forty`. Step REP194 says which `q` there are. The others of these come from the
  four by reading backwards and by exchanging fields 3 and 4.
* `Shows n ws`: the number `n` has the bits of the words of `ws`.
-/

namespace Cleap.Tests.REP219

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Reuse Open Open.Shared
open Absent (Word)
open REP150 (S₆ good₆ lacksAll lacksAll_iff words)
open REP194 (course turn undo wordOf words_at imageOf images_right numbers unpack lacks_turn undo_turn turn_clean)

attribute [-instance] Fin.instLinearOrderPackage

set_option Elab.async false
set_option maxRecDepth 1000000

/-! ## Ten tables for four lists -/

def listOf (k : Nat) : Word := (sides.getD k ([], [])).1
def tabs (k : Nat) : List Nat := (sides.getD k ([], [])).2

theorem end0 : Listed.ends (course data sets) (tabs 0) 1967 1967 (numbers (unpack e0)) = true := by decide +kernel
theorem end1 : Listed.ends (course data sets) (tabs 1) 1967 1968 (numbers (unpack e1)) = true := by decide +kernel
theorem end2 : Listed.ends (course data sets) (tabs 2) 1967 1969 (numbers (unpack e2)) = true := by decide +kernel
theorem end3 : Listed.ends (course data sets) (tabs 3) 1967 1970 (numbers (unpack e3)) = true := by decide +kernel

/-- The last four lessons are about these lists and have no words. -/
theorem roots_right : ((List.range 4).all fun k => ((course data sets).words (1967 + k)).isEmpty &&
    ((course data sets).lists (1967 + k)).any fun q => Absent.same (wordOf q) (listOf k)) = true := by decide +kernel

theorem tabs_good : ((List.range 4).all fun k => (tabs k).all fun n => lacksAll n 6 [[0, 1, 2], listOf k]) = true := by decide +kernel

/-- **All tables** for the four lists. -/
theorem listed {k : Nat} (hk : k < 4) {ws : List Word} (S : Lacks ws [[0, 1, 2], listOf k] (List.range 6)) :
    ∃ n ∈ tabs k, ∀ v, v ∈ ws ↔ v ∈ words n := by
  obtain ⟨r₁, r₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp roots_right k (List.mem_range.mpr hk))
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp r₂
  have e := Absent.same_iff.mp e
  have go {i : Nat} {cs : List Nat} (hi : 1967 + k = i) (h : Listed.ends (course data sets) (tabs k) 1967 i cs = true) :
      ∃ t ∈ tabs k, ∀ n < 1957, t.testBit n = true → wordOf n ∈ ws :=
    Listed.ends_sound (C := course data sets) good₆ (show S₆.xs.length ≤ S₆.long by decide) words_at REP194.turns (REP194.right_ sets_)
      (show ([0, 1, 2] : Word).Nodup by decide) (show ∀ x ∈ ([0, 1, 2] : Word), x ∈ S₆.xs by decide) rfl
      all_told (hi ▸ hq) (hi ▸ List.isEmpty_iff.mp r₁) h (show Lacks ws [[0, 1, 2], wordOf q] (List.range 6) from e.symm ▸ S)
  have : ∃ t ∈ tabs k, ∀ n < 1957, t.testBit n = true → wordOf n ∈ ws := by
    match k, hk with
    | 0, _ => exact go rfl end0
    | 1, _ => exact go rfl end1
    | 2, _ => exact go rfl end2
    | 3, _ => exact go rfl end3
  obtain ⟨t, ht, h⟩ := this
  refine ⟨t, ht, (lacksAll_iff (List.all_eq_true.mp (List.all_eq_true.mp tabs_good k (List.mem_range.mpr hk)) t ht)).same S fun v hv => ?_⟩
  obtain ⟨mv, hv⟩ := List.mem_filter.mp hv
  have := h _ (code_lt good₆ mv) hv
  rwa [word_code good₆ words_at mv] at this

/-! ## Forty tables -/

/-- The number has the bits of these words. -/
def Shows (n : Nat) (ws : List Word) : Prop := ∀ v ∈ S₆.words, n.testBit (S₆.code v) = true ↔ v ∈ ws

/-- The numbers of the words of a table. -/
noncomputable def codes (n : Nat) : List Nat := (List.range 1957).filter n.testBit

/-- Whether a number shows the table `n` under the names `f`. -/
noncomputable def image (n : Nat) (f : Nat → Nat) (m : Nat) : Bool := Nat.beq m (together ((codes n).map f))

/-- Whether all numbers of an entry are right. -/
noncomputable def right (e : Face) : Bool := (fun n => (fun f => Nat.blt e.names 12 && Absent.same e.list (turn e.names (listOf e.side)) &&
  image n f e.table && image n (fun c => imageOf 5 (f c)) e.n₅ && image n (fun c => imageOf 4 (f c)) e.n₄ &&
  image n (fun c => imageOf 3 (f c)) e.n₃ && image n (fun c => imageOf 1 (f c)) e.n₁) (imageOf e.names)) ((tabs e.side).getD e.place 0)

theorem forty_right : (forty.all right) = true := by decide +kernel

/-- Each of the ten tables is there under each of the four names. -/
theorem forty_all : ((List.range 4).all fun k => (List.range (tabs k).length).all fun i => [0, 2, 6, 8].all fun t =>
    forty.any fun e => Nat.beq e.side k && Nat.beq e.place i && Nat.beq e.names t) = true := by decide +kernel

theorem counted : forty.length = 40 ∧ sides.map (fun s => (s.1, s.2.length)) = [([0, 1, 2, 3, 4], 4), ([1, 2, 0, 3, 4], 2),
    ([2, 0, 1, 3, 4], 2), ([2, 1, 0, 3, 4], 2)] := by decide

theorem image_code {t n : Nat} (ht : t < 12) (hn : n < 1957) : imageOf t n = S₆.code (turn t (wordOf n)) :=
  (Nat.eq_of_beq_eq_true (images_right t ht n hn)).trans code_eq

theorem word_mem {n : Nat} (hn : n < 1957) : wordOf n ∈ S₆.words := List.mem_of_getElem? (words_at n hn)

theorem turn_mem {t : Nat} (ht : t < 12) {v : Word} (hv : v ∈ S₆.words) : turn t v ∈ S₆.words :=
  have c := turn_clean ht (good₆.only v hv).1 (good₆.only v hv).2.1
  word_of good₆ (by decide) c.1 c.2

theorem image_shows {n m : Nat} {ws : List Word} (hw : ∀ v, v ∈ ws ↔ v ∈ words n) {f : Nat → Nat} {F : Word → Word}
    (hf : ∀ c < 1957, f c = S₆.code (F (wordOf c))) (hF : ∀ v ∈ S₆.words, F v ∈ S₆.words) (h : image n f m = true) : Shows m (ws.map F) := by
  intro v hv
  rw [Nat.eq_of_beq_eq_true h]
  unfold together
  refine union_bit.trans ⟨fun ⟨x, hx, e⟩ => ?_, fun h => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hc, hb⟩ := List.mem_filter.mp hc
    have hc := List.mem_range.mp hc
    rw [bit_iff, hf c hc] at e
    have mc := word_mem hc
    refine List.mem_map.mpr ⟨_, (hw _).mpr (List.mem_filter.mpr ⟨mc, ?_⟩), (code_inj good₆ hv (hF _ mc) e).symm⟩
    rw [Learn.code_at good₆ (words_at c hc)]
    exact hb
  · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp h
    obtain ⟨mw, hb⟩ := List.mem_filter.mp ((hw w).mp hw')
    have lt := code_lt good₆ mw
    have e : wordOf (S₆.code w) = w := word_code good₆ words_at mw
    exact ⟨f (S₆.code w), List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr lt, hb⟩), by rw [bit_iff, hf _ lt, e]⟩

/-- The lists of the fields 0 to 4 that step REP194 leaves, from the four. -/
theorem sixteen : (S₆.words.all fun q => !(Nat.beq q.length 5 && q.all (Nat.blt · 5)) || !Two.placed [0, 1, 2] q ||
    (List.range 4).any fun k => [0, 2, 6, 8].any fun t => Absent.same q (turn t (listOf k))) = true := by decide +kernel

/-- **The table of a face is one of the 40.** -/
theorem side {ws : List Word} {q : Word} (S : Lacks ws [[0, 1, 2], q] (List.range 6)) (hq : q.Perm (List.range 5)) :
    ∃ e ∈ forty, e.list = q ∧ Shows e.table ws ∧ Shows e.n₅ (ws.map (turn 5)) ∧ Shows e.n₄ (ws.map (turn 4)) ∧
      Shows e.n₃ (ws.map (turn 3)) ∧ Shows e.n₁ (ws.map (turn 1)) := by
  have hn : q.Nodup := hq.nodup_iff.mpr (by decide)
  have o5 : ∀ x ∈ q, x < 5 := fun x hx => List.mem_range.mp (hq.mem_iff.mp hx)
  have o6 : ∀ x ∈ q, x ∈ List.range 6 := fun x hx => List.mem_range.mpr (Nat.lt_succ_of_lt (o5 x hx))
  have pl := REP194.where_ S (by decide) (by decide) (by decide) hn (by decide) o6 rfl hq.length_eq
  have h := List.all_eq_true.mp sixteen q (word_of good₆ (by decide) hn o6)
  rw [pl, (by rw [hq.length_eq]; rfl : Nat.beq q.length 5 = true), List.all_eq_true.mpr fun x hx => Nat.blt_eq.mpr (o5 x hx)] at h
  obtain ⟨k, hk, h⟩ := List.any_eq_true.mp h
  obtain ⟨t, ht, h⟩ := List.any_eq_true.mp h
  have hk := List.mem_range.mp hk
  obtain rfl := Absent.same_iff.mp h
  obtain ⟨lt, ut⟩ := (by decide : ∀ t ∈ [0, 2, 6, 8], t < 12 ∧ undo t = t) t ht
  have twice (w : Word) : turn t (turn t w) = w := by have := undo_turn lt w; rwa [ut] at this
  have S' := lacks_turn lt S
  rw [twice] at S'
  obtain ⟨n, hn', hw⟩ := listed hk S'
  obtain ⟨i, hi, en⟩ := List.mem_iff_getElem.mp hn'
  have a := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp forty_all k (List.mem_range.mpr hk)) i (List.mem_range.mpr hi)) t ht
  obtain ⟨e, he, a⟩ := List.any_eq_true.mp a
  obtain ⟨a, a₃⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨a₁, a₂⟩ := Bool.and_eq_true_iff.mp a
  have r := List.all_eq_true.mp forty_right e he
  unfold right at r
  rw [Nat.eq_of_beq_eq_true a₁, Nat.eq_of_beq_eq_true a₂, Nat.eq_of_beq_eq_true a₃, ← List.getElem_eq_getD (h := hi), en] at r
  obtain ⟨r, r₁⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨r, r₃⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨r, r₄⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨r, r₅⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨r, r₀⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨_, rl⟩ := Bool.and_eq_true_iff.mp r
  have back : (ws.map (turn t)).map (turn t) = ws := by
    rw [List.map_map]
    exact (List.map_congr_left fun w _ => twice w).trans (List.map_id' ws)
  have more {s m : Nat} (hs : s < 12) (h : image n (fun c => imageOf s (imageOf t c)) m = true) : Shows m (ws.map (turn s)) := by
    have := image_shows hw (F := fun w => turn s (turn t w)) (fun c hc => ?_) (fun v hv => turn_mem hs (turn_mem lt hv)) h
    · have e : (ws.map (turn t)).map (fun w => turn s (turn t w)) = ws.map (turn s) := by
        rw [List.map_map]
        exact List.map_congr_left fun w _ => congrArg (turn s) (twice w)
      rwa [e] at this
    · have mt := turn_mem lt (word_mem hc)
      rw [image_code lt hc, image_code hs (code_lt good₆ mt), word_code good₆ words_at mt]
  exact ⟨e, he, Absent.same_iff.mp rl, back ▸ image_shows hw (fun c hc => image_code lt hc) (fun v hv => turn_mem lt hv) r₀,
    more (by decide) r₅, more (by decide) r₄, more (by decide) r₃, more (by decide) r₁⟩

end Cleap.Tests.REP219
