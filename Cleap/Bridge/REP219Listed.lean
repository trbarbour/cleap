import Cleap.Bridge.REP191Pair
import Cleap.Bridge.REP194Shared

/-!
# Cleap.Bridge.REP219Listed: all tables that lack two given lists (step REP219)

doc/TASK-LEAN-AFTER-1702.md (#1763), "REP219"; results in doc/reports/REPORT-REP219.md. Step REP194's search refutes pairs of absent lists.
Here it goes on for a pair that isn't refuted, until each case ends in one of some given tables.

* **`ends`**, **`ends_sound`**: if the search ends, each table that lacks `p` and the only list of lesson `i` has all words of one of the
  given tables. It may use the first `k` lessons, which hold for all tables.
* **`Lacks.same`**: a table that has all words of another one for the same absent lists is the same table.
* `Lacks.part`: without a field `x`, the table lacks just the lists that don't have `x`.
* **`tight`**, **`tight_sound`**: the same search for a table that lacks nothing, from some words that it has.
-/

namespace Cleap.Trace.Obs.FieldsEnv

section
variable {α : Type} [DecidableEq α] {ws ws' gone : List (List α)} {xs : List α}

/-- **Tables for the same absent lists don't contain each other**, unless they are the same. -/
theorem Lacks.same (S : Lacks ws gone xs) (S' : Lacks ws' gone xs) (h : ∀ v ∈ ws, v ∈ ws') : ∀ v, v ∈ ws' ↔ v ∈ ws := by
  refine fun v => ⟨fun hv => Decidable.byContradiction fun no => ?_, h v⟩
  cases v with
  | nil => exact no S.empty
  | cons m u =>
    obtain ⟨hm, hu⟩ := List.nodup_cons.mp (S'.nodup _ hv)
    have o := S'.over _ hv
    have e : without m (m :: u) = u := by rw [without_same, without_self hm]
    have hs : ∀ x ∈ u, x ∈ xs ∧ x ≠ m := fun x hx => ⟨o x (.tail _ hx), fun c => hm (c ▸ hx)⟩
    have q := (S.quota m (o m (.head _)) u hu hs).trans (S'.quota m (o m (.head _)) u hu hs).symm
    have := length_le_of_nodup (l := (m :: u) :: ws.filter fun v => decide (without m v = u)) (xs := ws'.filter fun v => decide (without m v = u))
      (List.nodup_cons.mpr ⟨fun c => no (List.mem_filter.mp c).1, S.distinct.sublist List.filter_sublist⟩) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_filter.mpr ⟨hv, decide_eq_true e⟩
        · exact List.mem_filter.mpr ⟨h x (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le this (Nat.le_of_eq q.symm))

/-- **Without a field the table lacks just the lists that don't have it.** -/
theorem Lacks.part (S : Lacks ws gone xs) (x : α) :
    Lacks (keep (without x xs) ws) (keep (without x xs) gone) (without x xs) := by
  have sub {y : α} (h : y ∈ without x xs) : y ∈ xs := (mem_without.mp h).1
  have F := S.within (ys := without x xs) fun _ => sub
  refine { F with absent := fun g hg => F.absent g (mem_keep.mp hg).1, quota := fun m hm u hu hs => (F.quota m hm u hu hs).trans ?_ }
  refine congrArg (1 + ·) ?_
  unfold serving keep
  rw [List.filter_filter]
  refine congrArg _ (List.filter_congr fun v hv => ?_)
  by_cases e : without m v = u
  · rw [decide_eq_true e, Bool.true_and, eq_comm, List.all_eq_true]
    refine fun y hy => decide_eq_true ?_
    by_cases c : y = m
    · exact c ▸ hm
    · exact (hs y (e ▸ mem_without.mpr ⟨hy, c⟩)).1
  · rw [decide_eq_false e, Bool.false_and]

end

namespace Open.Shared.Listed

open Absent (Word)
open Reuse (Setup lor_bit land_bit land_zero code_inj code_lt)
open Several (forced forced_eq)


local macro "when% " b:term:max t:term:max e:term:max : term => `(Bool.rec (motive := fun _ => _) $e $t $b)

/-- What is at a place in a list, or `0`. -/
noncomputable def nth (l : List Nat) : Nat → Nat := List.rec (fun _ => 0) (fun x _ next n => Nat.rec x (fun n _ => next n) n) l

theorem nth_in : ∀ {l : List Nat} {n : Nat}, n < l.length → nth l n ∈ l
  | _ :: _, 0, _ => .head _
  | _ :: _, _ + 1, h => .tail _ (nth_in (Nat.lt_of_succ_lt_succ h))

/-- From here on a number of a certificate means a table and not a lesson. -/
def tables : Nat := 4192256

variable (C : Course) (ts : List Nat) (k : Nat)

/-- The bits of a lesson or of a table. -/
noncomputable def known (n : Nat) : Nat := when% (Nat.blt n tables) (C.known n) (Nat.shiftLeft (nth ts (Nat.sub n tables)) C.Z.size)

/-- May it be used? A lesson has to be one of the first `k`, and a table has none of the absent lists. -/
noncomputable def ok (i n : Nat) : Bool := when% (Nat.blt n tables) (Nat.blt (Nat.div n 12) k && C.ok i n)
  (Nat.blt (Nat.sub n tables) ts.length && Nat.beq (Nat.land (Nat.shiftLeft (nth ts (Nat.sub n tables)) C.Z.size) (C.shut i)) 0)

/-- **Whether each case of lesson `i` ends in one of the tables.** -/
noncomputable def ends (i : Nat) (cs : List Nat) : Bool :=
  walk (forced C.rows) (forced C.stop) (fun i => forced (ok C ts k i)) (forced (known C ts)) cs
    (C.begin_ (forced C.mask_ (code C.Z C.p)) (forced C.change i) i .nil)

variable {C ts k} (G : C.Z.Good) (hl : C.Z.xs.length ≤ C.Z.long) (at_ : ∀ n < C.Z.size, C.Z.words[n]? = some (C.word n))

include G hl at_

/-- **A word whose own bit a state has is in the table**, if it isn't an absent list. -/
theorem has_word (A : C.Right) {i q : Nat} (hp : C.p.Nodup) (op : ∀ x ∈ C.p, x ∈ C.Z.xs) {ws : List Word}
    (S : Lacks ws [C.p, C.word q] C.Z.xs) {f s r : Nat} (h : Fits C.Z ws (C.room (C.change i)) f s r) {v : Word} (mt : v ∈ C.Z.words)
    (fb : f.testBit (C.Z.size + C.Z.code v) = true) (ns : ¬ (C.shut i).testBit (C.Z.size + C.Z.code v) = true) : v ∈ ws := by
  obtain ⟨H, _, sub, hb⟩ := h
  have mp := word_of G hl hp op
  have room_ : C.room (C.change i) (C.Z.size + C.Z.code v) = 1 := by
    unfold Course.room
    rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right _ _))]
    have a : ¬ (mask C.Z C.p).testBit (C.Z.size + C.Z.code v) = true := fun h => ns <| lor_bit.mpr <| .inl <| bit_iff.mpr <| by
      rw [(own_bit G mp mt fun m hm => ask_of G hl hp op hm).mp h, code_eq]; rfl
    have b : ¬ (C.change i).testBit (C.Z.size + C.Z.code v) = true := fun h => by
      unfold Course.change at h
      cases e : C.lone i with
      | false =>
        rw [e] at h
        exact absurd (of_decide_eq_true (ones_bit.symm.trans (land_bit.mp h).2)) (Nat.not_lt_of_le (Nat.le_add_right _ _))
      | true =>
        rw [e] at h
        obtain ⟨q', e'⟩ := Course.lone_iff e
        obtain ⟨x, hx, h⟩ := (Course.served_bit A).mp h
        have mx := Course.word_in at_ (Course.in_lists hx)
        rw [e'] at hx
        refine ns (lor_bit.mpr (.inr ?_))
        rw [e, forced_eq, e']
        refine bit_iff.mpr ?_
        show _ = C.Z.size + q'
        rw [← Course.code_at_ G at_ (n := q') (Course.in_lists (e' ▸ List.mem_singleton_self q')), ← List.mem_singleton.mp hx,
          (own_bit G mx mt fun m hm => ask_of G hl (G.only _ mx).1 (G.only _ mx).2.1 hm).mp h]
    rw [ite_eq_right a, ite_eq_right b]
  have big : C.Z.size + C.Z.code v < C.Z.size + C.Z.size := Nat.add_lt_add_left (code_lt G mt) _
  have := (hb _ big).1.mp fb
  rw [room_] at this
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos this
  obtain ⟨hx, h⟩ := List.mem_filter.mp hx
  have wx := sub x hx
  rwa [← (own_bit G (Pairs.in_words G S hl wx) mt fun m hm => ask_of G hl (S.nodup x wx) (S.over x wx) hm).mp h]

/-- **A lesson may be used** in the search of a later one. -/
theorem use_told (T : C.Turns) (A : C.Right) (hp : C.p.Nodup) (op : ∀ x ∈ C.p, x ∈ C.Z.xs) {i q : Nat}
    (hq : q ∈ C.lists i) {ws : List Word} (S : Lacks ws [C.p, C.word q] C.Z.xs) {n f s r : Nat} (old : C.Told (Nat.div n 12)) (hok : C.ok i n = true)
    (hf : Nat.land f (C.known n) = C.known n) : ¬ Fits C.Z ws (C.room (C.change i)) f s r := by
  intro fits
  have mq := Course.word_in at_ (Course.in_lists hq)
  obtain ⟨nq, oq, _⟩ := G.only _ mq
  unfold Course.ok at hok
  obtain ⟨_, hok⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨apart, all⟩ := Bool.and_eq_true_iff.mp hok
  rw [forced_eq, forced_eq] at apart
  rw [forced_eq] at all
  have mem := of_every (by rwa [forced_eq] at all) hq
  rw [A.sets] at mem
  unfold together at mem
  obtain ⟨_, mem, e⟩ := union_bit.mp mem
  rw [bit_iff, A.image _ (A.undo (Nat.mod n 12) (Nat.mod_lt _ (by decide))) _ (Course.in_lists hq)] at e
  rw [← e] at mem
  obtain ⟨ws', S', mb, back⟩ := T (Nat.mod n 12) (Nat.mod_lt _ (by decide)) _ nq oq ws S
  refine old _ mem ws' ?_ fun w hw' => ?_
  · rw [code_eq, word_code G at_ mb]; exact S'
  · have mw := Course.word_in at_ (Course.in_words hw')
    obtain ⟨mt, back⟩ := back _ mw
    refine back ?_
    have kb : (C.known n).testBit (C.Z.size + C.Z.code (C.turn (Nat.mod n 12) (C.word w))) = true :=
      union_bit.mpr ⟨w, by rw [forced_eq]; exact hw', bit_iff.mpr (by
        rw [A.image (Nat.mod n 12) (Nat.mod_lt _ (by decide)) _ (Course.in_words hw'), code_eq]; rfl)⟩
    have fb : f.testBit (C.Z.size + C.Z.code (C.turn (Nat.mod n 12) (C.word w))) = true := by
      rw [← hf] at kb; exact (land_bit.mp kb).1
    exact has_word G hl at_ A hp op S fits mt fb (land_zero.mp apart _ kb)

/-- **Each table is one of the given ones.** It lacks `p` and the list `q` of lesson `i`, which has no words. The words of a given table are
its bits. -/
theorem ends_sound (T : C.Turns) (A : C.Right) (hp : C.p.Nodup) (op : ∀ x ∈ C.p, x ∈ C.Z.xs) (e₀ : C.word 0 = []) {i q : Nat}
    (old : ∀ j < k, C.Told j) (hq : q ∈ C.lists i) (hw : C.words i = []) {cs : List Nat} (h : ends C ts k i cs = true) {ws : List Word}
    (S : Lacks ws [C.p, C.word q] C.Z.xs) : ∃ t ∈ ts, ∀ n < C.Z.size, t.testBit n = true → C.word n ∈ ws := by
  refine Decidable.byContradiction fun none => ?_
  have mp := word_of G hl hp op
  have F := Course.fair G hl at_ A hq hp op S
  refine walk_sound G hl S F at_ (fun n => forced_eq.trans (A.rows n)) (i := i) forced_eq (fun n f s r hok hf => ?_) h ?_
  · rw [forced_eq] at hok hf
    unfold ok at hok
    unfold known at hf
    cases c : Nat.blt n tables with
    | true =>
      rw [c] at hok hf
      obtain ⟨lt, hok⟩ := Bool.and_eq_true_iff.mp hok
      exact use_told G hl at_ T A hp op hq S (old _ (Nat.blt_eq.mp lt)) hok hf
    | false =>
      rw [c] at hok
      replace hf : Nat.land f (Nat.shiftLeft (nth ts (Nat.sub n tables)) C.Z.size) = Nat.shiftLeft (nth ts (Nat.sub n tables)) C.Z.size := by
        rw [c] at hf; exact hf
      obtain ⟨lt, apart⟩ := Bool.and_eq_true_iff.mp hok
      refine fun fits => none ⟨_, nth_in (Nat.blt_eq.mp lt), fun c' hk hb => ?_⟩
      have kb : (Nat.shiftLeft (nth ts (Nat.sub n tables)) C.Z.size).testBit (C.Z.size + C.Z.code (C.word c')) = true := by
        rw [Course.code_at_ G at_ hk]
        show (nth ts (Nat.sub n tables) <<< C.Z.size).testBit _ = true
        rw [Nat.testBit_shiftLeft, decide_eq_true (Nat.le_add_right _ _), Bool.true_and, Nat.add_sub_cancel_left]
        exact hb
      refine has_word G hl at_ A hp op S fits (Course.word_in at_ hk) ?_ (land_zero.mp apart _ kb)
      rw [← hf] at kb
      exact (land_bit.mp kb).1
  · rw [forced_eq, forced_eq, code_eq, A.mask_ _ (code_lt G mp), word_code G at_ mp]
    unfold Course.begin_
    have pos : 0 < C.Z.size := Nat.lt_of_le_of_lt (Nat.zero_le _) (Course.in_lists hq)
    have e : (0 :: forced C.words i).map (forced C.mask_) = [C.word 0].map (mask C.Z) := by
      rw [forced_eq, hw]
      show [forced C.mask_ 0] = _
      rw [forced_eq, A.mask_ 0 pos]
      rfl
    rw [e]
    exact load_sound G hl S F (fun v hv => by rw [List.mem_singleton.mp hv, e₀]; exact S.empty) Course.empty_fits

end Open.Shared.Listed

/-! ## Tables that lack nothing -/

namespace Open.Shared.Tight

open Absent (Word)
open Reuse (Setup)
open Several (forced forced_eq)


variable {Z : Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) {word : Nat → Word} (at_ : ∀ n < Z.size, Z.words[n]? = some (word n))

/-- **Whether no table that lacks nothing has the words with these numbers.** -/
noncomputable def tight (Z : Setup) (mask_ : Nat → Nat) (rows : Nat → List Nat) (vs cs : List Nat) : Bool :=
  walk (forced rows) (fun _ => 0) (fun _ _ => false) (fun _ => 0) cs
    (load (vs.map (forced mask_)) 0 (ones (Nat.add Z.size Z.size)) (ones (Nat.add Z.size Z.size)) 0 .nil)

include G hl at_ in
theorem tight_sound {mask_ : Nat → Nat} {rows : Nat → List Nat} (hm : ∀ n < Z.size, mask_ n = mask Z (word n)) (hr : ∀ n, rows n = row Z word n)
    {vs cs : List Nat} (h : tight Z mask_ rows vs cs = true) {ws : List Word} (S : Lacks ws [] Z.xs) (hv : ∀ n ∈ vs, n < Z.size ∧ word n ∈ ws) :
    False := by
  have F : Fair Z ws (fun _ => 1) 0 := by
    have q {m : Nat} {u : Word} (hd : m :: u ∈ Z.words) : serving m u ws = 1 := by
      obtain ⟨n, o, _⟩ := G.only _ hd
      obtain ⟨hmu, hu⟩ := List.nodup_cons.mp n
      exact S.quota m (o m (.head _)) u hu fun x hx => ⟨o x (.tail _ hx), fun e => hmu (e ▸ hx)⟩
    exact ⟨fun _ _ hd => Nat.le_of_eq (q hd), fun _ _ hd _ => q hd, fun _ _ => rfl, fun _ => (by decide : 1 ≤ 3)⟩
  refine walk_sound G hl S F at_ (fun n => forced_eq.trans (hr n)) (i := 0) rfl (fun _ _ _ _ h => (Bool.false_ne_true h).elim) h ?_
  have e : vs.map (forced mask_) = (vs.map word).map (mask Z) := by
    rw [List.map_map]
    exact List.map_congr_left fun n hn => by rw [forced_eq]; exact hm n (hv n hn).1
  rw [e]
  refine load_sound G hl S F (fun v h => ?_) ⟨[], List.nodup_nil, List.forall_mem_nil _, fun b hb => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
    exact (hv n hn).2
  · have all : (ones (Nat.add Z.size Z.size)).testBit b = true := ones_bit.trans (decide_eq_true hb)
    rw [Nat.zero_testBit, all]
    show (false = true ↔ 1 ≤ 0) ∧ (true = true ↔ 1 ≤ 0 + 1) ∧ (true = true ↔ 1 ≤ 0 + 2)
    decide

end Open.Shared.Tight

end Cleap.Trace.Obs.FieldsEnv
