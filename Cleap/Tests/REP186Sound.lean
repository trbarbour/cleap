import Cleap.Tests.REP186Check

/-!
# Cleap.Tests.REP186Sound: why the checks of step REP186 are enough

doc/trace/REP186.md; results in doc/reports/REPORT-REP186.md.

* **`face_of`**: without a field that one of the lists lacks at most, the table is one of `tables`, with that list.
* `heeded`, `agreed`: the faces of one table agree. `tried_sound`: so `tried` finds a lesson for them.
* **`dead`**: then a table has all known words of a lesson, but the search of the lesson says that no table has them.
-/

namespace Cleap.Tests.REP186

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Reuse Open Open.Several Open.Learn Bij Seven
open Open.Several.Bare (marks marks_sound plain plain_iff one every of_one of_every both)
open Absent (Word)
open REP150 (S₆ good₆)
open REP151B (S₇ good₇)
open REP152 (none₆ flip key named Is fit each_of known_only known_whole known_all pick_bit tight_of)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The face -/

theorem close_eq {a x : Nat} : Parts.close 6 a x = lower a x := by
  unfold Parts.close lower
  repeat' split
  all_goals omega

variable {ws rs : List Word} {a : Nat}

theorem rest_face (over : ∀ v ∈ ws, ∀ x ∈ v, x < 7) : Parts.rest 6 a ws = face a ws := by
  unfold Parts.rest face keep
  rw [show (List.map (Parts.close 6 a)) = List.map (lower a) from funext fun v => List.map_congr_left fun x _ => close_eq]
  refine congrArg _ (List.filter_congr fun v hv => ?_)
  rw [Bool.eq_iff_iff, Parts.avoids, List.all_eq_true]
  exact ⟨fun h x hx => decide_eq_true (mem_without.mpr ⟨List.mem_range.mpr (over v hv x hx), fun e => h (e ▸ hx)⟩),
    fun h ha => (mem_without.mp (of_decide_eq_true (h a ha))).2 rfl⟩

theorem rest_left : Parts.rest 6 a rs = (left a rs).map (List.map (lower a)) := by
  unfold Parts.rest Rest.left
  rw [show (List.map (Parts.close 6 a)) = List.map (lower a) from funext fun v => List.map_congr_left fun x _ => close_eq]
  refine congrArg _ (List.filter_congr fun v _ => ?_)
  rw [Bool.eq_iff_iff, Parts.avoids, Bool.not_eq_true', decide_eq_false_iff_not]

/-- Without absent lists the table is tight. -/
theorem tight_none {xs : List Nat} (h : Lacks ws [] xs) (hn : xs.Nodup) (h₂ : 2 ≤ xs.length) : Tight ws xs := by
  have serve {m : Nat} (hm : m ∈ xs) {u : Word} (hu : u.Nodup) (hs : ∀ x ∈ u, x ∈ xs ∧ x ≠ m) : serving m u ws = 1 :=
    h.quota m hm u hu hs
  have of {m : Nat} {v : Word} (hv : v ∈ ws) : (without m v).Nodup ∧ ∀ x ∈ without m v, x ∈ xs ∧ x ≠ m :=
    ⟨without_nodup (h.nodup v hv), fun x hx => ⟨h.over v hv x (mem_without.mp hx).1, (mem_without.mp hx).2⟩⟩
  refine (tight_iff_none hn h₂).mpr ⟨⟨h.nodup, h.over, fun m hm => ?_⟩, h.empty⟩
  rw [List.map_nil, List.nil_append]
  refine Extra.same_perm (Extra.targets_nodup hn m) (List.pairwise_map.mpr (h.distinct.imp_of_mem fun {v w} hv hw ne e => ?_)) fun u => ?_
  · have := serve hm (of hv).1 (of (m := m) hv).2
    unfold serving at this
    have mv : v ∈ ws.filter fun w => decide (without m w = without m v) := List.mem_filter.mpr ⟨hv, decide_eq_true rfl⟩
    have mw : w ∈ ws.filter fun w => decide (without m w = without m v) := List.mem_filter.mpr ⟨hw, decide_eq_true e.symm⟩
    match l : ws.filter fun w => decide (without m w = without m v), this with
    | [x], _ =>
      rw [l] at mv mw
      exact ne ((List.mem_singleton.mp mv).trans (List.mem_singleton.mp mw).symm)
  · rw [Extra.mem_targets, List.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact of hv
    · rintro ⟨hu, hs⟩
      have := serve hm hu hs
      obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (l := ws.filter fun w => decide (without m w = u))
        (by show 0 < serving m u ws; omega)
      exact ⟨v, (List.mem_filter.mp hv).1, of_decide_eq_true (List.mem_filter.mp hv).2⟩

/-- **A table that lacks one long list is one of `tables`, with this list.** Step REP152's `one_of` says so of the table alone. -/
theorem known_of {q : Word} (R : Single.Ranked ws q) (hq : q.Nodup) (oq : ∀ x ∈ q, x ∈ List.range 6) (h₄ : 4 ≤ q.length) :
    ∃ n, (q, n) ∈ forth ++ turned ∧ ∀ w ∈ S₆.words, w ∈ ws ↔ n.testBit (S₆.code w) = true := by
  have here {ws : List Word} {k : Word × List Nat} (hk : k ∈ REP152.known) (R : Single.Ranked ws k.1) :
      ∃ n ∈ k.2, ∀ w ∈ S₆.words, w ∈ ws ↔ n.testBit (S₆.code w) = true := by
    obtain ⟨n, hn, hs⟩ := known_only k hk ws R
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp known_whole k hk)
    exact ⟨n, hn, fun w hw => whole_sound good₆ R.table (by decide) a (List.all_eq_true.mp b n hn) hs hw⟩
  have back_back {v : Word} (hv : ∀ x ∈ v, x ∈ List.range 6) : Single.back (Single.back v) = v :=
    Parts.back_back (n := 6) fun x hx => List.mem_range.mp (hv x hx)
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
  · have e := Absent.same_iff.mp e
    obtain ⟨n, hn, h⟩ := here hk (e ▸ R)
    exact ⟨n, List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, hk, List.mem_map.mpr ⟨n, hn, by rw [e]⟩⟩), h⟩
  · have e := Absent.same_iff.mp e
    obtain ⟨n, hn, h⟩ := here hk (e ▸ R.mirror)
    refine ⟨flip n, List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, hk, List.mem_map.mpr ⟨n, hn, by rw [← e, back_back oq]⟩⟩), fun w hw => ?_⟩
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hw
    have c := code_at good₆ (List.getElem?_eq_some_iff.mpr ⟨hi, e⟩)
    have g := good₆.only w hw
    have hb : Single.back w ∈ S₆.words := good₆.all _ (REP128.back_nodup g.1) (REP128.back_over g.2.1)
      (by rw [show (Single.back w).length = w.length by unfold Single.back; rw [List.length_map, List.length_reverse]]; exact g.2.2)
    have b : (flip n).testBit (S₆.code w) = n.testBit (S₆.code (Single.back w)) := by
      show (REP152.pick _ _).testBit _ = _
      rw [pick_bit, c, show REP152.backward[i]? = some (S₆.code (Single.back w)) by
        unfold REP152.backward; rw [List.getElem?_map, List.getElem?_eq_getElem hi, e]; rfl]
    rw [b, ← h _ hb]
    constructor
    · exact fun m => List.mem_map.mpr ⟨w, m, rfl⟩
    · intro m
      obtain ⟨v, hv, e⟩ := List.mem_map.mp m
      have := congrArg Single.back e
      rw [back_back (R.table.over v hv), back_back g.2.1] at this
      exact this ▸ hv

theorem mem_tables {x : Word × Nat} (h : x ∈ forth ++ turned) : x ∈ tables := by
  refine List.mem_append_right _ ?_
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · by_cases c : x ∈ forth
    · exact List.mem_append_left _ c
    · refine List.mem_append_right _ (List.mem_filter.mpr ⟨h, ?_⟩)
      cases d : forth.contains x with
      | false => rfl
      | true => exact (c (List.contains_iff_mem.mp d)).elim

section
variable (N : Parts.Named 7 ws rs) (c : ∀ r ∈ rs, r.Nodup ∧ (∀ x ∈ r, x < 7) ∧ 4 ≤ r.length)
include N c

/-- That `x` is the face `a` of this table. -/
def Shows (ws rs : List Word) (a : Nat) (x : Word × Nat) : Prop :=
  x ∈ tables ∧ (left a rs = [] ∧ x.1 = [] ∨ left a rs = [x.1.map (raise a)] ∧ x.1 ≠ []) ∧ Is ws a x.2

/-- **The face `a`**, if one list lacks `a` at most. -/
theorem face_of (ha : a < 7) (one : (left a rs).length ≤ 1) : ∃ x, Shows ws rs a x := by
  have P := N.part (n := 6) (fun g hg x hx => Nat.le_of_lt_succ ((c g hg).2.1 x hx)) (Nat.le_of_lt_succ ha)
  rw [rest_face fun v hv x hx => N.lt hv x hx, rest_left] at P
  match e : left a rs, one with
  | [], _ =>
    rw [e] at P
    have R : Runs (face a ws) (List.range 6) := List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      rw [List.getElem_range, List.getElem_range]
      exact P.words _ (Parts.mem_sure.mpr (.inr (.inl ⟨i, j, hij, by rwa [List.length_range] at hj, rfl⟩)))
    obtain ⟨n, hn, i⟩ := tight_of (tight_none P.table (Reuse.nodup_range _) (by decide)) R P.table
    exact ⟨([], n), List.mem_append_left _ (List.mem_map.mpr ⟨n, hn, rfl⟩), .inl ⟨e, rfl⟩, i⟩
  | [s], _ =>
    rw [e] at P
    obtain ⟨hs, na⟩ := mem_left.mp (e ▸ List.mem_cons_self : s ∈ left a rs)
    obtain ⟨n, o, l⟩ := c s hs
    have back : (s.map (lower a)).map (raise a) = s := by
      rw [List.map_map]
      exact (List.map_congr_left fun x hx => raise_lower a ha x (o x hx) fun e => na (e ▸ hx)).trans (List.map_id' s)
    obtain ⟨m, hm, i⟩ := known_of (q := s.map (lower a)) ⟨P.table, P.words⟩ (nodup_map n fun x _ y _ => lower_inj ha x y) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [← lowered a ha]
      exact List.mem_map.mpr ⟨x, mem_without.mpr ⟨List.mem_range.mpr (o x hx), fun e => na (e ▸ hx)⟩, rfl⟩) (by rw [List.length_map]; exact l)
    refine ⟨(s.map (lower a), m), mem_tables hm, .inr ⟨by rw [e, back], fun e => ?_⟩, i⟩
    have := congrArg List.length (show s.map (lower a) = [] from e)
    rw [List.length_map, List.length_nil] at this
    omega

end

/-! ## The faces agree -/

/-- What the face `a` lacks, with the names of the whole table. -/
def lack (g : Nat → Word × Nat) (a : Nat) : Word := (g a).1.map (raise a)

noncomputable def pickFace (g : Nat → Word × Nat) (a : Nat) : Face := faceOf a (g a, (List.range 6).map (key (g a).2))

section
variable {g : Nat → Word × Nat} {t : Nat} (h : ∀ a < 7, a ≠ t → Shows ws rs a (g a))

theorem mark_nil {w : Word} (e : w = []) : mark w = 0 := by rw [e]; rfl
theorem mark_some {w : Word} (e : w ≠ []) : mark w = bit (code S₇ w) := by
  match w, e with
  | [], e => exact (e rfl).elim
  | _ :: _, _ => rfl

include h

theorem lack_mem {a : Nat} (ha : a < 7) (ne : a ≠ t) (s : lack g a ≠ []) : left a rs = [lack g a] :=
  ((h a ha ne).2.1.resolve_left fun ⟨_, e⟩ => s (by unfold lack; rw [e]; rfl)).1

theorem lack_of {a : Nat} (ha : a < 7) (ne : a ≠ t) {r : Word} (hr : r ∈ left a rs) : r = lack g a ∧ lack g a ≠ [] := by
  rcases (h a ha ne).2.1 with ⟨e, _⟩ | ⟨e, s⟩
  · rw [e] at hr; cases hr
  · rw [e] at hr
    exact ⟨List.mem_singleton.mp hr, fun c => s (List.map_eq_nil_iff.mp c)⟩

/-- A list that lacks both fields is absent from both faces. -/
theorem heeded {a b : Nat} (ha : a < 7) (na : a ≠ t) (hb : b < 7) (nb : b ≠ t) :
    heeds (lack g a) b = true ∨ lack g a = lack g b := by
  by_cases s : lack g a = []
  · rw [s]; exact .inl rfl
  · by_cases m : b ∈ lack g a
    · exact .inl (Bool.or_eq_true_iff.mpr (.inr (List.elem_iff.mpr m)))
    · have := lack_mem h ha na s
      have hr := (mem_left.mp (this ▸ List.mem_cons_self : lack g a ∈ left a rs)).1
      exact .inr (lack_of h hb nb (mem_left.mpr ⟨hr, m⟩)).1

theorem agreed {a b : Nat} (ha : a < 7) (na : a ≠ t) (hb : b < 7) (nb : b ≠ t) (ne : a ≠ b) :
    agree (pickFace g a) (pickFace g b) = true := by
  have at_ {a k : Nat} (hk : k < 6) : (pickFace g a).keys.getD k 0 = key (g a).2 k := by
    show ((List.range 6).map _).getD k 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · show Nat.beq ((pickFace g a).keys.getD (named a b) 0) ((pickFace g b).keys.getD (named b a) 0) = true
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · have f := fit hb l (h b hb nb).2.2 (h a ha na).2.2
      rw [show named b a = a from ite_eq_left l, show named a b = b - 1 from ite_eq_right (by omega), at_ (by omega), at_ (by omega), f]
      exact Nat.beq_refl _
    · have f := fit ha l (h a ha na).2.2 (h b hb nb).2.2
      rw [show named a b = b from ite_eq_left l, show named b a = a - 1 from ite_eq_right (by omega), at_ (by omega), at_ (by omega), f]
      exact Nat.beq_refl _
  · show (Nat.beq (mark (lack g a)) (mark (lack g b)) || (heeds (lack g a) b && heeds (lack g b) a)) = true
    by_cases e : lack g a = lack g b
    · rw [e, Nat.beq_refl]; rfl
    · rw [(heeded h ha na hb nb).resolve_right e, (heeded h hb nb ha na).resolve_right (Ne.symm e)]; exact Bool.or_true _

end

theorem fork {x y : Bool} (h : (Bool.rec true x y : Bool) = true) (e : y = true) : x = true := by rw [e] at h; exact h

/-- Lessons are only left out. -/
theorem still_sub {x : Face} {l : Ready} : ∀ {ls : List Ready}, l ∈ still x ls → l ∈ ls
  | r :: ls, h => by
    replace h : l ∈ (Bool.rec (still x ls) (r :: still x ls)
      ((fun m => Nat.beq (Nat.land m x.table) m) (r.masks.getD x.at_ 0)) : List Ready) := h
    generalize (fun m => Nat.beq (Nat.land m x.table) m) (r.masks.getD x.at_ 0) = b at h
    match b, h with
    | false, h => exact .tail _ (still_sub h)
    | true, h => exact (List.mem_cons.mp h).elim (fun e => e ▸ .head _) fun h => .tail _ (still_sub h)

/-- **`tried` finds a lesson for all faces that agree.** -/
theorem tried_sound {t : Nat} {F : Nat → Face} : ∀ {as : List Nat} {ls : List Ready} {ch : List Face}, (∀ a ∈ as, F a ∈ faces a) →
    (∀ a ∈ as, ∀ x ∈ ch, agree (F a) x = true) → as.Pairwise (fun a b => agree (F b) (F a) = true) → tried t as ls ch = true →
    ∃ ch' ls', (∀ l ∈ ls', l ∈ ls) ∧ (∀ x, x ∈ ch' ↔ x ∈ ch ∨ ∃ a ∈ as, x = F a) ∧ shown ls' t ch' = true
  | [], ls, ch, _, _, _, h => ⟨ch, ls, fun _ h => h, fun _ => ⟨.inl, fun h => h.elim id fun ⟨_, h, _⟩ => nomatch h⟩, h⟩
  | a :: as, ls, ch, hF, hc, hp, h => by
    obtain ⟨p, hp⟩ := List.pairwise_cons.mp hp
    have all : every (agree (F a)) ch = true := by
      have : ∀ ch' : List Face, (∀ x ∈ ch', agree (F a) x = true) → every (agree (F a)) ch' = true := fun ch' => by
        induction ch' with
        | nil => exact fun _ => rfl
        | cons x ch' ih =>
          intro h
          show (Bool.rec false (every (agree (F a)) ch') (agree (F a) x) : Bool) = true
          rw [h x (.head _)]; exact ih fun y hy => h y (.tail _ hy)
      exact this ch (hc a (.head _))
    have h : every (fun x => Bool.rec true (tried t as (still x ls) (x :: ch)) (every (agree x) ch)) (faces a) = true := h
    have next := fork (of_every h (F a) (hF a (.head _))) all
    obtain ⟨ch', ls', su, m, r⟩ := tried_sound (as := as) (ls := still (F a) ls) (ch := F a :: ch) (fun b hb => hF b (.tail _ hb))
      (fun b hb x hx => (List.mem_cons.mp hx).elim (· ▸ p b hb) (hc b (.tail _ hb) x)) hp next
    refine ⟨ch', ls', fun l hl => still_sub (su l hl), fun x => (m x).trans ⟨?_, ?_⟩, r⟩
    · rintro (hx | ⟨b, hb, e⟩)
      · exact (List.mem_cons.mp hx).elim (fun e => .inr ⟨a, .head _, e⟩) .inl
      · exact .inr ⟨b, .tail _ hb, e⟩
    · rintro (hx | ⟨b, hb, e⟩)
      · exact .inl (.tail _ hx)
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact .inl (e ▸ .head _)
        · exact .inr ⟨b, hb, e⟩

/-! ## The lessons -/

theorem proper_word {n : Nat} {A : List Word} (h : proper n A = true) {w : Word} (hw : w ∈ A) : w.Nodup ∧ ∀ x ∈ w, x < n := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h w hw)
  exact ⟨plain_iff b, fun x hx => Nat.blt_eq.mp (List.all_eq_true.mp a x hx)⟩

theorem different_iff : ∀ {A : List Word}, different A = true → A.Nodup
  | [], _ => .nil
  | w :: A, h => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
    refine List.nodup_cons.mpr ⟨fun hw => ?_, different_iff b⟩
    rw [List.elem_iff.mpr hw] at a; cases a

theorem in₇ {w : Word} (n : w.Nodup) (o : ∀ x ∈ w, x < 7) : w ∈ S₇.words :=
  word_of good₇ (by decide) n fun x hx => List.mem_range.mpr (o x hx)

theorem in₆ {w : Word} (n : w.Nodup) (o : ∀ x ∈ w, x < 6) : w ∈ S₆.words :=
  word_of good₆ (by decide) n fun x hx => List.mem_range.mpr (o x hx)

theorem mark_bit {Z : Setup} {A : List Word} {w : Word} (h : w ∈ A) : (marks Z A).testBit (code Z w) = true :=
  union_bit.mpr ⟨w, h, bit_iff.mpr rfl⟩

/-- A list that has all fields but `t` is in the set of these. -/
theorem short_mem {t : Nat} {r : Word} (n : r.Nodup) (o : ∀ x ∈ r, x < 7) (all : ∀ a < 7, a ≠ t → a ∈ r) (m : t ∉ r) :
    r ∈ REP151B.orders ((List.range 7).filter fun x => !Nat.beq x t) := by
  refine (REP151B.mem_orders ((Reuse.nodup_range 7).sublist List.filter_sublist) n fun x => ?_)
  rw [List.mem_filter, List.mem_range, Bool.not_eq_true']
  constructor
  · exact fun h => ⟨o x h, by cases e : Nat.beq x t with | false => rfl | true => exact (m (Nat.eq_of_beq_eq_true e ▸ h)).elim⟩
  · exact fun ⟨h, e⟩ => all x h fun e' => by rw [e', Nat.beq_refl] at e; cases e

theorem short_bit {t : Nat} {r : Word} (n : r.Nodup) (o : ∀ x ∈ r, x < 7) (all : ∀ a < 7, a ≠ t → a ∈ r) (m : t ∉ r) :
    (short t).testBit (S₇.code r) = true := by
  rw [← code_eq]
  exact mark_bit (short_mem n o all m)

theorem full_bit {t : Nat} {r : Word} (n : r.Nodup) (o : ∀ x ∈ r, x < 7) (all : ∀ a < 7, a ≠ t → a ∈ r) (m : t ∈ r) :
    full.testBit (S₇.code r) = true := by
  rw [← code_eq]
  refine mark_bit (REP151B.mem_orders (Reuse.nodup_range 7) n fun x => ⟨fun h => List.mem_range.mpr (o x h), fun h => ?_⟩)
  by_cases e : x = t
  · exact e ▸ m
  · exact all x (List.mem_range.mp h) e

theorem each_append {Z : Setup} {os : List Nat} {gs : List Word} (h : Each Z os gs) : ∀ {ps : List Nat} {A : List Word}, Each Z ps A →
    Each Z (ps ++ os) (A ++ gs)
  | [], [], _ => h
  | _ :: _, _ :: _, ⟨a, b⟩ => ⟨a, each_append h b⟩
  | [], _ :: _, a => a.elim
  | _ :: _, [], a => a.elim

theorem each_known {Z : Setup} : ∀ {A : List Word}, Each Z (A.map fun w => bit (code Z w)) A
  | [] => trivial
  | _ :: _ => ⟨bit_iff.mpr code_eq.symm, each_known⟩

theorem each_same {Z : Setup} {o : Nat} : ∀ {gs : List Word}, (∀ g ∈ gs, o.testBit (Z.code g) = true) → Each Z (List.replicate gs.length o) gs
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (.head _), each_same fun g hg => h g (.tail _ hg)⟩

/-- The list has all fields but `t`. -/
def But (t : Nat) (r : Word) : Prop := t ∉ r ∧ ∀ a < 7, a ≠ t → a ∈ r

instance {t : Nat} {r : Word} : Decidable (But t r) := inferInstanceAs (Decidable (_ ∧ _))

theorem part_bit {t p : Nat} {r : Word} (n : r.Nodup) (o : ∀ x ∈ r, x < 7) (b : But t r) :
    (part t p (r.getD p 7)).testBit (S₇.code r) = true := by
  rw [← code_eq]
  refine mark_bit (List.mem_filter.mpr ⟨short_mem n o b.2 b.1, Nat.beq_refl _⟩)

theorem below_bit : ∀ {n i : Nat}, (Nat.pred (bit n)).testBit i = decide (i < n)
  | 0, i => by rw [show Nat.pred (bit 0) = 0 from rfl, Nat.zero_testBit]; exact (decide_eq_false (Nat.not_lt_zero i)).symm
  | n + 1, i => by
    have e : bit (n + 1) = 2 * bit n := by
      rw [show bit (n + 1) = 2 ^ (n + 1) from Nat.one_shiftLeft _, show bit n = 2 ^ n from Nat.one_shiftLeft n, Nat.pow_succ, Nat.mul_comm]
    have p : 0 < bit n := by rw [show bit n = 2 ^ n from Nat.one_shiftLeft n]; exact Nat.pow_pos (by decide)
    match i with
    | 0 => rw [Nat.testBit_zero, decide_eq_true (Nat.succ_pos n)]; exact decide_eq_true (by rw [e, Nat.pred_eq_sub_one]; omega)
    | i + 1 =>
      rw [Nat.testBit_succ, show Nat.pred (bit (n + 1)) / 2 = Nat.pred (bit n) by rw [e, Nat.pred_eq_sub_one, Nat.pred_eq_sub_one]; omega,
        below_bit]
      exact decide_eq_decide.mpr ⟨Nat.succ_lt_succ, Nat.lt_of_succ_lt_succ⟩

theorem having_bit {t : Nat} {r : Word} (n : r.Nodup) (o : ∀ x ∈ r, x < 7) (m : t ∈ r) : (having t).testBit (S₇.code r) = true := by
  unfold having
  have hr := in₇ n o
  have e : (marks S₇ (S₆.words.map (List.map (raise t)))).testBit (S₇.code r) = false := Bool.eq_false_iff.mpr fun b => by
    have := marks_sound good₇ (fun w hw => ?_) hr (by rw [code_eq]; exact b)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp this
      obtain ⟨x, hx, e⟩ := List.mem_map.mp m
      exact (lower_raise t (o t m) x (List.mem_range.mp ((good₆.only w hw).2.1 x hx))).2.2 e
    · obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hw
      have g := good₆.only w hw'
      have l := fun x hx => lower_raise t (o t m) x (List.mem_range.mp (g.2.1 x hx))
      refine in₇ (nodup_map g.1 fun x hx y hy e => ?_) fun y hy => ?_
      · rw [← (l x hx).1, e, (l y hy).1]
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact (l x hx).2.1
  refine (Nat.testBit_xor ..).trans ?_
  rw [e, below_bit, decide_eq_true (show S₇.code r < 13700 from code_lt good₇ hr)]; rfl

theorem each_map {Z : Setup} {f : Word → Nat} {p : Nat → Nat} : ∀ {gs : List Word}, (∀ g ∈ gs, (p (f g)).testBit (Z.code g) = true) →
    Each Z ((gs.map f).map p) gs
  | [], _ => trivial
  | _ :: _, h => ⟨h _ (.head _), each_map fun g hg => h g (.tail _ hg)⟩

/-- **The sets of the lists that aren't known**, in some order of them. -/
theorem sets_sound {l : Lesson} {O S : List Word} (c : ∀ r ∈ O, r.Nodup ∧ ∀ x ∈ r, x < 7) (but : ∀ r ∈ O, l.gap ∉ r → But l.gap r)
    (all : l.alone = 0 → ∀ r ∈ O, ∀ a < 7, a ≠ l.gap → a ∈ r) (P : S.Perm (O.filter fun r => decide (l.gap ∉ r)))
    (n : l.count = S.length) (e : l.letters = [] ∨ l.letters = S.map fun r => r.getD l.place 7) :
    ∃ O' : List Word, O'.Perm O ∧ Each S₇ (sets l O.length) O' := by
  have p := (P.append_right _).trans (List.filter_append_perm (fun r => decide (l.gap ∉ r)) O)
  have len := p.length_eq
  rw [List.length_append, ← n] at len
  have rest : Each S₇ (List.replicate (O.length - l.count) (Bool.rec (having l.gap) full (Nat.beq l.alone 0)))
      (O.filter fun r => !decide (l.gap ∉ r)) := by
    rw [show O.length - l.count = (O.filter fun r => !decide (l.gap ∉ r)).length by omega]
    refine each_same fun r hr => ?_
    obtain ⟨hr, m⟩ := List.mem_filter.mp hr
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at m
    have m := Decidable.byContradiction m
    cases a : Nat.beq l.alone 0 with
    | true => exact full_bit (c r hr).1 (c r hr).2 (all (Nat.eq_of_beq_eq_true a) r hr) m
    | false => exact having_bit (c r hr).1 (c r hr).2 m
  have mem {r : Word} (hr : r ∈ S) : r ∈ O ∧ But l.gap r := by
    obtain ⟨hr, m⟩ := List.mem_filter.mp (P.mem_iff.mp hr)
    exact ⟨hr, but r hr (of_decide_eq_true m)⟩
  have shorts : Each S₇ (List.replicate l.count (short l.gap)) S := by
    rw [n]
    exact each_same fun r hr => short_bit (c r (mem hr).1).1 (c r (mem hr).1).2 (mem hr).2.2 (mem hr).2.1
  have parts : Each S₇ ((S.map fun r => r.getD l.place 7).map (part l.gap l.place)) S :=
    each_map (f := fun r => r.getD l.place 7) fun r hr => part_bit (c r (mem hr).1).1 (c r (mem hr).1).2 (mem hr).2
  refine ⟨_, p, ?_⟩
  unfold sets
  refine each_append rest ?_
  generalize S.map (fun r => r.getD l.place 7) = es at e parts
  rcases e with e | e
  · rw [e]; exact shorts
  · rw [e]
    match es with
    | [] => exact shorts
    | _ :: _ => exact parts

theorem six_at {n : Nat} (hn : n < 1957) : code S₆ (sixOf n) = n ∧ (sixOf n).Nodup ∧ ∀ x ∈ sixOf n, x < 6 := by
  obtain ⟨c, f⟩ := Bool.and_eq_true_iff.mp (of_every fine_six n (List.mem_range.mpr hn))
  obtain ⟨o, p⟩ := Bool.and_eq_true_iff.mp f
  exact ⟨Nat.eq_of_beq_eq_true c, plain_iff p, fun x hx => Nat.blt_eq.mp (List.all_eq_true.mp o x hx)⟩

/-- The numbers are those of the words. -/
theorem joined_eq : ∀ {ns : List Nat}, (∀ n ∈ ns, n < 1957) → joined ns = marks S₆ (ns.map sixOf)
  | [], _ => rfl
  | n :: ns, h => by
    show Nat.lor (bit n) (joined ns) = Nat.lor (bit (code S₆ (sixOf n))) (marks S₆ (ns.map sixOf))
    rw [joined_eq fun k hk => h k (.tail _ hk), (six_at (h n (.head _))).1]

theorem getD_mem {β : Type} {d : β} {l : List β} {i : Nat} : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact .inr rfl
  | some x => exact .inl (List.mem_of_getElem? e)

/-- `fresh` has each list once, and not the empty one. -/
theorem fresh_sound : ∀ {A : List Word}, (fresh A).Nodup ∧ ∀ w, w ∈ fresh A ↔ w ∈ A ∧ w ≠ []
  | [] => ⟨.nil, fun _ => ⟨nofun, fun h => nomatch h.1⟩⟩
  | w :: A => by
    have ih := fresh_sound (A := A)
    show (Bool.rec (w :: fresh A) (fresh A) (w.isEmpty || (fresh A).elem w) : List Word).Nodup ∧
      ∀ v, v ∈ (Bool.rec (w :: fresh A) (fresh A) (w.isEmpty || (fresh A).elem w) : List Word) ↔ v ∈ w :: A ∧ v ≠ []
    cases e : w.isEmpty || (fresh A).elem w with
    | true =>
      refine ⟨ih.1, fun v => ⟨fun hv => ⟨.tail _ ((ih.2 v).mp hv).1, ((ih.2 v).mp hv).2⟩, fun ⟨hv, n⟩ => ?_⟩⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · rcases Bool.or_eq_true_iff.mp e with e | e
        · exact (n (List.isEmpty_iff.mp e)).elim
        · exact List.elem_iff.mp e
      · exact (ih.2 v).mpr ⟨hv, n⟩
    | false =>
      obtain ⟨e₁, e₂⟩ := Bool.or_eq_false_iff.mp e
      refine ⟨List.nodup_cons.mpr ⟨fun m => ?_, ih.1⟩, fun v => ⟨fun hv => ?_, fun ⟨hv, n⟩ => ?_⟩⟩
      · rw [List.elem_iff.mpr m] at e₂; cases e₂
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨.head _, fun n => by rw [n] at e₁; cases e₁⟩
        · exact ⟨.tail _ ((ih.2 v).mp hv).1, ((ih.2 v).mp hv).2⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact .head _
        · exact .tail _ ((ih.2 v).mpr ⟨hv, n⟩)

section
variable (N : Parts.Named 7 ws rs) (c : ∀ r ∈ rs, r.Nodup ∧ (∀ x ∈ r, x < 7) ∧ 4 ≤ r.length) (h₄ : rs.length = 4)
  {t : Nat} {g : Nat → Word × Nat} (h : ∀ a < 7, a ≠ t → Shows ws rs a (g a))
  {ch : List Face} (m : ∀ x, x ∈ ch ↔ ∃ a, a < 7 ∧ a ≠ t ∧ x = pickFace g a)
  {A : List Word} (hA : ∀ r, r ∈ A ↔ ∃ a, a < 7 ∧ a ≠ t ∧ lack g a ≠ [] ∧ r = lack g a)

include h hA in
/-- A list that lacks a field with a face is in `A`, once. -/
theorem others {B O : List Word} (P : rs.Perm (B ++ O)) (hB : ∀ r ∈ B, r ∈ A) : ∀ r ∈ B, r ∉ O := fun r hb ho => by
  obtain ⟨a, ha, na, s, rfl⟩ := (hA r).mp (hB r hb)
  have l := lack_mem h ha na s
  have no := (mem_left.mp (l ▸ List.mem_cons_self : lack g a ∈ left a rs)).2
  have q : (Rest.left a rs).length = (Rest.left a B).length + (Rest.left a O).length := by
    unfold Rest.left
    rw [← List.length_append, ← List.filter_append]; exact (P.filter _).length_eq
  have k₁ := List.length_pos_of_mem (mem_left.mpr ⟨hb, no⟩)
  have k₂ := List.length_pos_of_mem (mem_left.mpr ⟨ho, no⟩)
  rw [l] at q
  have : [lack g a].length = 1 := rfl
  omega

include h hA in
theorem known_mem {r : Word} (hr : r ∈ A) : r ∈ rs := by
  obtain ⟨a, ha, na, s, rfl⟩ := (hA r).mp hr
  exact (mem_left.mp (lack_mem h ha na s ▸ List.mem_cons_self : lack g a ∈ left a rs)).1

include h hA in
theorem full_of {r : Word} (hr : r ∈ rs) (no : r ∉ A) {a : Nat} (ha : a < 7) (na : a ≠ t) : a ∈ r :=
  Decidable.byContradiction fun n => by
    obtain ⟨e, s⟩ := lack_of h ha na (mem_left.mpr ⟨hr, n⟩)
    exact no ((hA r).mpr ⟨a, ha, na, s, e⟩)

/-- The lists that no face lacks and that lack `u`. -/
def free (A rs : List Word) (u : Nat) : List Word := rs.filter fun r => decide (u ∉ r ∧ r ∉ A)

include N c h₄ h m hA in
/-- **No table has faces that a lesson refutes.** -/
theorem lesson_sound {l : Lesson} (E : ended l = true) {u : Nat} (F : (ready l).fits t u ch = true)
    (full : ∀ r ∈ rs, r ∉ A → ∀ a < 7, a ≠ u → a ∈ r) {S : List Word} (hS : S.Perm (free A rs u)) (n : l.count = S.length)
    (e : l.letters = [] ∨ l.letters = S.map fun r => r.getD l.place 7) : False := by
  obtain ⟨f₁, F⟩ := Bool.and_eq_true_iff.mp F
  obtain ⟨f₂, F⟩ := Bool.and_eq_true_iff.mp F
  obtain ⟨f₃, f₄⟩ := Bool.and_eq_true_iff.mp F
  obtain ⟨E, search⟩ := Bool.and_eq_true_iff.mp E
  obtain ⟨e₁, E⟩ := Bool.and_eq_true_iff.mp E
  obtain ⟨e₂, e₃⟩ := Bool.and_eq_true_iff.mp E
  have f₁ : marks S₇ (absentOf l) = lacks u (Nat.beq l.alone 0) ch := Nat.eq_of_beq_eq_true f₁
  -- The lists of the lesson are those that the faces lack, but without `u` only if it is `alone`.
  have bits {r : Word} (hr : r ∈ S₇.words) : (lacks u (Nat.beq l.alone 0) ch).testBit (code S₇ r) = true ↔
      r ∈ A ∧ (l.alone = 0 ∨ u ∉ r) := by
    refine (union_bit (f := fun x : Face => (Bool.rec 0 x.mark (Nat.beq l.alone 0 || !x.lack.elem u) : Nat))).trans ⟨?_, ?_⟩
    · rintro ⟨x, hx, b⟩
      obtain ⟨a, ha, na, rfl⟩ := (m x).mp hx
      replace b : (Bool.rec 0 (mark (lack g a)) (Nat.beq l.alone 0 || !(lack g a).elem u) : Nat).testBit (code S₇ r) = true := b
      cases q : Nat.beq l.alone 0 || !(lack g a).elem u with
      | false => rw [q] at b; exact absurd b (by rw [show (Bool.rec 0 (mark (lack g a)) false : Nat) = 0 from rfl, Nat.zero_testBit]; exact Bool.false_ne_true)
      | true =>
        rw [q] at b
        replace b : (mark (lack g a)).testBit (code S₇ r) = true := b
        by_cases s : lack g a = []
        · rw [mark_nil s, Nat.zero_testBit] at b; cases b
        rw [mark_some s] at b
        have hl := (mem_left.mp (lack_mem h ha na s ▸ List.mem_cons_self : lack g a ∈ left a rs)).1
        have e := bit_iff.mp b
        rw [code_eq, code_eq] at e
        have e := code_inj good₇ hr (in₇ (c _ hl).1 (c _ hl).2.1) e
        refine ⟨(hA r).mpr ⟨a, ha, na, s, e⟩, (Bool.or_eq_true_iff.mp q).imp Nat.eq_of_beq_eq_true fun q hu => ?_⟩
        rw [List.elem_iff.mpr (e ▸ hu)] at q; cases q
    · rintro ⟨hr, k⟩
      obtain ⟨a, ha, na, s, rfl⟩ := (hA r).mp hr
      refine ⟨_, (m _).mpr ⟨a, ha, na, rfl⟩, ?_⟩
      show (Bool.rec 0 (mark (lack g a)) (Nat.beq l.alone 0 || !(lack g a).elem u) : Nat).testBit _ = true
      rw [show (Nat.beq l.alone 0 || !(lack g a).elem u) = true from Bool.or_eq_true_iff.mpr (k.imp (fun k => by rw [k]; rfl) fun k => by
        rw [Bool.eq_false_iff.mpr fun q => k (List.elem_iff.mp q)]; rfl)]
      show (mark (lack g a)).testBit _ = true
      rw [mark_some s]; exact bit_iff.mpr rfl
  have word {r : Word} (hr : r ∈ rs) := in₇ (c r hr).1 (c r hr).2.1
  have inB (r : Word) : r ∈ absentOf l ↔ r ∈ A ∧ (l.alone = 0 ∨ u ∉ r) := by
    constructor
    · intro hr
      have p := proper_word e₁ hr
      exact (bits (in₇ p.1 p.2)).mp (f₁ ▸ mark_bit (Z := S₇) hr)
    · intro hr
      have w := word (known_mem h hA hr.1)
      exact marks_sound good₇ (fun w hw => in₇ (proper_word e₁ hw).1 (proper_word e₁ hw).2) w (by rw [f₁]; exact (bits w).mpr hr)
  obtain ⟨O, P⟩ := Extra.cover_perm (different_iff e₂) fun r hr => known_mem h hA ((inB r).mp hr).1
  have apart := others h hA P fun r hr => ((inB r).mp hr).1
  have inO {r : Word} (hr : r ∈ O) : r ∈ rs := P.mem_iff.mpr (List.mem_append_right _ hr)
  -- Those that lack `u` are the free ones.
  have freeO : (O.filter fun r => decide (u ∉ r)) = O.filter fun r => decide (u ∉ r ∧ r ∉ A) := List.filter_congr fun r hr =>
    decide_eq_decide.mpr ⟨fun nu => ⟨nu, fun ha => apart r ((inB r).mpr ⟨ha, .inr nu⟩) hr⟩, And.left⟩
  have hS : S.Perm (O.filter fun r => decide (u ∉ r)) := by
    have q := P.filter fun r => decide (u ∉ r ∧ r ∉ A)
    have z : (absentOf l).filter (fun r => decide (u ∉ r ∧ r ∉ A)) = [] :=
      Bare.nothing fun r hr p => (of_decide_eq_true p).2 ((inB r).mp hr).1
    rw [List.filter_append, z, List.nil_append] at q
    rw [freeO]; exact hS.trans q
  have len := P.length_eq
  rw [List.length_append, h₄] at len
  have lA : (absentOf l).length = l.absent.length := List.length_map _
  obtain ⟨O', P', ho'⟩ : ∃ O' : List Word, O'.Perm O ∧ Each S₇ (sets l O.length) O' := by
    rcases Bool.or_eq_true_iff.mp f₂ with f | f
    · have f : l.absent.length = 4 := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp f).1
      match O, (show O.length = 0 by omega), hS with
      | [], _, hS =>
        cases hS.eq_nil
        refine ⟨[], .nil, ?_⟩
        unfold sets
        rw [e.elim id id, n]; exact trivial
    · have f : l.gap = u := Nat.eq_of_beq_eq_true f
      have no {r : Word} (hr : r ∈ O) (k : l.alone = 0 ∨ u ∉ r) : r ∉ A := fun ha => apart r ((inB r).mpr ⟨ha, k⟩) hr
      refine sets_sound (S := S) (fun r hr => ⟨(c r (inO hr)).1, (c r (inO hr)).2.1⟩) (fun r hr nu => ?_) (fun a r hr => ?_) (f ▸ hS) n e
      · rw [f] at nu ⊢
        exact ⟨nu, full r (inO hr) (no hr (.inr nu))⟩
      · rw [f]; exact full r (inO hr) (no hr (.inl a))
  have ho : Each S₇ ((absentOf l).map (fun w => bit (code S₇ w)) ++ sets l (Nat.sub 4 l.absent.length)) (absentOf l ++ O') := by
    rw [show Nat.sub 4 l.absent.length = O.length by show 4 - _ = _; omega]
    exact each_append ho' each_known
  have P := P.trans (P'.symm.append_left (absentOf l))
  rw [same_search] at search
  refine refuted_sound good₇ (N.table.perm P) (by decide) (fun r hr => ?_) search ho fun v hv hn => ?_
  · have := c r (P.mem_iff.mpr hr)
    exact ⟨this.1, fun x hx => List.mem_range.mpr (this.2.1 x hx)⟩
  -- The known words are in the table.
  obtain ⟨a, ha, hn⟩ := List.mem_flatMap.mp hn
  obtain ⟨w, hw, e⟩ := List.mem_map.mp hn
  have ha := List.mem_range.mp ha
  have k : (knownOf l).getD a [] ∈ knownOf l := getD_mem.resolve_right fun e => by rw [e] at hw; cases hw
  obtain ⟨ns, hns, k'⟩ := List.mem_map.mp k
  have low : ∀ n ∈ read 11 ns, n < 1957 := fun n hn => Nat.blt_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp e₃ ns hns) n hn)
  have p : w.Nodup ∧ ∀ x ∈ w, x < 6 := by
    rw [← k'] at hw
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hw
    exact (six_at (low n hn)).2
  have at_ : (ready l).masks.getD a 0 = marks S₆ ((knownOf l).getD a []) := by
    show (l.known.map _).getD a 0 = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    unfold knownOf
    rw [List.getElem?_map]
    cases i : l.known[a]? with
    | none => rfl
    | some k => exact joined_eq fun n hn => Nat.blt_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp e₃ k (List.mem_of_getElem? i)) n hn)
  have b := mark_bit (Z := S₆) hw
  rw [← at_] at b
  have na : a ≠ t := fun e => by rw [e, Nat.eq_of_beq_eq_true f₃, Nat.zero_testBit] at b; cases b
  have q := of_every f₄ _ ((m _).mpr ⟨a, ha, na, rfl⟩)
  have q : Nat.land ((ready l).masks.getD a 0) (g a).2 = (ready l).masks.getD a 0 := Nat.eq_of_beq_eq_true q
  rw [← q] at b
  have i := ((h a ha na).2.2 w (in₆ p.1 p.2)).mpr (by rw [← code_eq]; exact (land_bit.mp b).2)
  have i := (mem_face ha p.2).mp i
  rw [code_eq] at e
  exact code_inj good₇ (in₇ (N.table.nodup _ i) fun x hx => N.lt i x hx) hv e ▸ i

include N c h₄ h m hA in
/-- With `n` free lists, and their letters. -/
theorem hit_sound {ls : List Ready} (L : ∀ r ∈ ls, ∃ l, ended l = true ∧ r = ready l) {u : Nat}
    (full : ∀ r ∈ rs, r ∉ A → ∀ a < 7, a ≠ u → a ∈ r) {S : List Word} (hS : S.Perm (free A rs u)) {p : Nat} {es : List Nat}
    (e : es = [] ∨ es = S.map fun r => r.getD p 7) : hit ls t u ch S.length p es = false := Bool.eq_false_iff.mpr fun f => by
  obtain ⟨r, hr, f⟩ := of_one f
  obtain ⟨l, E, rfl⟩ := L r hr
  obtain ⟨k, f⟩ := Bool.and_eq_true_iff.mp f
  obtain ⟨k₁, k⟩ := Bool.and_eq_true_iff.mp k
  obtain ⟨k₂, k₃⟩ := Bool.and_eq_true_iff.mp k
  have k₂ : l.place = p := Nat.eq_of_beq_eq_true k₂
  have k₃ : l.letters = es := Absent.same_iff.mp k₃
  exact lesson_sound N c h₄ h m hA E f full hS (Nat.eq_of_beq_eq_true k₁) (by rw [k₂, k₃]; exact e)

include N c h₄ h m hA in
theorem served_sound {ls : List Ready} (L : ∀ r ∈ ls, ∃ l, ended l = true ∧ r = ready l) {u : Nat}
    (full : ∀ r ∈ rs, r ∉ A → ∀ a < 7, a ≠ u → a ∈ r) : served ls t u ch (free A rs u).length = false := Bool.eq_false_iff.mpr fun f => by
  have letter {r : Word} (hr : r ∈ free A rs u) {p : Nat} (hp : p < 6) : r.getD p 7 ∈ List.range 7 ∧ Nat.beq (r.getD p 7) u = false := by
    obtain ⟨hr, b⟩ := List.mem_filter.mp hr
    obtain ⟨nu, no⟩ : u ∉ r ∧ r ∉ A := of_decide_eq_true b
    have long : ((List.range 7).filter fun x => decide (x ≠ u)).length ≤ r.length :=
      Cleap.Trace.Obs.length_le_of_nodup ((Reuse.nodup_range 7).sublist List.filter_sublist) fun x hx =>
        full r hr no x (List.mem_range.mp (List.mem_filter.mp hx).1) (of_decide_eq_true (List.mem_filter.mp hx).2)
    have six : 6 ≤ ((List.range 7).filter fun x => decide (x ≠ u)).length := by
      by_cases l : u < 7
      · exact (by decide : ∀ t < 7, 6 ≤ ((List.range 7).filter fun x => decide (x ≠ t)).length) u l
      · have e : (List.range 7).filter (fun x => decide (x ≠ u)) = List.range 7 :=
          List.filter_eq_self.mpr fun x hx => decide_eq_true fun e => l (e ▸ List.mem_range.mp hx)
        rw [e]; decide
    have e : r.getD p 7 ∈ r := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    exact ⟨List.mem_range.mpr ((c r hr).2.1 _ e), Bool.eq_false_iff.mpr fun q => nu (Nat.eq_of_beq_eq_true q ▸ e)⟩
  have cut {p : Nat} (hp : p < 6) : split ls t u ch (free A rs u).length p = false := Bool.eq_false_iff.mpr fun f => by
    rcases Bool.or_eq_true_iff.mp f with f | f
    · obtain ⟨n, f⟩ := Bool.and_eq_true_iff.mp f
      match q : free A rs u, Nat.eq_of_beq_eq_true n with
      | [r], _ =>
        obtain ⟨i, k⟩ := letter (q ▸ .head _ : r ∈ free A rs u) hp
        have f := of_every f _ i
        rw [k, show hit ls t u ch 1 p [r.getD p 7] = false from hit_sound N c h₄ h m hA L full (S := [r]) (q ▸ .refl _) (.inr rfl)] at f
        cases f
    · obtain ⟨n, f⟩ := Bool.and_eq_true_iff.mp f
      match q : free A rs u, Nat.eq_of_beq_eq_true n with
      | [r, r'], _ =>
        obtain ⟨i, k⟩ := letter (q ▸ .head _ : r ∈ free A rs u) hp
        obtain ⟨i', k'⟩ := letter (q ▸ .tail _ (.head _) : r' ∈ free A rs u) hp
        have f := of_every f _ i
        rw [k, Bool.false_or] at f
        have f := of_every f _ i'
        rw [k', show hit ls t u ch 2 p [r.getD p 7, r'.getD p 7] = false from
            hit_sound N c h₄ h m hA L full (S := [r, r']) (q ▸ .refl _) (.inr rfl),
          show hit ls t u ch 2 p [r'.getD p 7, r.getD p 7] = false from
            hit_sound N c h₄ h m hA L full (S := [r', r]) (q ▸ .swap _ _ _) (.inr rfl)] at f
        cases f
  unfold served at f
  rw [hit_sound N c h₄ h m hA L full (S := free A rs u) (.refl _) (.inl rfl), cut (by decide), cut (by decide)] at f
  cases f

include N c h₄ h m in
theorem shown_sound {ls : List Ready} (L : ∀ r ∈ ls, ∃ l, ended l = true ∧ r = ready l) (two : 2 ≤ (left t rs).length) :
    shown ls t ch = false := Bool.eq_false_iff.mpr fun f => by
  obtain ⟨nd, mem⟩ := fresh_sound (A := ch.map Face.lack)
  have hA (r : Word) : r ∈ fresh (ch.map Face.lack) ↔ ∃ a, a < 7 ∧ a ≠ t ∧ lack g a ≠ [] ∧ r = lack g a := (mem r).trans ⟨fun ⟨hr, n⟩ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨a, ha, na, rfl⟩ := (m x).mp hx
    exact ⟨a, ha, na, n, rfl⟩, fun ⟨a, ha, na, s, e⟩ => ⟨List.mem_map.mpr ⟨_, (m _).mpr ⟨a, ha, na, rfl⟩, e.symm⟩, e ▸ s⟩⟩
  replace f : every (fun n => vain t (fresh (ch.map Face.lack)) n || (served ls t t ch n || (Nat.beq n 0 &&
    (Nat.beq (fresh (ch.map Face.lack)).length 3 && served ls t 7 ch 1)))) [0, 1, 2, 3, 4] = true := f
  generalize fresh (ch.map Face.lack) = A at nd hA f
  obtain ⟨O, P⟩ := Extra.cover_perm nd fun r hr => known_mem h hA hr
  have apart := others h hA P fun _ hr => hr
  have inO {r : Word} (hr : r ∈ O) : r ∈ rs := P.mem_iff.mpr (List.mem_append_right _ hr)
  have len := P.length_eq
  rw [List.length_append, h₄] at len
  have count (u : Nat) : (free A rs u).length = (O.filter fun r => decide (u ∉ r)).length := by
    have q := P.filter fun r => decide (u ∉ r ∧ r ∉ A)
    have z : A.filter (fun r => decide (u ∉ r ∧ r ∉ A)) = [] := Bare.nothing fun r hr p => (of_decide_eq_true p).2 hr
    rw [List.filter_append, z, List.nil_append] at q
    exact q.length_eq.trans (congrArg _ (List.filter_congr fun r hr =>
      decide_eq_decide.mpr ⟨And.left, fun nu => ⟨nu, fun ha => apart r ha hr⟩⟩))
  have all {u : Nat} (hu : 7 ≤ u) : (free A rs u).length = O.length := by
    rw [count]
    refine congrArg _ (List.filter_eq_self.mpr fun r hr => decide_eq_true fun m => ?_)
    have := (c r (inO hr)).2.1 u m
    omega
  have le : (free A rs t).length ≤ O.length := count t ▸ List.length_filter_le ..
  have i : (free A rs t).length ∈ [0, 1, 2, 3, 4] := List.mem_range.mpr (show _ < 5 by omega)
  have two' : 2 ≤ (A.filter fun w => !w.elem t).length + (free A rs t).length := by
    have q := (P.filter fun r => !r.elem t).length_eq
    rw [List.filter_append, List.length_append] at q
    have e (B : List Word) : (B.filter fun r => decide (t ∉ r)) = B.filter fun r => !r.elem t := List.filter_congr fun r _ => by
      by_cases k : t ∈ r
      · rw [List.elem_iff.mpr k, decide_eq_false fun n => n k]; rfl
      · rw [Bool.eq_false_iff.mpr fun q => k (List.elem_iff.mp q), decide_eq_true k]; rfl
    have l : (left t rs).length = (rs.filter fun r => !r.elem t).length := by
      rw [← e]
      exact congrArg _ (List.filter_congr fun r _ => by
        rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff])
    rw [count, e]; omega
  have f := of_every f _ i
  have v : vain t A (free A rs t).length = false := by
    have b {x y : Nat} (h : y ≤ x) : Nat.blt x y = false := Bool.eq_false_iff.mpr fun q => by have := Nat.blt_eq.mp q; omega
    unfold vain
    rw [b (show A.length + (free A rs t).length ≤ 4 by omega), b two']
    by_cases ht : 7 ≤ t
    · rw [b (x := A.length + (free A rs t).length) (by rw [all ht]; omega), Bool.and_false]; rfl
    · rw [b (x := 6) (by omega)]; rfl
  rw [v, served_sound N c h₄ h m hA L fun r hr no a ha na => full_of h hA hr no ha na, Bool.false_or, Bool.false_or] at f
  obtain ⟨z, f⟩ := Bool.and_eq_true_iff.mp f
  obtain ⟨k, f⟩ := Bool.and_eq_true_iff.mp f
  have z : (free A rs t).length = 0 := Nat.eq_of_beq_eq_true z
  have k : A.length = 3 := Nat.eq_of_beq_eq_true k
  have := served_sound N c h₄ h m hA L (u := 7) fun r hr no a ha _ => by
    by_cases e : a = t
    · refine Decidable.byContradiction fun n => ?_
      have : 0 < (free A rs t).length := List.length_pos_of_mem (List.mem_filter.mpr ⟨hr, decide_eq_true ⟨e ▸ n, no⟩⟩ : r ∈ free A rs t)
      omega
    · exact full_of h hA hr no ha e
  rw [all (Nat.le_refl 7), show O.length = 1 by omega, f] at this
  cases this

end

/-- **No table has all lists of `rs`**, if each field but `t` is lacking in one at most, and `t` in two or more. -/
theorem dead (N : Parts.Named 7 ws rs) (c : ∀ r ∈ rs, r.Nodup ∧ (∀ x ∈ r, x < 7) ∧ 4 ≤ r.length) (h₄ : rs.length = 4) {t : Nat}
    (one : ∀ a < 7, a ≠ t → (left a rs).length ≤ 1) (two : 2 ≤ (left t rs).length) {as : List Nat} (hn : as.Nodup)
    (has : ∀ a, a ∈ as ↔ a < 7 ∧ a ≠ t) (T : tried t as (lessons.map ready) [] = true) (E : ∀ l ∈ lessons, ended l = true) : False := by
  obtain ⟨g, hg⟩ := each_of (P := fun a x => a ≠ t → Shows ws rs a x) ([], 0) (n := 7) fun a ha => by
    by_cases e : a = t
    · exact ⟨([], 0), fun ne => (ne e).elim⟩
    · obtain ⟨x, hx⟩ := face_of N c ha (one a ha e)
      exact ⟨x, fun _ => hx⟩
  obtain ⟨ch, ls, su, m, f⟩ := tried_sound (F := pickFace g) (as := as) (ch := []) (fun a ha => List.mem_map.mpr ⟨_, List.mem_map.mpr
    ⟨_, (hg a ((has a).mp ha).1 ((has a).mp ha).2).1, rfl⟩, rfl⟩) nofun (hn.imp_of_mem fun {a b} ha hb ne =>
      agreed hg ((has b).mp hb).1 ((has b).mp hb).2 ((has a).mp ha).1 ((has a).mp ha).2 (Ne.symm ne)) T
  have m : ∀ x, x ∈ ch ↔ ∃ a, a < 7 ∧ a ≠ t ∧ x = pickFace g a := fun x => (m x).trans ⟨fun h => by
    obtain ⟨a, ha, e⟩ := h.resolve_left nofun
    exact ⟨a, ((has a).mp ha).1, ((has a).mp ha).2, e⟩, fun ⟨a, ha, na, e⟩ => .inr ⟨a, (has a).mpr ⟨ha, na⟩, e⟩⟩
  rw [shown_sound N c h₄ hg m (fun r hr => by
    obtain ⟨l, hl, e⟩ := List.mem_map.mp (su r hr)
    exact ⟨l, E l hl, e.symm⟩) two] at f
  cases f

end Cleap.Tests.REP186
