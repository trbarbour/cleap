import Cleap.Tests.REP111Six
import Cleap.Tests.REP72Seven
import Cleap.Tests.REP89Join
import Cleap.Tests.REP100Cases

/-!
# Cleap.Tests.REP111Empty: with seven fields or more, no table has the empty list as an extra (step REP111)

doc/TASK-LEAN-AFTER-1033.md; results in doc/reports/REPORT-REP111.md. A table without repeated tails has two extra lists,
the empty one and a list `p` that is no tail. Without a field of `p` the tails that aren't empty are a bijective table for
six fields, so they have the arrangement `real` under some names.

* `kinds`: this arrangement under all names. **`kinds_count`**: there are 90. `side x`: each of them on the letters `0` to `6`
  without `x`.
* **`no_four`** (finite): no four of them, without `0`, `1`, `2` and `3`, agree on the letters that they share. So `p` has
  at most three letters.
* **`no_two`** (finite): if one without `0` and one without `1` agree, then some `y` is in the middle of `1, y, z` and of
  `0, y, z`. If `p` has two letters, `Lone.not_middle` excludes that.
* **`no_lone`**: so there is no such table for seven letters or more. **`empty_void`**: the same for tables.
* **`both_absent`**: two tails too many, and none can go: both extra lists are absent and not empty. **`seven`** (an importing
  client): so it is for any 1,959 tails for seven fields.
* Controls. `three_left`: twelve triples without `0`, `1` and `2` agree. `two_left`: 90 pairs do. `five`, `four`: with fewer
  fields there are such tables. `present`: a list of three letters that is a tail.
-/

namespace Cleap.Tests.REP111Empty

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Bij Reuse Cleap.Tests.REP111Six

/-! ## Sets of words as numbers -/

/-- The number of a word of letters below 7. -/
def code (w : List Nat) : Nat := w.foldl (fun n x => Nat.add (Nat.mul n 7) x) 0

/-- A bit for each word. -/
def marks : List (List Nat) → Nat
  | [] => 0
  | w :: ws => Nat.lor (Nat.shiftLeft 1 (code w)) (marks ws)

/-- The words are of three letters below 7. -/
def Small (w : List Nat) : Prop := w.length = 3 ∧ ∀ x ∈ w, x < 7

theorem code_eq {v w : List Nat} (hv : Small v) (hw : Small w) (e : code v = code w) : v = w := by
  match v, w, hv, hw with
  | [a, b, c], [a', b', c'], ⟨_, hv⟩, ⟨_, hw⟩ =>
    have := hv a List.mem_cons_self
    have := hv b (List.mem_cons_of_mem _ List.mem_cons_self)
    have := hv c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have := hw a' List.mem_cons_self
    have := hw b' (List.mem_cons_of_mem _ List.mem_cons_self)
    have := hw c' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have e : ((0 * 7 + a) * 7 + b) * 7 + c = ((0 * 7 + a') * 7 + b') * 7 + c' := e
    obtain rfl : a = a' := by omega
    obtain rfl : b = b' := by omega
    obtain rfl : c = c' := by omega
    rfl

theorem marks_bit {n : Nat} : ∀ {ws : List (List Nat)}, (marks ws).testBit n = true ↔ ∃ w ∈ ws, code w = n
  | [] => by rw [marks, Nat.zero_testBit]; exact ⟨nofun, fun ⟨_, h, _⟩ => nomatch h⟩
  | w :: ws => by
    rw [marks, lor_bit, one_bit, marks_bit]
    constructor
    · rintro (h | ⟨v, hv, h⟩)
      · exact ⟨w, List.mem_cons_self, h.symm⟩
      · exact ⟨v, List.mem_cons_of_mem _ hv, h⟩
    · rintro ⟨v, hv, h⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact .inl h.symm
      · exact .inr ⟨v, hv, h⟩

theorem marks_word {ws : List (List Nat)} (hs : ∀ w ∈ ws, Small w) {w : List Nat} (hw : Small w)
    (h : (marks ws).testBit (code w) = true) : w ∈ ws := by
  obtain ⟨v, hv, e⟩ := marks_bit.mp h
  exact code_eq (hs v hv) hw e ▸ hv

/-! ## All names -/

/-- All orders of the six letters. -/
def names : List (List Nat) := (seqs (List.range 6) 6).filter fun ys => Nat.beq ys.length 6

/-- `real` under these names. -/
def under (ys : List Nat) : List (List Nat) := real.map (List.map fun i => ys.getD i 0)

/-- The numbers of a list, each once. -/
def once : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => bif acc.any (Nat.beq x) then once xs acc else once xs (x :: acc)

theorem mem_once {x : Nat} : ∀ {xs acc : List Nat}, x ∈ xs ∨ x ∈ acc → x ∈ once xs acc
  | [], _, h => h.resolve_left List.not_mem_nil
  | y :: xs, acc, h => by
    unfold once
    cases e : acc.any (Nat.beq y) with
    | true =>
      refine mem_once (h.elim (fun h => ?_) .inr)
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨z, hz, e⟩ := List.any_eq_true.mp e
        exact .inr (Nat.eq_of_beq_eq_true e ▸ hz)
      · exact .inl h
    | false =>
      refine mem_once (h.elim (fun h => ?_) fun h => .inr (List.mem_cons_of_mem _ h))
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr List.mem_cons_self
      · exact .inl h

/-- **The arrangement under all names**, each a set of words. -/
def kinds : List Nat := once (names.map fun ys => marks (under ys)) []

theorem kinds_count : kinds.length = 90 := by decide +kernel

/-- The words of three letters. -/
def triples : List (List Nat) := (seqs (List.range 6) 3).filter fun w => Nat.beq w.length 3

theorem triples_small : ∀ w ∈ triples, Small w := fun w hw => by
  obtain ⟨h, e⟩ := List.mem_filter.mp hw
  exact ⟨Nat.eq_of_beq_eq_true e, fun x hx => Nat.lt_succ_of_lt (List.mem_range.mp (of_mem_seqs h x hx))⟩

/-- The words of a set. -/
def wordsIn (M : Nat) : List (List Nat) := triples.filter fun w => M.testBit (code w)

/-- The other letters of `0` to `6`, in their order. -/
def skip (x i : Nat) : Nat := bif Nat.blt i x then i else Nat.succ i

/-- Two sets of words: those of an arrangement on the letters without `x`, and those that it excludes. -/
def sides (x M : Nat) : Nat × Nat :=
  let ws := (wordsIn M).map (List.map (skip x))
  (marks ws, marks (ws.flatMap others))

/-- All arrangements on the letters without `x`. -/
def side (x : Nat) : List (Nat × Nat) := kinds.map (sides x)

/-- Whether the second excludes a word of the first. -/
def clash (s t : Nat × Nat) : Bool := !Nat.beq (Nat.land s.1 t.2) 0

/-! ## The two finite checks -/

/-- The letters `y` and `z` for `Lone.not_middle`. -/
def pairs : List (Nat × Nat) :=
  [2, 3, 4, 5, 6].flatMap fun y => ([2, 3, 4, 5, 6].filter fun z => !Nat.beq y z).map (y, ·)

/-- **Two arrangements that agree have a letter in the middle of both.** -/
theorem no_two : (side 0).all (fun s => (side 1).all fun t => clash s t ||
    pairs.any fun (y, z) => s.1.testBit (code [1, y, z]) && t.1.testBit (code [z, y, 0])) = true := by decide +kernel

/-- **Four never agree.** -/
theorem no_four : (side 0).all (fun s => (side 1).all fun t => clash s t ||
    (side 2).all fun u => clash s u || (clash t u ||
      (side 3).all fun v => clash s v || (clash t v || clash u v))) = true := by decide +kernel

/-! ## Tables -/

section Table

variable {α : Type} [DecidableEq α] {xs p : List α} {F : List α → Prop} {σ : Nat → α}

/-- Different names of the letters `xs` for `0` to `6`. -/
structure Seven (σ : Nat → α) (xs : List α) : Prop where
  inj : ∀ i, i < 7 → ∀ j, j < 7 → σ i = σ j → i = j
  sub : ∀ i, i < 7 → σ i ∈ xs

/-- The pair of sets says something true about the table: it has the words, and the letter `x` is in none. -/
def True' (F : List α → Prop) (σ : Nat → α) (x : Nat) (s : Nat × Nat) : Prop :=
  ∃ ws, s = (marks ws, marks (ws.flatMap others)) ∧ ∀ w ∈ ws, Small w ∧ F (w.map σ) ∧ σ x ∉ w.map σ

theorem others_small {w v : List Nat} (hw : Small w) (hv : v ∈ others w) : Small v := by
  match w, hw with
  | [a, m, b], ⟨_, hw⟩ =>
    have ha := hw a List.mem_cons_self
    have hm := hw m (List.mem_cons_of_mem _ List.mem_cons_self)
    have hb := hw b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have small {x y z : Nat} (hx : x < 7) (hy : y < 7) (hz : z < 7) : Small [x, y, z] := ⟨rfl, fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hx
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hy
      exact List.mem_singleton.mp ht ▸ hz⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact small hm ha hb
    rcases List.mem_cons.mp hv with rfl | hv
    · exact small ha hb hm
    rcases List.mem_cons.mp hv with rfl | hv
    · exact small hm hb ha
    cases List.mem_singleton.mp hv
    exact small hb ha hm

omit [DecidableEq α] in
theorem others_map {w v : List Nat} (hv : v ∈ others w) : v.map σ ∈ others (w.map σ) ∧ ∀ x ∈ v, x ∈ w := by
  match w with
  | [a, m, b] =>
    refine ⟨(List.mem_map_of_mem hv : v.map σ ∈ (others [a, m, b]).map (List.map σ)), fun x hx => ?_⟩
    have ha : a ∈ [a, m, b] := List.mem_cons_self
    have hm : m ∈ [a, m, b] := List.mem_cons_of_mem _ List.mem_cons_self
    have hb : b ∈ [a, m, b] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have from3 {r s t : Nat} (hr : r ∈ [a, m, b]) (hs : s ∈ [a, m, b]) (ht : t ∈ [a, m, b]) (h : x ∈ [r, s, t]) :
        x ∈ [a, m, b] := by
      rcases List.mem_cons.mp h with rfl | h
      · exact hr
      rcases List.mem_cons.mp h with rfl | h
      · exact hs
      exact List.mem_singleton.mp h ▸ ht
    rcases List.mem_cons.mp hv with rfl | hv
    · exact from3 hm ha hb hx
    rcases List.mem_cons.mp hv with rfl | hv
    · exact from3 ha hb hm hx
    rcases List.mem_cons.mp hv with rfl | hv
    · exact from3 hm hb ha hx
    cases List.mem_singleton.mp hv
    exact from3 hb ha hm hx

/-- **What is true of one table never clashes.** -/
theorem agree (h : Lone p xs F) {x y : Nat} (hy : σ y ∈ p) {s t : Nat × Nat} (hs : True' F σ x s)
    (ht : True' F σ y t) : clash s t = false := by
  obtain ⟨vs, rfl, hv⟩ := hs
  obtain ⟨ws, rfl, hw⟩ := ht
  cases e : clash (marks vs, marks (vs.flatMap others)) (marks ws, marks (ws.flatMap others)) with
  | false => rfl
  | true =>
    refine Bool.noConfusion (e.symm.trans (?_ : _ = false))
    refine congrArg not (land_zero.mpr fun b h₁ h₂ => ?_)
    obtain ⟨v, mv, ev⟩ := marks_bit.mp h₁
    obtain ⟨u, mu, eu⟩ := marks_bit.mp h₂
    obtain ⟨w, mw, hu⟩ := List.mem_flatMap.mp mu
    obtain ⟨sw, fw, nw⟩ := hw w mw
    obtain rfl := code_eq (hv v mv).1 (others_small sw hu) (ev.trans eu.symm)
    obtain ⟨hm, hin⟩ := others_map (σ := σ) hu
    refine (h.face hy).middle ⟨fw, nw⟩ ⟨(hv v mv).2.1, fun h => nw ?_⟩ hm
    obtain ⟨z, hz, e⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨z, hin z hz, e⟩

theorem skip_lt {x i : Nat} (hi : i < 6) : skip x i < 7 := by
  unfold skip; cases Nat.blt i x
  · exact Nat.succ_lt_succ hi
  · exact Nat.lt_succ_of_lt hi

theorem skip_ne {x i : Nat} : skip x i ≠ x := by
  unfold skip
  cases e : Nat.blt i x with
  | true => exact Nat.ne_of_lt (Nat.blt_eq.mp e)
  | false =>
    intro h
    rw [Nat.blt_eq.mpr (Nat.lt_of_lt_of_eq (Nat.lt_succ_self i) h)] at e; cases e

theorem skip_inj {x i j : Nat} (h : skip x i = skip x j) : i = j := by
  unfold skip at h
  cases e : Nat.blt i x <;> cases e' : Nat.blt j x <;> rw [e, e'] at h
  · exact Nat.succ.inj h
  · have := Nat.blt_eq.mp e'
    exact absurd (Nat.blt_eq.mpr (Nat.lt_of_succ_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq h) this))) (e ▸ Bool.false_ne_true)
  · have := Nat.blt_eq.mp e
    exact absurd (Nat.blt_eq.mpr (Nat.lt_of_succ_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq h.symm) this)))
      (e' ▸ Bool.false_ne_true)
  · exact h

theorem real_small : ∀ w ∈ real, w.length = 3 ∧ ∀ x ∈ w, x ∈ List.range 6 := by decide +kernel

theorem real_back : ∀ w ∈ real, w.reverse ∈ real := by decide +kernel

/-- **Without a letter of `p`, one of the 90 arrangements is true of the table.** -/
theorem some_side (h : Lone p xs F) (hσ : Seven σ xs) {x : Nat} (h₇ : x < 7) (hx : σ x ∈ p)
    (no : ∀ s ∈ side x, ¬ True' F σ x s) : False := by
  have lt {i : Nat} (hi : i ∈ List.range 6) : i < 6 := List.mem_range.mp hi
  have T := (h.face hx).onto (σ := fun i => σ (skip x i)) (ys := List.range 6)
    (fun i hi j hj e => skip_inj (hσ.inj _ (skip_lt (lt hi)) _ (skip_lt (lt hj)) e))
    fun i hi => mem_without.mpr ⟨hσ.sub _ (skip_lt (lt hi)), fun e => skip_ne (hσ.inj _ (skip_lt (lt hi)) _ h₇ e)⟩
  refine has_real T fun τ hτ back hr => ?_
  -- The direction doesn't matter.
  have hr : ∀ w ∈ real, (∀ y ∈ w.map τ, y ∈ List.range 6) ∧ F ((w.map τ).map fun i => σ (skip x i)) ∧
      σ x ∉ (w.map τ).map fun i => σ (skip x i) := fun w hw => by
    cases back with
    | false => exact hr w hw
    | true =>
      have := hr _ (real_back w hw)
      rwa [named, Bool.cond_true, List.map_reverse, List.reverse_reverse] at this
  -- The names as a list.
  have hn : (List.range 6).map τ ∈ names := by
    have hd := nodup_map (nodup_range 6) hτ.inj
    refine List.mem_filter.mpr ⟨mem_seqs_of hd (fun y hy => ?_) (Nat.le_of_eq (List.length_map _)), rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact hτ.sub i hi
  have he : under ((List.range 6).map τ) = real.map (List.map τ) := by
    refine List.map_congr_left fun w hw => List.map_congr_left fun i hi => ?_
    have := lt ((real_small w hw).2 i hi)
    match i, this with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  have hk : marks (real.map (List.map τ)) ∈ kinds := he ▸ mem_once (.inl (List.mem_map_of_mem hn))
  refine no _ (List.mem_map_of_mem hk) ⟨_, rfl, fun w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  obtain ⟨hv, hb⟩ := List.mem_filter.mp hv
  have small := triples_small v hv
  have six : ∀ y ∈ v, y < 6 := fun y hy => List.mem_range.mp (of_mem_seqs (List.mem_filter.mp hv).1 y hy)
  have hv := marks_word (fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    refine ⟨(List.length_map _).trans (real_small u hu).1, fun y hy => ?_⟩
    exact Nat.lt_succ_of_lt (lt ((hr u hu).1 y hy))) small hb
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  refine ⟨⟨(List.length_map _).trans small.1, fun y hy => ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact skip_lt (six i hi)
  · have := (hr u hu).2
    rw [show ((u.map τ).map (skip x)).map σ = (u.map τ).map fun i => σ (skip x i) by rw [List.map_map]; rfl]
    exact this

omit [DecidableEq α] in
/-- A word of a true pair is a word of the table. -/
theorem word_of {x : Nat} {s : Nat × Nat} (hs : True' F σ x s) {w : List Nat} (hw : Small w)
    (h : s.1.testBit (code w) = true) : F (w.map σ) := by
  obtain ⟨ws, rfl, a⟩ := hs
  exact (a w (marks_word (fun w hw => (a w hw).1) hw h)).2.1

theorem of_or {a b : Bool} (h : (a || b) = true) (ha : a = false) : b = true := by rw [ha] at h; exact h

/-- **`p` doesn't have four letters or more.** -/
theorem not_four (h : Lone p xs F) (hσ : Seven σ xs) (hp : ∀ i, i < 4 → σ i ∈ p) : False := by
  refine some_side h hσ (x := 0) (by decide) (hp 0 (by decide)) fun s hs ts => ?_
  refine some_side h hσ (x := 1) (by decide) (hp 1 (by decide)) fun t ht tt => ?_
  refine some_side h hσ (x := 2) (by decide) (hp 2 (by decide)) fun u hu tu => ?_
  refine some_side h hσ (x := 3) (by decide) (hp 3 (by decide)) fun v hv tv => ?_
  have c₁ {s} (ts : True' F σ 0 s) := agree h (hp 1 (by decide)) ts tt
  have a := of_or (List.all_eq_true.mp (List.all_eq_true.mp no_four s hs) t ht) (agree h (hp 1 (by decide)) ts tt)
  have a := of_or (List.all_eq_true.mp a u hu) (agree h (hp 2 (by decide)) ts tu)
  have a := of_or a (agree h (hp 2 (by decide)) tt tu)
  have a := of_or (List.all_eq_true.mp a v hv) (agree h (hp 3 (by decide)) ts tv)
  have a := of_or a (agree h (hp 3 (by decide)) tt tv)
  exact Bool.noConfusion (a.symm.trans (agree h (hp 3 (by decide)) tu tv))

/-- **`p` doesn't have two letters.** -/
theorem not_two (h : Lone p xs F) (hσ : Seven σ xs) (e : p = [σ 0, σ 1]) : False := by
  have h₀ : σ 0 ∈ p := e ▸ List.mem_cons_self
  have h₁ : σ 1 ∈ p := e ▸ List.mem_cons_of_mem _ List.mem_cons_self
  refine some_side h hσ (x := 0) (by decide) h₀ fun s hs ts => ?_
  refine some_side h hσ (x := 1) (by decide) h₁ fun t ht tt => ?_
  have a := of_or (List.all_eq_true.mp (List.all_eq_true.mp no_two s hs) t ht) (agree h h₁ ts tt)
  obtain ⟨⟨y, z⟩, hyz, a⟩ := List.any_eq_true.mp a
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp a
  have ok : ∀ yz ∈ pairs, Small [1, yz.1, yz.2] ∧ Small [yz.2, yz.1, 0] ∧ [0, 1, yz.1, yz.2].Nodup ∧
      ∀ i ∈ [0, 1, yz.1, yz.2], i < 7 := by unfold Small; decide +kernel
  obtain ⟨s₁, s₂, hn, h₇⟩ := ok _ hyz
  refine h.not_middle (y := σ y) (z := σ z) e
    (nodup_map (f := σ) hn fun i hi j hj => hσ.inj i (h₇ i hi) j (h₇ j hj)) (fun x hx => ?_) (word_of ts s₁ a)
    (word_of tt s₂ b)
  have hx : x ∈ [0, 1, y, z].map σ := hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hσ.sub i (h₇ i hi)

/-- **There is no such table for seven letters or more**, whatever `p` is. -/
theorem no_lone (h : Lone p xs F) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (hp : p.Nodup) (hs : ∀ x ∈ p, x ∈ xs) : False := by
  match p, h, hp, hs with
  | [], h, _, _ =>
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil xs fun e => by rw [e] at h₇; cases h₇
    obtain ⟨w, v, hw, hv, ne, e₁, e₂⟩ := h.two m hm
    have key {w : List α} (hw : F w) (e : without m w = []) : w = [m] := by
      rcases put_in (h.word w hw).1 e with rfl | ⟨r, q, e', rfl⟩
      · exact (h.none hw).elim
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e'.symm
        rfl
    exact ne ((key hw e₁).trans (key hv e₂).symm)
  | [x], h, _, hs => exact h.not_one (hs x List.mem_cons_self) rfl
  | [a, b, c], h, hp, hs => exact h.not_three hp hs rfl
  | [a, b], h, hp, hs =>
    obtain ⟨σ, hσ, e⟩ := numbering hx h₇ hp hs
    exact not_two h hσ (by rw [e 0 a rfl, e 1 b rfl])
  | a :: b :: c :: d :: p, h, hp, hs =>
    obtain ⟨σ, hσ, e⟩ := numbering hx h₇ hp hs
    refine not_four h hσ fun i hi => ?_
    have hl : i < (a :: b :: c :: d :: p).length := Nat.lt_of_lt_of_le hi (Nat.le_add_left ..)
    exact e i _ (List.getElem?_eq_getElem hl) ▸ List.getElem_mem hl
where
  /-- Names for the letters, those of `p` first. -/
  numbering {p : List α} (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (hp : p.Nodup) (hs : ∀ x ∈ p, x ∈ xs) :
      ∃ σ : Nat → α, Seven σ xs ∧ ∀ i a, p[i]? = some a → σ i = a := by
    match xs, h₇ with
    | x₀ :: xs, h₇ =>
      let zs := p ++ (x₀ :: xs).filter fun x => !decide (x ∈ p)
      have hz : zs.Nodup := List.nodup_append.mpr ⟨hp, hx.sublist List.filter_sublist, fun x hx y hy e => by
        have := (List.mem_filter.mp hy).2
        rw [decide_eq_true (e ▸ hx)] at this; cases this⟩
      have hl : 7 ≤ zs.length := Nat.le_trans h₇ (length_le_of_nodup hx fun x hx => by
        by_cases h : x ∈ p
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx, by rw [decide_eq_false h]; rfl⟩))
      refine ⟨fun i => zs.getD i x₀, ⟨fun i hi j hj e => ?_, fun i hi => ?_⟩, fun i a h => ?_⟩
      · have hi := Nat.lt_of_lt_of_le hi hl
        have hj := Nat.lt_of_lt_of_le hj hl
        rw [← List.getElem_eq_getD (h := hi), ← List.getElem_eq_getD (h := hj)] at e
        exact hz.getElem_inj.mp e
      · rw [← List.getElem_eq_getD (h := Nat.lt_of_lt_of_le hi hl)]
        exact (List.mem_append.mp (List.getElem_mem _)).elim (hs _) fun h => (List.mem_filter.mp h).1
      · have := (List.getElem?_append_left (l₂ := (x₀ :: xs).filter fun x => !decide (x ∈ p))
          (List.getElem?_eq_some_iff.mp h).1).trans h
        show zs.getD i x₀ = a
        rw [List.getD_eq_getElem?_getD, this]; rfl

/-- **With seven fields or more, no table without repeated tails has the extra lists `p` and `[]` with `p` absent.** Nothing
is assumed about `p`, and that `[]` is a tail follows. -/
theorem empty_void {ws : List (List α)} (S : Rest.Surplus ws xs [p, []]) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length)
    (hd : ws.Nodup) (hp : p.Nodup ∧ ∀ x ∈ p, x ∈ xs) : p ∈ ws :=
  Decidable.byContradiction fun a =>
    no_lone (lone_of S hx (fun e => by rw [e] at h₇; cases h₇) hd hp a) hx h₇ hp.1 hp.2

/-- **So with two tails too many, one can go or both extra lists are absent and not empty.** This is `TwoMore.cases` of step
REP100 without its last case. -/
theorem both_absent {ws : List (List α)} {q : List α} (h : Rest.TwoMore ws xs) (S : Rest.Surplus ws xs [p, q])
    (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (hp : p.Nodup ∧ ∀ x ∈ p, x ∈ xs) (hq : q.Nodup ∧ ∀ x ∈ q, x ∈ xs) :
    (∃ v ∈ ws, (v = p ∨ v = q) ∧ Extra.OneMore (ws.erase v) xs) ∨
      ws.Nodup ∧ p ∉ ws ∧ q ∉ ws ∧ p ≠ [] ∧ q ≠ [] := by
  have S' : Rest.Surplus ws xs [q, p] :=
    ⟨S.nodup, S.over, fun m hm => (S.all m hm).trans ((List.Perm.swap ..).append_right _)⟩
  rcases h.cases S hx (Nat.le_trans (by decide) h₇) with h | ⟨_, hd, h | ⟨rfl, a, _⟩ | ⟨rfl, a, _⟩⟩
  · exact .inl h
  · exact .inr ⟨hd, h⟩
  · exact (a (empty_void S' hx h₇ hd hq)).elim
  · exact (a (empty_void S hx h₇ hd hp)).elim

end Table

open Extra (clean) in
/-- **1,959 tails for seven fields, whatever they are**: without repetitions they are different, and two lists that aren't
empty and are no tails account for the surplus. By step REP89 no tail can be left out. -/
theorem seven {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) (hl : ws.length = 1959) :
    ∃ p q : List (Fin 7), Rest.Surplus (ws.map (clean (digits 7))) (digits 7) [p, q] ∧ (ws.map (clean (digits 7))).Nodup ∧
      p ∉ ws.map (clean (digits 7)) ∧ q ∉ ws.map (clean (digits 7)) ∧ p ≠ [] ∧ q ≠ [] := by
  have hn : (digits 7).Nodup := List.nodup_finRange 7
  have two := Rest.clean_twoMore h (hl.trans (by rw [show (digits 7).length = 7 by decide, REP62Six.low_seven]))
  obtain ⟨S, hp, hq⟩ := two.surplus hn (by decide)
  rcases both_absent two S hn (by decide) hp hq with ⟨_, _, _, O⟩ | ⟨hd, a, b, c, d⟩
  · have := REP89Join.two_more hn (by decide) List.mem_finRange O.passes
    rw [O.size, show (digits 7).length = 7 by decide, REP62Six.low_seven] at this
    exact absurd this (by decide)
  · exact ⟨_, _, S, hd, a, b, c, d⟩

/-! ## Controls -/

/-- **Two agree in 90 cases**, so `no_two` isn't empty. -/
theorem two_left : ((side 0).flatMap fun s => (side 1).filter fun t => !clash s t).length = 90 := by decide +kernel

/-- **Three agree in twelve**, so three letters need `Lone.not_three`. -/
theorem three_left : ((side 0).flatMap fun s => ((side 1).filter fun t => !clash s t).flatMap fun t =>
    (side 2).filter fun u => !(clash s u || clash t u)).length = 12 := by decide +kernel

attribute [-instance] Fin.instLinearOrderPackage in
/-- **For five fields there is such a table** (step REP100), so seven can't be replaced by five. -/
theorem five : let ws := REP100Cases.emptyTable
    Rest.Surplus ws (digits 5) [[0, 1, 2, 3, 4], []] ∧ ws.Nodup ∧ [0, 1, 2, 3, 4] ∉ ws :=
  ⟨⟨by decide +kernel, by decide +kernel, (by decide +kernel : Support.Glued _ _ _)⟩, by decide +kernel, by decide +kernel⟩

attribute [-instance] Fin.instLinearOrderPackage in
/-- **For four fields `p` can have two letters.** `Lone.not_middle` then excludes some words only. -/
theorem four : let ws : List (List (Fin 4)) := [[], [0], [1], [2], [3], [1, 0], [0, 1, 2], [0, 1, 3], [2, 0, 1], [2, 0, 3],
      [2, 1, 3], [3, 0, 1], [3, 0, 2], [3, 1, 2], [0, 3, 2, 1], [1, 0, 2, 3], [1, 3, 2, 0], [2, 3, 1, 0]]
    Rest.Surplus ws (digits 4) [[0, 1], []] ∧ ws.Nodup ∧ [0, 1] ∉ ws :=
  ⟨⟨by decide +kernel, by decide +kernel, (by decide +kernel : Support.Glued _ _ _)⟩, by decide +kernel, by decide +kernel⟩

attribute [-instance] Fin.instLinearOrderPackage in
/-- **Absence is needed in `Lone.not_three`**: here `p` is a tail and has three letters. -/
theorem present : let ws : List (List (Fin 3)) := [[], [0], [1], [2], [0, 1, 2], [2, 1, 0], [1, 0, 2]]
    Rest.Surplus ws (digits 3) [[1, 0, 2], []] ∧ ws.Nodup ∧ [1, 0, 2] ∈ ws :=
  ⟨⟨by decide +kernel, by decide +kernel, (by decide +kernel : Support.Glued _ _ _)⟩, by decide +kernel, by decide +kernel⟩

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.two_front' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bij.two_front
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Surplus.lone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bij.Surplus.lone
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.lone_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bij.lone_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Lone.face' depends on axioms: [propext] -/
#guard_msgs in #print axioms Bij.Lone.face
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Lone.single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bij.Lone.single
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Lone.split_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms Bij.Lone.split_one
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Lone.from_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bij.Lone.from_one
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Lone.from_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bij.Lone.from_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Lone.from_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bij.Lone.from_three
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Lone.not_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bij.Lone.not_one
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Lone.no_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bij.Lone.no_pair
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Lone.not_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bij.Lone.not_three
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Lone.not_middle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bij.Lone.not_middle
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Fam.turned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bij.Fam.turned
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Fam.middle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Bij.Fam.middle
/-- info: 'Cleap.Tests.REP111Empty.code_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms code_eq
/-- info: 'Cleap.Tests.REP111Empty.marks_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms marks_bit
/-- info: 'Cleap.Tests.REP111Empty.marks_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms marks_word
/-- info: 'Cleap.Tests.REP111Empty.mem_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_once
/-- info: 'Cleap.Tests.REP111Empty.kinds_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms kinds_count
/-- info: 'Cleap.Tests.REP111Empty.triples_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms triples_small
/-- info: 'Cleap.Tests.REP111Empty.no_two' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_two
/-- info: 'Cleap.Tests.REP111Empty.no_four' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_four
/-- info: 'Cleap.Tests.REP111Empty.others_small' depends on axioms: [propext] -/
#guard_msgs in #print axioms others_small
/-- info: 'Cleap.Tests.REP111Empty.others_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms others_map
/-- info: 'Cleap.Tests.REP111Empty.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms agree
/-- info: 'Cleap.Tests.REP111Empty.skip_lt' does not depend on any axioms -/
#guard_msgs in #print axioms skip_lt
/-- info: 'Cleap.Tests.REP111Empty.skip_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms skip_ne
/-- info: 'Cleap.Tests.REP111Empty.skip_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms skip_inj
/-- info: 'Cleap.Tests.REP111Empty.real_small' depends on axioms: [propext] -/
#guard_msgs in #print axioms real_small
/-- info: 'Cleap.Tests.REP111Empty.real_back' depends on axioms: [propext] -/
#guard_msgs in #print axioms real_back
/-- info: 'Cleap.Tests.REP111Empty.some_side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms some_side
/-- info: 'Cleap.Tests.REP111Empty.word_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms word_of
/-- info: 'Cleap.Tests.REP111Empty.of_or' does not depend on any axioms -/
#guard_msgs in #print axioms of_or
/-- info: 'Cleap.Tests.REP111Empty.not_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_four
/-- info: 'Cleap.Tests.REP111Empty.not_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_two
/-- info: 'Cleap.Tests.REP111Empty.no_lone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_lone
/-- info: 'Cleap.Tests.REP111Empty.empty_void' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms empty_void
/-- info: 'Cleap.Tests.REP111Empty.both_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms both_absent
/-- info: 'Cleap.Tests.REP111Empty.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven
/-- info: 'Cleap.Tests.REP111Empty.two_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms two_left
/-- info: 'Cleap.Tests.REP111Empty.three_left' depends on axioms: [propext] -/
#guard_msgs in #print axioms three_left
/-- info: 'Cleap.Tests.REP111Empty.five' depends on axioms: [propext] -/
#guard_msgs in #print axioms five
/-- info: 'Cleap.Tests.REP111Empty.four' depends on axioms: [propext] -/
#guard_msgs in #print axioms four
/-- info: 'Cleap.Tests.REP111Empty.present' depends on axioms: [propext] -/
#guard_msgs in #print axioms present

end Cleap.Tests.REP111Empty
