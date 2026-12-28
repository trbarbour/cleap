import Cleap.Bridge.REP141Faces
import Cleap.Tests.REP109Seven
import Cleap.Tests.REP110Three
import Cleap.Tests.REP111Empty

/-!
# Cleap.Tests.REP141Sizes: how long three extra lists can be (step REP141)

doc/TASK-LEAN-AFTER-1258.md; results in doc/reports/REPORT-REP141.md. This module uses `Cleap.Bridge.REP141Faces` as another study
would. A table for seven fields has three tails too many, and three lists account for them. That these lists exist is a premise.

* **All three are absent** (`Absent₃`). `few`: at most four fields are in all three. `total`: together they have 18 fields or
  less. `lone_four`: a list that is alone in some face has four fields or more.
* **`not_same`**: no two of them have the same three fields. With three fields and no others, three lists are possible
  (`three_alone`), but not with a fourth field (`four_none`).
* **`three_sizes`**: if one has three fields, no other field is in both others, each of these has another field, and together they
  have ten fields or less. **`two_threes`**: if two have three fields, the third has five or less.
* **`sizes`**: 23 triples of lengths are left, of 35.
* **One is empty** (`With₀`). **`common_three`**: the other two have at most three common fields. **`empty_three`**: if one has
  three fields, the other one has no others. **`empty_sizes`**: ten fields or less together.
* Controls for five fields, with 68 tails: `same_five`, `outside_five` and `common_five` are tables for which `not_same`,
  `three_sizes` and `common_three` fail. So each of these needs more fields.
-/

namespace Cleap.Tests.REP141

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Pairs (contexts asked threes named name name_list name_inj none_of)
open Absent (Word)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Three lists with the same three fields -/

/-- **With a fourth field there is no table**, whatever the order of the fields in the three lists. The kernel tries all choices
for the demands of the three lists. -/
theorem four_none : ∀ q ∈ threes, ∀ r ∈ threes, contexts (List.range 4) [[0, 1, 2], q, r] [[0, 1, 2], q, r]
    (asked (List.range 4) [[0, 1, 2], q, r]) [[[]]] = [] := by decide +kernel

/-- **Three absent lists don't have the same three fields**, if there is a fourth one. -/
theorem not_all_same {ws : List Word} {xs p q r : List Nat} (S : Lacks ws [p, q, r] xs) (hp : p.Nodup) (hq : q.Nodup)
    (hr : r.Nodup) (op : ∀ x ∈ p, x ∈ xs) (h₃ : p.length = 3) (sq : ∀ x, x ∈ p ↔ x ∈ q) (sr : ∀ x, x ∈ p ↔ x ∈ r) {y : Nat}
    (hy : y ∈ xs) (no : y ∉ p) : False := by
  have hz : (p ++ [y]).Nodup := List.nodup_append.mpr ⟨hp, List.pairwise_singleton _ _, fun x hx z hz e =>
    no (List.mem_singleton.mp hz ▸ e ▸ hx)⟩
  have N := named (S.within (ys := p ++ [y]) fun x hx => (List.mem_append.mp hx).elim (op x) fun h =>
    List.mem_singleton.mp h ▸ hy) hz fun _ => Iff.rfl
  have inj := name_inj (q := p ++ [y])
  have e : (p ++ [y]).map (name (p ++ [y])) = [0, 1, 2] ++ [3] := (name_list hz).trans (by
    rw [List.length_append, h₃]; rfl)
  rw [List.map_append] at e
  have e := (List.append_inj e (by rw [List.length_map, h₃]; rfl)).1
  have other {a : List Nat} (ha : a.Nodup) (s : ∀ x, x ∈ p ↔ x ∈ a) : a.map (name (p ++ [y])) ∈ threes ∧
      (a.map (name (p ++ [y]))).Nodup ∧ ∀ x ∈ a.map (name (p ++ [y])), x ∈ List.range 4 := by
    have d : (a.map (name (p ++ [y]))).Nodup := nodup_map ha fun x _ z _ => inj x z
    have mem : ∀ x ∈ a.map (name (p ++ [y])), x ∈ [0, 1, 2] := fun x hx => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      exact e ▸ List.mem_map_of_mem ((s z).mpr hz)
    have len : (a.map (name (p ++ [y]))).length = 3 := (List.length_map _).trans
      ((Absent.perm_of ha hp fun x => (s x).symm).length_eq.trans h₃)
    exact ⟨List.mem_filter.mpr ⟨mem_seqs_of d mem (Nat.le_of_eq len), by rw [len]; rfl⟩, d,
      fun x hx => (by decide : ∀ x ∈ [0, 1, 2], x ∈ List.range 4) x (mem x hx)⟩
  rw [List.length_append, h₃] at N
  obtain ⟨q₁, q₂⟩ := other hq sq
  obtain ⟨r₁, r₂⟩ := other hr sr
  rw [show [p, q, r].map (List.map (name (p ++ [y]))) = [p.map (name (p ++ [y])), q.map (name (p ++ [y])),
    r.map (name (p ++ [y]))] from rfl, e] at N
  refine none_of N ?_ ⟨List.pairwise_singleton _ _, fun v hv => List.mem_singleton.mp hv ▸ N.empty⟩ (four_none _ q₁ _ r₁)
  exact List.forall_mem_cons.mpr ⟨⟨by decide, (by decide : ∀ x ∈ [0, 1, 2], x ∈ List.range 4)⟩, List.forall_mem_cons.mpr ⟨q₂, List.forall_mem_cons.mpr ⟨r₂, nofun⟩⟩⟩

/-! ## Three absent lists and seven fields -/

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q r : List α}

theorem face_length (hx : xs.Nodup) (all : ∀ x, x ∈ xs) (x : α) : (without x xs).length + 1 = xs.length :=
  without_length hx (all x)

/-- **At most four fields are in all three** (step REP94). -/
theorem few (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) :
    (xs.filter fun x => (left x [p, q, r]).isEmpty).length ≤ 4 := by
  refine REP94.four hx h₇ all (ws := ws) (hx.sublist List.filter_sublist) fun x hm => ?_
  have e := List.isEmpty_iff.mp (List.mem_filter.mp hm).2
  have F := h.surplus.face hx (fun a ha => (h.clean a ha).2) x
  rw [e] at F
  exact (tight_iff_none (hx.sublist List.filter_sublist) (show 2 ≤ (without x xs).length by have := face_length hx all x; omega)).mpr
    ⟨F, mem_keep.mpr ⟨h.empty, nofun⟩⟩

/-- **Together they have 18 fields or less**: three or more of the seven faces have a list. -/
theorem total (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) :
    p.length + q.length + r.length ≤ 18 := by
  have a := left_total hx (rs := [p, q, r]) h.clean
  have b := few h hx h₇ all
  have c : ∀ ys : List α, ys.length ≤ (ys.map fun x => (left x [p, q, r]).length).sum +
      (ys.filter fun x => (left x [p, q, r]).isEmpty).length := fun ys => by
    induction ys with
    | nil => exact Nat.le_refl 0
    | cons y ys ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
      cases left y [p, q, r] with
      | nil => rw [List.isEmpty_nil, ite_eq_left rfl, List.length_cons, List.length_nil]; omega
      | cons _ _ => rw [List.isEmpty_cons, ite_eq_right Bool.false_ne_true, List.length_cons]; omega
  have c := c xs
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at a
  omega

/-- **A list that is alone in some face has four fields or more** (step REP95). -/
theorem lone_four (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (all : ∀ x, x ∈ xs) {x : α} {a : List α}
    (e : left x [p, q, r] = [a]) : 4 ≤ a.length := by
  have L := h.at_ hx x
  rw [e] at L
  have ha := mem_left.mp (e ▸ List.mem_cons_self : a ∈ left x [p, q, r])
  have c := h.clean a ha.1
  exact REP109Seven.four_fields (fun a b => Absent.pos_inj (all a) (all b)) (hx.sublist List.filter_sublist)
    (show 6 ≤ (without x xs).length by have := face_length hx all x; omega) c.1
    (fun y hy => mem_without.mpr ⟨c.2 y hy, fun (e : y = x) => ha.2 (e ▸ hy)⟩)
    (Lacks.single.mp L)

/-- **No two of the lists have the same three fields.** If the third has another field, this is step REP110 for the face without
it. If not, all three have the same fields. -/
theorem not_same (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (all : ∀ x, x ∈ xs) (h₃ : p.length = 3) :
    ¬ ∀ x, x ∈ p ↔ x ∈ q := fun same => by
  have mp : p ∈ [p, q, r] := .head _
  have mq : q ∈ [p, q, r] := .tail _ (.head _)
  have mr : r ∈ [p, q, r] := .tail _ (.tail _ (.head _))
  let f (x : α) : Nat := Absent.pos x xs
  have hf : ∀ x y, f x = f y → x = y := fun x y => Absent.pos_inj (all x) (all y)
  have mem {a : List α} {x : α} : f x ∈ a.map f ↔ x ∈ a :=
    ⟨fun h => by obtain ⟨y, hy, e⟩ := List.mem_map.mp h; exact hf _ _ e ▸ hy, List.mem_map_of_mem⟩
  have like {a b : List α} (s : ∀ x, x ∈ a ↔ x ∈ b) : ∀ y, y ∈ a.map f ↔ y ∈ b.map f := fun y => by
    rw [List.mem_map, List.mem_map]
    exact exists_congr fun x => and_congr_left' (s x)
  have nd {a : List α} (ha : a.Nodup) : (a.map f).Nodup := nodup_map ha fun x _ y _ => hf x y
  by_cases c : ∃ x ∈ r, x ∉ p
  · obtain ⟨x, hr, hp⟩ := c
    have L := h.at_ hx x
    rw [left_cons_of hp, left_cons_of fun a => hp ((same x).mpr a), left_cons_not hr] at L
    refine REP110.not_same_three (nd (hx.sublist List.filter_sublist)) ?_ (L.map hf) (nd (h.clean p mp).1) (nd (h.clean q mq).1)
      (fun y hy => ?_) ((List.length_map _).trans h₃) (like same)
    · rw [List.length_map]; have := face_length hx all x; exact show 6 ≤ (without x xs).length by omega
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact mem.mpr (mem_without.mpr ⟨all z, fun e => hp (e ▸ hz)⟩)
  · have sub : ∀ x ∈ r, x ∈ p := fun x hx => Decidable.byContradiction fun no => c ⟨x, hx, no⟩
    have sr := same_fields (h.clean r mr).1 sub (h₃ ▸ h.three hx mr)
    obtain ⟨y, hy, no⟩ := Extra.another (few := p) hx (by omega)
    exact not_all_same ((h.surplus |> fun S => Lacks.of_surplus S hx h.empty h.distinct h.absent).map hf) (nd (h.clean p mp).1)
      (nd (h.clean q mq).1) (nd (h.clean r mr).1) (fun y hy => by
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
        exact List.mem_map_of_mem (all z)) ((List.length_map _).trans h₃) (like same) (like sr) (List.mem_map_of_mem hy)
      fun a => no (mem.mp a)

/-- **One list has three fields.** Then a field of both others is one of these three (`sub`), each of the others has a field that
isn't one of them, and together they have at most three fields more than there are. -/
theorem three_sizes (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (all : ∀ x, x ∈ xs) (h₃ : p.length = 3) :
    (∀ x ∈ q, x ∈ r → x ∈ p) ∧ (∃ x ∈ q, x ∉ p) ∧ (∃ x ∈ r, x ∉ p) ∧ q.length + r.length ≤ xs.length + 3 := by
  have mq : q ∈ [p, q, r] := .tail _ (.head _)
  have mr : r ∈ [p, q, r] := .tail _ (.tail _ (.head _))
  have sub : ∀ x ∈ q, x ∈ r → x ∈ p := fun x hq hr => Decidable.byContradiction fun no => by
    have := lone_four h hx h₇ all (x := x) (a := p) (by rw [left_cons_of no, left_cons_not hq, left_cons_not hr]; rfl)
    omega
  have out {a b : List α} (H : Absent₃ ws xs p a b) : ∃ x ∈ a, x ∉ p := Decidable.byContradiction fun no => by
    have ma : a ∈ [p, a, b] := .tail _ (.head _)
    have s : ∀ x ∈ a, x ∈ p := fun x hx => Decidable.byContradiction fun n => no ⟨x, hx, n⟩
    exact not_same H hx h₇ all h₃ (same_fields (H.clean a ma).1 s (h₃ ▸ H.three hx ma))
  have u := union_two (h.clean q mq).1 (h.clean r mr).1 (h.clean q mq).2 (h.clean r mr).2 sub
  exact ⟨sub, out h, out (h.perm (.cons _ (.swap ..))), h₃ ▸ u⟩

/-- **Two lists have three fields.** Then they have one or two in common, and the third has at most one more than twice as many. -/
theorem two_threes (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h₃ : p.length = 3)
    (h₃' : q.length = 3) : (common p q).length ∈ [1, 2] ∧ r.length ≤ 1 + 2 * (common p q).length := by
  have mp : p ∈ [p, q, r] := .head _
  have mq : q ∈ [p, q, r] := .tail _ (.head _)
  have mr : r ∈ [p, q, r] := .tail _ (.tail _ (.head _))
  have a := (three_sizes h hx (by omega) all h₃).1
  have b := (three_sizes h.swap hx (by omega) all h₃').1
  have u := union_three (h.clean p mp).1 (h.clean q mq).1 (h.clean r mr).1 (h.clean p mp).2 (h.clean q mq).2 (h.clean r mr).2
    fun x hr => (·.elim (fun hp => ⟨hp, b x hp hr⟩) fun hq => ⟨a x hq hr, hq⟩)
  have t := h.three hx mr
  have c : (common p q).length ≤ 2 := Nat.le_of_not_lt fun c => by
    have s : ∀ x ∈ common p q, x ∈ q := fun x hx => (mem_common.mp hx).2
    have s' := same_fields (p := q) ((h.clean p mp).1.sublist List.filter_sublist) s (h₃' ▸ c)
    obtain ⟨x, hx, no⟩ := (three_sizes h hx (by omega) all h₃).2.1
    exact no (mem_common.mp ((s' x).mp hx)).1
  have c' : (common p q).length = 1 ∨ (common p q).length = 2 := by omega
  exact ⟨by rcases c' with e | e <;> rw [e] <;> decide, by omega⟩

/-- The lengths that are left, the longest first. -/
def sizeList : List (Nat × Nat × Nat) := [
  (3, 3, 3), (4, 3, 3), (5, 3, 3),
  (4, 4, 3), (5, 4, 3), (6, 4, 3), (5, 5, 3),
  (4, 4, 4), (5, 4, 4), (6, 4, 4), (7, 4, 4), (5, 5, 4), (6, 5, 4), (7, 5, 4), (6, 6, 4), (7, 6, 4), (7, 7, 4),
  (5, 5, 5), (6, 5, 5), (7, 5, 5), (6, 6, 5), (7, 6, 5), (6, 6, 6)]

/-- **The lengths of three absent lists**, if the longest comes first. -/
theorem sizes (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (pq : q.length ≤ p.length)
    (qr : r.length ≤ q.length) : (p.length, q.length, r.length) ∈ sizeList := by
  have mp : p ∈ [p, q, r] := .head _
  have mr : r ∈ [p, q, r] := .tail _ (.tail _ (.head _))
  have t := total h hx h₇ all
  have l := h.three hx mr
  have u := length_le_of_nodup (h.clean p mp).1 (h.clean p mp).2
  have a : r.length = 3 → p.length + q.length ≤ 10 := fun e => by
    have := (three_sizes h.turn.turn hx (by omega) all e).2.2.2
    omega
  have b : r.length = 3 → q.length = 3 → p.length ≤ 5 := fun e e' => by
    obtain ⟨c, d⟩ := two_threes h.turn hx h₇ all e' e
    have : (common q r).length ≤ 2 := by
      rcases List.mem_cons.mp c with e | c
      · omega
      · have := List.mem_singleton.mp c; omega
    omega
  have key : ∀ k ∈ List.range 8, ∀ j ∈ List.range 8, ∀ i ∈ List.range 8, 3 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k + j + i ≤ 18 ∧ (i = 3 → k + j ≤ 10) ∧ (i = 3 → j = 3 → k ≤ 5) →
      sizeList.contains (k, j, i) = true := by decide +kernel
  exact List.contains_iff_mem.mp (key _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega)) _
    (List.mem_range.mpr (by omega)) ⟨l, qr, pq, t, a, b⟩)

end

/-! ## One of the lists is empty -/

section
open Bij Reuse REP111Six REP111Empty
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q c : List α} {F : List α → Prop} {σ : Nat → α}

/-- Without any one letter of `c` the words are a bijective table without the empty word. Step REP111 has this for the letters
of one absent word. Its proofs are repeated here for any letters, as they use nothing else. -/
def Middles (c xs : List α) (F : List α → Prop) : Prop := ∀ x ∈ c, Fam (without x xs) fun w => F w ∧ x ∉ w

/-- **What is true of one table never clashes.** -/
theorem agree (G : Middles c xs F) {x y : Nat} (hy : σ y ∈ c) {s t : Nat × Nat} (hs : True' F σ x s)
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
    refine (G _ hy).middle ⟨fw, nw⟩ ⟨(hv v mv).2.1, fun h => nw ?_⟩ hm
    obtain ⟨z, hz, e⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨z, hin z hz, e⟩

/-- **Without a letter of `c`, one of the 90 arrangements is true of the table.** -/
theorem some_side (G : Middles c xs F) (hσ : Seven σ xs) {x : Nat} (h₇ : x < 7) (hx : σ x ∈ c)
    (no : ∀ s ∈ side x, ¬ True' F σ x s) : False := by
  have lt {i : Nat} (hi : i ∈ List.range 6) : i < 6 := List.mem_range.mp hi
  have T := (G _ hx).onto (σ := fun i => σ (skip x i)) (ys := List.range 6)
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
      rwa [Reuse.named, Bool.cond_true, List.map_reverse, List.reverse_reverse] at this
  -- The names as a list.
  have hn : (List.range 6).map τ ∈ names := by
    have hd := nodup_map (nodup_range 6) hτ.inj
    refine List.mem_filter.mpr ⟨mem_seqs_of hd (fun y hy => ?_) (Nat.le_of_eq (List.length_map _)), rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact hτ.sub i hi
  have he : REP111Empty.under ((List.range 6).map τ) = real.map (List.map τ) := by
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

/-- **So `c` doesn't have four letters or more.** -/
theorem not_four (G : Middles c xs F) (hσ : Seven σ xs) (hp : ∀ i, i < 4 → σ i ∈ c) : False := by
  refine some_side G hσ (x := 0) (by decide) (hp 0 (by decide)) fun s hs ts => ?_
  refine some_side G hσ (x := 1) (by decide) (hp 1 (by decide)) fun t ht tt => ?_
  refine some_side G hσ (x := 2) (by decide) (hp 2 (by decide)) fun u hu tu => ?_
  refine some_side G hσ (x := 3) (by decide) (hp 3 (by decide)) fun v hv tv => ?_
  have c₁ {s} (ts : True' F σ 0 s) := agree G (hp 1 (by decide)) ts tt
  have a := of_or (List.all_eq_true.mp (List.all_eq_true.mp no_four s hs) t ht) (agree G (hp 1 (by decide)) ts tt)
  have a := of_or (List.all_eq_true.mp a u hu) (agree G (hp 2 (by decide)) ts tu)
  have a := of_or a (agree G (hp 2 (by decide)) tt tu)
  have a := of_or (List.all_eq_true.mp a v hv) (agree G (hp 3 (by decide)) ts tv)
  have a := of_or a (agree G (hp 3 (by decide)) tt tv)
  exact Bool.noConfusion (a.symm.trans (agree G (hp 3 (by decide)) tu tv))

/-- Names for the letters, those of `p` first. -/
theorem numbering {p : List α} (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (hp : p.Nodup) (hs : ∀ x ∈ p, x ∈ xs) :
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

/-- **The two other lists have at most three common fields.** Without any of these the words are a bijective table, and the
arrangements of step REP111 agree for three fields at most. -/
theorem common_three (h : With₀ ws xs p q) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) : (common p q).length ≤ 3 :=
  Nat.le_of_not_lt fun l => by
    have cp := h.clean p List.mem_cons_self
    have G : Middles (common p q) xs fun w => w ∈ ws ∧ w ≠ [] := fun x hx' => by
      obtain ⟨a, b⟩ := mem_common.mp hx'
      refine h.fam hx a b fun e => ?_
      have := without_length hx (cp.2 x a)
      rw [e, List.length_nil] at this
      omega
    obtain ⟨σ, hσ, e⟩ := numbering hx h₇ (cp.1.sublist (List.filter_sublist : (common p q).Sublist p)) fun x hx =>
      cp.2 x (mem_common.mp hx).1
    refine not_four G hσ fun i hi => ?_
    have hl : i < (common p q).length := Nat.lt_of_lt_of_le hi l
    exact e i _ (List.getElem?_eq_getElem hl) ▸ List.getElem_mem hl

/-- **If one has three fields, the other one has no others.** -/
theorem empty_three (h : With₀ ws xs p q) (hx : xs.Nodup) (h₂ : 2 ≤ xs.length) (h₃ : p.length = 3) : ∀ x ∈ q, x ∈ p :=
  h.three hx h₂ h₃

/-- **The lengths**: two or more each, and at most three fields more than there are together. If one has three fields, the other
one has at most three. -/
theorem empty_sizes (h : With₀ ws xs p q) (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) : 2 ≤ p.length ∧ 2 ≤ q.length ∧
    p.length + q.length ≤ xs.length + 3 ∧ (p.length = 3 → q.length ≤ 3) := by
  have h₀ : xs ≠ [] := fun e => by rw [e] at h₇; cases h₇
  have cp := h.clean p List.mem_cons_self
  have cq := h.clean q (List.mem_cons_of_mem _ List.mem_cons_self)
  have a := common_room cp.1 cq.1 cp.2 cq.2
  have b := common_three h hx h₇
  exact ⟨h.two hx h₀, h.swap.two hx h₀, by omega, fun e =>
    e ▸ length_le_of_nodup cq.1 (empty_three h hx (Nat.le_trans (by decide) h₇) e)⟩

end

/-! ## Tables without the restrictions -/

/-- A number with the digits 1 to 5 as a tail. -/
def spell : Nat → Nat → List (Fin 5) → List (Fin 5)
  | 0, _, w => w
  | k + 1, n, w => if n = 0 then w else spell k (n / 10) (⟨(n % 10 - 1) % 5, Nat.mod_lt _ (by decide)⟩ :: w)

def table (l : List Nat) : List (List (Fin 5)) := l.map (spell 5 · [])

/-- What is counted: `rs` accounts for the surplus of `ws`. -/
def counts {n : Nat} (ws rs : List (List (Fin n))) : Bool := decide ws.Nodup && (ws.all fun w => decide w.Nodup) &&
  (digits n).all fun m => Support.sameBag (ws.map (without m)) (rs.map (without m) ++ Extra.targets (digits n) m)

theorem counts_iff {n : Nat} {ws rs : List (List (Fin n))} (h : counts ws rs = true) : ws.Nodup ∧ Surplus ws (digits n) rs := by
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true h₁, fun w hw => of_decide_eq_true (List.all_eq_true.mp h₂ w hw), fun _ _ x _ => List.mem_finRange x,
    fun m hm => Support.sameBag_iff.mp (List.all_eq_true.mp h₃ m hm)⟩

theorem shown {n : Nat} {ws : List (List (Fin n))} {p q r : List (Fin n)} (h : counts ws [p, q, r] = true) (ho : [] ∈ ws)
    (hd : ∀ a ∈ [p, q, r], a.Nodup) (ha : ∀ a ∈ [p, q, r], a ∉ ws) : Absent₃ ws (digits n) p q r :=
  ⟨(counts_iff h).2, ho, (counts_iff h).1, fun a h => ⟨hd a h, fun x _ => List.mem_finRange x⟩, ha⟩

theorem shown₀ {n : Nat} {ws : List (List (Fin n))} {p q : List (Fin n)} (h : counts ws [p, q, []] = true)
    (hd : ∀ a ∈ [p, q], a.Nodup) (ha : p ∉ ws ∧ q ∉ ws) : With₀ ws (digits n) p q :=
  ⟨(counts_iff h).2, (counts_iff h).1, fun a h => ⟨hd a h, fun x _ => List.mem_finRange x⟩, ha⟩

/- A SAT solver found the tables, with scripts/rep141/tables.py. Nothing here depends on that. -/

/-- **Three fields and no others**: here three absent lists can have the same three fields. -/
theorem three_alone : let ws : List (List (Fin 3)) := [[], [0, 1], [0, 2], [1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1]]
    Absent₃ ws (digits 3) [0, 1, 2] [0, 1, 2] [2, 1, 0] :=
  shown (by decide +kernel) (by decide) (by decide) (by decide)

def sameTable : List (List (Fin 5)) := table [
  0, 12, 14, 15, 24, 31, 32, 34, 35, 52, 54, 132, 142, 213, 231, 241, 251, 253, 413, 423, 425, 451, 453, 513, 1234,
  1235, 1243, 1245, 1435, 1523, 1534, 2154, 2354, 3214, 3215, 3245, 3415, 3421, 3514, 3521, 4152, 4312, 4352, 5124,
  5243, 5312, 5342, 5421, 5431, 13254, 13452, 15432, 21453, 23451, 24315, 25314, 25413, 31425, 31524, 35412, 41253,
  42135, 43251, 45132, 45231, 51423, 52134, 53241]

/-- **Five fields**: two of the lists have the same three. So `not_same` needs more fields. -/
theorem same_five : Absent₃ sameTable (digits 5) [0, 1, 2] [2, 1, 0] [0, 1, 3] :=
  shown (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

def outsideTable : List (List (Fin 5)) := table [
  0, 12, 13, 14, 23, 24, 34, 51, 52, 53, 54, 213, 214, 215, 312, 314, 315, 325, 412, 413, 415, 425, 432, 435, 1234,
  1235, 1245, 1324, 1345, 1423, 1523, 1524, 1534, 2354, 2431, 2453, 2531, 2541, 3421, 3452, 3521, 3541, 4521, 4531,
  5132, 5142, 5143, 5324, 5423, 12543, 13542, 14532, 21435, 23415, 25134, 31425, 32154, 32451, 35124, 41325, 42153,
  42351, 43152, 45123, 52314, 52413, 53412, 54321]

/-- **Five fields**: `0 1 2` is one of the lists, and the field `3` is in both others. So `three_sizes` needs more fields. -/
theorem outside_five : Absent₃ outsideTable (digits 5) [0, 1, 2] [0, 1, 3] [0, 2, 3] :=
  shown (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

def commonTable : List (List (Fin 5)) := table [
  0, 1, 2, 3, 4, 5, 132, 142, 143, 152, 153, 154, 231, 241, 243, 251, 253, 254, 341, 342, 351, 352, 354, 451, 452,
  453, 1234, 1235, 1245, 1345, 2345, 3214, 3215, 4213, 4215, 4312, 4315, 4325, 5213, 5214, 5312, 5314, 5324, 5412,
  5413, 5423, 12435, 12534, 13245, 13542, 14523, 21345, 21543, 23415, 23514, 24513, 31425, 31524, 32541, 34512, 41235,
  41532, 42531, 43521, 51234, 51432, 52431, 53421]

/-- **Five fields**: one list is empty, and the others have all five fields. So `common_three` needs more fields. -/
theorem common_five : With₀ commonTable (digits 5) [0, 1, 2, 3, 4] [0, 1, 2, 3, 4] :=
  shown₀ (by decide +kernel) (by decide) (by decide +kernel)

/-- **Other lists are refused**, and so is a table without one of its tails. -/
theorem other_lists : counts sameTable [[0, 1, 2], [2, 1, 0], [0, 3, 1]] = false ∧
    counts (sameTable.erase [0, 1]) [[0, 1, 2], [2, 1, 0], [0, 1, 3]] = false := by decide +kernel

end Cleap.Tests.REP141

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.mem_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.mem_left
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.left_cons_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.left_cons_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.left_cons_not' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.left_cons_not
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.keep_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.keep_left
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.face
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.left_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.left_total
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.face_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.face_cases
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Absent₃.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Absent₃.perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Absent₃.turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Absent₃.turn
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Absent₃.swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Absent₃.swap
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Absent₃.at_' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Absent₃.at_
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Absent₃.three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Absent₃.three
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.With₀.swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.With₀.swap
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.With₀.over' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.With₀.over
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.With₀.empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.With₀.empty
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.With₀.two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.With₀.two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.With₀.fam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.With₀.fam
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.With₀.lone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.With₀.lone
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.With₀.three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.With₀.three
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.union_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.union_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.union_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.union_three
/-- info: 'Cleap.Tests.REP141.four_none' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.four_none
/-- info: 'Cleap.Tests.REP141.not_all_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.not_all_same
/-- info: 'Cleap.Tests.REP141.face_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.face_length
/-- info: 'Cleap.Tests.REP141.few' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.few
/-- info: 'Cleap.Tests.REP141.total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.total
/-- info: 'Cleap.Tests.REP141.lone_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.lone_four
/-- info: 'Cleap.Tests.REP141.not_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.not_same
/-- info: 'Cleap.Tests.REP141.three_sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.three_sizes
/-- info: 'Cleap.Tests.REP141.two_threes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.two_threes
/-- info: 'Cleap.Tests.REP141.sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.sizes
/-- info: 'Cleap.Tests.REP141.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.agree
/-- info: 'Cleap.Tests.REP141.some_side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.some_side
/-- info: 'Cleap.Tests.REP141.not_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.not_four
/-- info: 'Cleap.Tests.REP141.numbering' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.numbering
/-- info: 'Cleap.Tests.REP141.common_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.common_three
/-- info: 'Cleap.Tests.REP141.empty_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.empty_three
/-- info: 'Cleap.Tests.REP141.empty_sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.empty_sizes
/-- info: 'Cleap.Tests.REP141.counts_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.counts_iff
/-- info: 'Cleap.Tests.REP141.shown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.shown
/-- info: 'Cleap.Tests.REP141.shown₀' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.shown₀
/-- info: 'Cleap.Tests.REP141.three_alone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.three_alone
/-- info: 'Cleap.Tests.REP141.same_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.same_five
/-- info: 'Cleap.Tests.REP141.outside_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.outside_five
/-- info: 'Cleap.Tests.REP141.common_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.common_five
/-- info: 'Cleap.Tests.REP141.other_lists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP141.other_lists
