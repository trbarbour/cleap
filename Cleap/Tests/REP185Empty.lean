import Cleap.Bridge.REP185Short
import Cleap.Tests.REP175AJoin

/-!
# Cleap.Tests.REP185Empty: one empty list and three absent ones, for seven fields (step REP185)

doc/TASK-LEAN-AFTER-1508.md; doc/REVIEW-LEAN-AFTER-1508.md; results in doc/reports/REPORT-REP185.md. Step REP175A leaves tables with 1,961
tails whose extra lists are the empty one and three absent ones, with 189 patterns. Here more of these are excluded, with the short
arguments of Cleap/Bridge/REP185Short.lean and step REP111's arrangements.

* **`common_two`**: no absent list has two fields that all absent lists have, if another one has four fields or more. Without either of
  the two fields only the empty list is left. Step REP111's arrangements for these two faces have to agree on the five other fields, and
  then they have a letter in the middle that no such table allows.
* **`left`**: the pattern is one of 87 instead of 189. `counts`, `classes`: how many patterns and classes there are after each test, by
  the number of faces with only the empty list. `turned`: the tests don't depend on the order of the lists.
* **`full_two`**: an excluded family, for any names and orders. **`remains`**: step REP175A's join with the shorter list of patterns.
* Controls: `needed`: each test. `four_alone`, `two_differ`: tables that show how sharp the conditions are.
-/

namespace Cleap.Tests.REP185

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.Rest.Lists
open Cleap.Trace.Obs.FieldsEnv.Bij
open Cleap.Tests.REP111Empty (side clash pairs code Small Seven True' word_of of_or)
open Cleap.Tests.REP141 (Middles some_side agree numbering)

set_option maxRecDepth 100000

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs ys : List α} {ss : List (List α)} {a b c : List α}

/-! ## Two fields that all absent lists have -/

/-- Without the axiom of choice, which Lean's own lemma uses. -/
theorem in_erase {γ : Type} [BEq γ] [LawfulBEq γ] {u v : γ} {l : List γ} (hv : v ∈ l) (ne : u ≠ v) (h : u ∈ l) : u ∈ l.erase v :=
  (List.mem_cons.mp ((Extra.take_out hv).mem_iff.mp h)).resolve_left ne

/-- **Two arrangements that agree** have a letter `y` in the middle of both, with a letter `z` such that neither is `p` and they aren't
`q` and `r`. -/
theorem middles : (side 0).all (fun s => (side 1).all fun t => clash s t ||
    (fun yzs => [2, 3, 4, 5, 6].all fun p => pairs.all fun (q, r) => yzs.any fun (y, z) =>
      !Nat.beq y p && !Nat.beq z p && !(Nat.beq y q && Nat.beq z r) && !(Nat.beq y r && Nat.beq z q))
        (pairs.filter fun (y, z) => s.1.testBit (code [1, y, z]) && t.1.testBit (code [z, y, 0]))) = true := by decide +kernel

/-- **No absent list has just two fields that the two others have**, if one of these has four fields or more. -/
theorem common_two (E : Extras ws xs ([] :: [a, b, c])) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₂ : a.length = 2)
    (hb : ∀ x ∈ a, x ∈ b) (hc : ∀ x ∈ a, x ∈ c) (h₃ : 3 ≤ b.length) (h₄ : 4 ≤ c.length) : False := by
  have ca := E.clean a (.tail _ (.head _))
  have cb := E.clean b (.tail _ (.tail _ (.head _)))
  have cc := E.clean c (.tail _ (.tail _ (.tail _ (.head _))))
  match a, h₂ with
  | [x₀, x₁], _ =>
    have out {l few : List α} (hl : l.Nodup) (h : few.length < l.length) : ∃ x ∈ l, x ∉ few := Extra.another hl h
    obtain ⟨p, hp, np⟩ := out cb.1 (few := [x₀, x₁]) (Nat.lt_of_lt_of_le (by exact Nat.lt_succ_self 2) h₃)
    obtain ⟨q, hq, nq⟩ := out cc.1 (few := [x₀, x₁]) (Nat.lt_of_lt_of_le (by exact (by decide : 2 < 4)) h₄)
    obtain ⟨r, hr, nr⟩ := out cc.1 (few := [q, x₀, x₁]) (Nat.lt_of_lt_of_le (by exact (by decide : 3 < 4)) h₄)
    have G : Middles [x₀, x₁] xs fun w => w ∈ ws ∧ w ≠ [] := fun x hm => by
      refine REP175.fam E hx (fun e => ?_) ?_
      · have := without_length hx (ca.2 x hm)
        rw [e, List.length_nil] at this
        omega
      · rw [left_cons_not hm, left_cons_not (hb x hm), left_cons_not (hc x hm)]; rfl
    -- names for all fields, `0` and `1` for the two
    let zs := [x₀, x₁] ++ xs.filter fun x => !decide (x ∈ [x₀, x₁])
    have hz : zs.Nodup := List.nodup_append.mpr ⟨ca.1, hx.sublist List.filter_sublist, fun x hx y hy e => by
      have := (List.mem_filter.mp hy).2
      rw [decide_eq_true (e ▸ hx)] at this; cases this⟩
    have oz : ∀ x ∈ zs, x ∈ xs := fun x hx => (List.mem_append.mp hx).elim (ca.2 x) fun h => (List.mem_filter.mp h).1
    have zo : ∀ x ∈ xs, x ∈ zs := fun x hx => if h : x ∈ [x₀, x₁] then List.mem_append_left _ h else
      List.mem_append_right _ (List.mem_filter.mpr ⟨hx, by rw [decide_eq_false h]; rfl⟩)
    obtain ⟨σ, hσ, e⟩ := numbering hx (Nat.le_of_eq h₇.symm) hz oz
    have e₀ : σ 0 = x₀ := e 0 x₀ rfl
    have e₁ : σ 1 = x₁ := e 1 x₁ rfl
    have name {x : α} (hm : x ∈ xs) (no : x ∉ [x₀, x₁]) : ∃ i ∈ [2, 3, 4, 5, 6], σ i = x := by
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem (zo x hm)
      have s : σ i = x := e i x (by rw [List.getElem?_eq_getElem hi, he])
      have l : i < 7 := Nat.lt_of_lt_of_le hi (h₇ ▸ length_le_of_nodup hz oz)
      match i, l with
      | 0, _ => exact (no (s ▸ e₀ ▸ .head _)).elim
      | 1, _ => exact (no (s ▸ e₁ ▸ .tail _ (.head _))).elim
      | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact ⟨_, by decide, s⟩
    obtain ⟨ip, mp, ep⟩ := name (cb.2 p hp) np
    obtain ⟨iq, mq, eq⟩ := name (cc.2 q hq) nq
    obtain ⟨ir, mr, er⟩ := name (cc.2 r hr) fun h => nr (.tail _ h)
    have qr : iq ≠ ir := fun h => nr (by rw [← er, ← h, eq]; exact .head _)
    have mqr : (iq, ir) ∈ pairs := by
      have : ∀ i ∈ [2, 3, 4, 5, 6], ∀ j ∈ [2, 3, 4, 5, 6], i ≠ j → (i, j) ∈ pairs := by decide
      exact this iq mq ir mr qr
    have h₀ : σ 0 ∈ [x₀, x₁] := e₀ ▸ .head _
    have h₁ : σ 1 ∈ [x₀, x₁] := e₁ ▸ .tail _ (.head _)
    refine some_side G hσ (x := 0) (by decide) h₀ fun s hs ts => ?_
    refine some_side G hσ (x := 1) (by decide) h₁ fun t ht tt => ?_
    have m := of_or (List.all_eq_true.mp (List.all_eq_true.mp middles s hs) t ht) (agree G h₁ ts tt)
    obtain ⟨⟨y, z⟩, hyz, far⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp m ip mp) _ mqr)
    obtain ⟨hyz, m⟩ := List.mem_filter.mp hyz
    obtain ⟨m₁, m₂⟩ := Bool.and_eq_true_iff.mp m
    have ok : ∀ yz ∈ pairs, Small [1, yz.1, yz.2] ∧ Small [yz.2, yz.1, 0] ∧ [0, 1, yz.1, yz.2].Nodup ∧
        ∀ i ∈ [0, 1, yz.1, yz.2], i < 7 := by unfold Small; decide +kernel
    obtain ⟨s₁, s₂, hn, lt⟩ := ok _ hyz
    have inj {i j : Nat} (hi : i ∈ [0, 1, y, z]) (hj : j < 7) (h : σ i = σ j) : i = j := hσ.inj i (lt i hi) j hj h
    have big {i : Nat} (h : i ∈ [2, 3, 4, 5, 6]) : i < 7 ∧ i ≠ 0 ∧ i ≠ 1 := by
      have : ∀ i ∈ [2, 3, 4, 5, 6], i < 7 ∧ i ≠ 0 ∧ i ≠ 1 := by decide
      exact this i h
    -- the tails with the four fields only
    have hY : [x₀, x₁, σ y, σ z].Nodup := by
      have := nodup_map (f := σ) hn fun i hi j hj => hσ.inj i (lt i hi) j (lt j hj)
      rw [← e₀, ← e₁]; exact this
    have inY {i : Nat} (hi : i < 7) (hm : σ i ∈ [x₀, x₁, σ y, σ z]) (h0 : i ≠ 0) (h1 : i ≠ 1) : i = y ∨ i = z := by
      rw [← e₀, ← e₁] at hm
      obtain ⟨j, hj, e⟩ := List.mem_map.mp (show σ i ∈ [0, 1, y, z].map σ from hm)
      have := inj hj hi e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact (h0 this.symm).elim
      · exact (h1 this.symm).elim
      · exact .inl this.symm
      · exact .inr this.symm
    have ne {i j : Nat} (h : (!Nat.beq i j) = true) : i ≠ j := fun e => by
      rw [e, Nat.beq_refl] at h; cases h
    obtain ⟨far, f₄⟩ := Bool.and_eq_true_iff.mp far
    obtain ⟨far, f₃⟩ := Bool.and_eq_true_iff.mp far
    obtain ⟨f₁, f₂⟩ := Bool.and_eq_true_iff.mp far
    have pO : p ∉ [x₀, x₁, σ y, σ z] := fun h => by
      obtain ⟨l, n0, n1⟩ := big mp
      rcases inY l (ep.symm ▸ h) n0 n1 with h | h
      · exact ne f₁ h.symm
      · exact ne f₂ h.symm
    have qrO : ¬ (q ∈ [x₀, x₁, σ y, σ z] ∧ r ∈ [x₀, x₁, σ y, σ z]) := fun ⟨h, h'⟩ => by
      obtain ⟨l, n0, n1⟩ := big mq
      obtain ⟨l', n0', n1'⟩ := big mr
      have no {i j k l : Nat} (h : (!(Nat.beq i j && Nat.beq k l)) = true) : ¬ (i = j ∧ k = l) := fun ⟨e, e'⟩ => by
        rw [e, e', Nat.beq_refl, Nat.beq_refl] at h; cases h
      rcases inY l (eq.symm ▸ h) n0 n1 with h | h <;> rcases inY l' (er.symm ▸ h') n0' n1' with h' | h'
      · exact qr (h.trans h'.symm)
      · exact no f₃ ⟨h.symm, h'.symm⟩
      · exact no f₄ ⟨h'.symm, h.symm⟩
      · exact qr (h.trans h'.symm)
    have only : (keep [x₀, x₁, σ y, σ z] [[x₀, x₁], b, c]).Perm [[x₀, x₁]] := by
      have sub : ∀ x ∈ [x₀, x₁], x ∈ [x₀, x₁, σ y, σ z] := fun x h => List.mem_append_left [σ y, σ z] h
      rw [keep_cons, ite_eq_left sub, keep_cons, ite_eq_right (fun h => pO (h p hp)), keep_cons,
        ite_eq_right (fun h => qrO ⟨h q hq, h r hr⟩)]
      exact .refl _
    have L := lone_in E hx hY (fun x h => by
      rw [← e₀, ← e₁] at h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (show x ∈ [0, 1, y, z].map σ from h)
      exact hσ.sub i (lt i hi)) (List.cons_ne_nil _ _) only (List.cons_ne_nil _ _)
    have word {w : List α} (h : w ∈ ws ∧ w ≠ []) (o : ∀ x ∈ w, x ∈ [x₀, x₁, σ y, σ z]) :
        w ∈ (keep [x₀, x₁, σ y, σ z] ws).erase [] :=
      in_erase (mem_keep.mpr ⟨E.empty, fun _ h => nomatch h⟩) h.2 (mem_keep.mpr ⟨h.1, o⟩)
    have w₁ := word_of ts s₁ m₁
    have w₂ := word_of tt s₂ m₂
    rw [show [1, y, z].map σ = [x₁, σ y, σ z] by rw [← e₁]; rfl] at w₁
    rw [show [z, y, 0].map σ = [σ z, σ y, x₀] by rw [← e₀]; rfl] at w₂
    refine L.not_middle rfl hY (fun _ h => h) (word w₁ fun x h => .tail _ h) (word w₂ fun x h => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with rfl | rfl | rfl
    · exact .inr (.inr (.inr rfl))
    · exact .inr (.inr (.inl rfl))
    · exact .inl rfl

/-! ## What is left -/

/-- **The tables of step REP175A's second case pass the three tests.** -/
theorem short (E : Extras ws xs ([] :: ss)) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₃ : ss.length = 3) (long : ∀ b ∈ ss, 2 ≤ b.length) :
    Short ss where
  three _ ha h := three E hx ha h
  two _ ha h := same_two E hx ha h long
  common a ha h₂ sub big c hc := Nat.le_of_not_lt fun l => by
    -- the two others, `c` the second one
    have p := Extra.take_out ha
    have ne : c ≠ a := fun e => by rw [e, h₂] at l; exact absurd l (by decide)
    have q := p.trans ((Extra.take_out (in_erase ha ne hc)).cons a)
    have hl := q.length_eq
    match e : (ss.erase a).erase c with
    | [b] =>
      rw [e] at q
      have m {d : List α} (h : d ∈ [a, c, b]) : d ∈ ss := q.mem_iff.mpr h
      refine common_two (E.perm ((q.trans ((List.Perm.swap b c []).cons a)).cons [])) hx h₇ h₂ (sub b (m (.tail _ (.tail _ (.head _)))))
        (sub c hc) (Nat.le_of_not_lt fun lb => ?_) l
      have b₀ : ¬ Nat.ble 3 a.length = true := by rw [h₂]; decide
      have b₁ : ¬ Nat.ble 3 b.length = true := fun h => absurd (Nat.ble_eq.mp h) (Nat.not_le.mpr lb)
      rw [(q.filter _).length_eq, List.filter_cons_of_neg (p := fun b : List α => Nat.ble 3 b.length) b₀] at big
      refine absurd big (Nat.not_le.mpr (Nat.lt_succ_of_le ?_))
      rw [List.filter_cons, List.filter_cons_of_neg (p := fun b : List α => Nat.ble 3 b.length) b₁]
      split
      · exact Nat.le_refl 1
      · exact Nat.zero_le 1
    | [] | _ :: _ :: _ => rw [e, h₃] at hl; simp only [List.length_cons, List.length_nil] at hl; omega

/-- **What is left** of step REP175A's patterns with one empty list and three absent ones. -/
def rest : List (List (List Bool)) := REP175.empties.filter fun ms => tests (rows 3 ms)

/-- **One empty list and three absent ones**: with some order of the fields the pattern is one of `rest`. -/
theorem left (E : Extras ws xs ([] :: ss)) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₃ : ss.length = 3)
    (p : ∃ ys : List α, ys.Perm xs ∧ pattern ys ss ∈ REP175.empties) : ∃ ys : List α, ys.Perm xs ∧ pattern ys ss ∈ rest := by
  obtain ⟨ys, e, h⟩ := p
  have hy := e.nodup_iff.mpr hx
  have c : ∀ a ∈ ss, a.Nodup ∧ ∀ x ∈ a, x ∈ ys := fun a ha =>
    ⟨(E.clean a (.tail _ ha)).1, fun x hx => e.mem_iff.mpr ((E.clean a (.tail _ ha)).2 x hx)⟩
  have f := (List.mem_filter.mp h).2
  rw [← h₃] at f
  have S := short E hx h₇ h₃ ((fits_iff hy c).mp f).long
  refine ⟨ys, e, List.mem_filter.mpr ⟨h, ?_⟩⟩
  show tests (rows 3 (pattern ys ss)) = true
  rw [← h₃, rows_pattern]
  exact (tests_iff hy c).mpr S

/-- **The three cases of step REP175A**, with `rest` instead of its 189 patterns in the second one. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : REP169.Left ws xs) :
    (∃ rs, rs.length = 4 ∧ Extras ws xs rs ∧ (∀ a ∈ rs, a ∉ ws) ∧ ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ REP175A.patterns) ∨
    (∃ ss, ss.length = 3 ∧ Extras ws xs ([] :: ss) ∧ (∀ a ∈ ss, a ∉ ws) ∧ ∃ ys : List α, ys.Perm xs ∧ pattern ys ss ∈ rest) ∨
    (REP169.Open (Extra.spare ws xs) xs ∧ REP175A.Broken (Extra.spare ws xs) xs) := by
  rcases REP175A.remains hx h₇ all L with ⟨rs, h₄, _, E, no, p⟩ | ⟨ss, h₃, _, E, no, p, _⟩ | ⟨O, B⟩
  · exact .inl ⟨rs, h₄, E, no, p⟩
  · exact .inr (.inl ⟨ss, h₃, E, no, left E hx h₇ h₃ p⟩)
  · exact .inr (.inr ⟨O, B⟩)

/-- **An excluded family**, with any names and orders: one absent list has every field and another one just two. The third can be any
list with two fields or more. -/
theorem full_two (E : Extras ws xs [[], a, b, c]) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (ha : a.length = 7)
    (hc : 2 ≤ c.length) : b.length ≠ 2 := fun hb => by
  have ca := E.clean a (.tail _ (.head _))
  have full (x : α) : x ∈ a := Decidable.byContradiction fun n => by
    have := length_le_of_nodup (List.nodup_cons.mpr ⟨n, ca.1⟩) fun y _ => all y
    rw [List.length_cons] at this; omega
  -- without a field of `c` that isn't in `b` only `b` is left, with too few fields
  have sub : ∀ x ∈ c, x ∈ b := fun x hx' => Decidable.byContradiction fun nb => by
    have := REP175.one_other E hx h₇ all (x := x) (a := b) (fun e => by rw [e] at hb; cases hb)
      (by rw [left_cons_not (full x), left_cons_of nb, left_cons_not hx']; rfl)
    omega
  have := same_two E hx (a := b) (.tail _ (.head _)) hb fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  rw [keep_cons, keep_cons, ite_eq_left (fun _ h => h : ∀ x ∈ b, x ∈ b), keep_cons, ite_eq_left sub] at this
  split at this <;> simp only [List.length_cons] at this <;> omega

end

/-! ## Counts -/

/-- How many fields are in all three lists: without one of them only the empty list is left. -/
def common (ms : List (List Bool)) : Nat := (ms.filter (·.all id)).length

/-- How many there are with 0, 1, 2 and 3 such fields. -/
def split (l : List (List (List Bool))) : List Nat := [0, 1, 2, 3].map fun z => (l.filter fun ms => Nat.beq (common ms) z).length

/-- **The patterns after each test**, by the number of faces with only the empty list. -/
theorem counts :
    let a₀ := REP175.empties
    let a₁ := a₀.filter fun ms => test₁ (rows 3 ms)
    let a₂ := a₁.filter fun ms => test₂ (rows 3 ms)
    let a₃ := a₂.filter fun ms => test₃ (rows 3 ms)
    [a₀, a₁, a₂, a₃].map split = [[7, 36, 77, 69], [4, 23, 61, 51], [1, 17, 45, 51], [1, 17, 18, 51]] ∧ rest.length = 87 := by
  decide +kernel

/-- The six orders of three lists. -/
def orders : List (List Bool → List Bool) :=
  [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)].map fun (i, j, k) m => [m.getD i false, m.getD j false, m.getD k false]

/-- How often each presence occurs. Two patterns have the same numbers exactly if they are the same but for the order of the fields. -/
def often (ms : List (List Bool)) : List Nat := (masks 3).map fun m => (ms.filter (· == m)).length

/-- **The first of its class** in the list `l`: no earlier one is the same with another order of the lists. -/
def firsts : List (List (List Bool)) → List (List Nat) → List (List (List Bool))
  | [], _ => []
  | ms :: l, seen => if orders.any fun f => seen.contains (often (ms.map f)) then firsts l seen else ms :: firsts l (often ms :: seen)

/-- **The classes after each test**, for any order of the fields and of the lists. -/
theorem classes :
    let a₀ := REP175.empties
    let a₁ := a₀.filter fun ms => test₁ (rows 3 ms)
    let a₂ := a₁.filter fun ms => test₂ (rows 3 ms)
    let a₃ := a₂.filter fun ms => test₃ (rows 3 ms)
    [a₀, a₁, a₂, a₃].map (fun l => split (firsts l [])) = [[3, 12, 22, 21], [2, 8, 17, 17], [1, 6, 11, 17], [1, 6, 6, 17]] ∧
      (firsts rest []).length = 30 := by decide +kernel

/-- **Another order of the lists**: `rest` has each of its patterns in all six. -/
theorem turned :
    let seen := rest.map often
    (rest.all fun ms => orders.all fun f => seen.contains (often (ms.map f))) = true := by decide +kernel

/-- The lengths that are left, the longest first: 18 of step REP175's 29. -/
def triples : List (List Nat) := REP175.triples.filter fun l => rest.any fun ms => sort ((rows 3 ms).map many) == l

theorem triples_left : triples.length = 18 ∧ REP175.triples.filter (!triples.contains ·) =
    [[3, 2, 2], [4, 3, 2], [4, 4, 2], [4, 4, 3], [5, 4, 2], [5, 4, 3], [5, 5, 3], [6, 2, 2], [6, 3, 2], [6, 4, 3], [7, 2, 2]] := by decide +kernel

/-! ## Controls -/

/-- **Each test is needed**: these patterns of step REP175 fail only the first, the second and the third one. -/
theorem needed :
    let p (n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ : Nat) : List (List Bool) :=
      (List.zipWith List.replicate [n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈] (masks 3)).flatten
    let l := [p 1 0 0 2 0 2 1 1, p 2 0 0 5 0 0 0 0, p 2 0 0 2 0 1 0 2]
    l.map (fun ms => (REP175.empties.contains ms, test₁ (rows 3 ms), test₂ (rows 3 ms), test₃ (rows 3 ms))) =
      [(true, false, true, true), (true, true, false, true), (true, true, true, false)] := by decide +kernel

-- Without this Lean compares fields by an order of `Fin n` that uses the axiom of choice.
attribute [local instance high] instDecidableEqFin instBEqOfDecidableEq

open Cleap.Tests.REP175 (table shown)

/- A SAT solver found the tables. Nothing here depends on that. -/

/-- **An absent list with four fields can be alone.** So `three` needs three fields. -/
theorem four_alone : Extras (table 4 [0, 1, 2, 3, 4, 134, 142, 213, 234, 241, 312, 431, 432, 1243, 1324, 2314, 3421, 4123]) (digits 4)
    (table 4 [0, 1234]) ∧ (keep [0, 1, 2, 3] (table 4 [1234])).length = 1 :=
  ⟨shown (by decide +kernel) (by decide) (by decide) (by decide), by decide⟩

/-- **Two absent lists with two fields each**, one in common. So `same_two` needs the same two fields. -/
theorem two_differ : Extras (table 3 [0, 1, 2, 3, 21, 31, 123, 132]) (digits 3) (table 3 [0, 12, 13]) ∧ Short (table 3 [12, 13]) :=
  ⟨shown (by decide +kernel) (by decide) (by decide) (by decide),
    (tests_iff (ys := digits 3) (List.nodup_finRange 3) fun a h =>
      ⟨(by decide : ∀ a ∈ table 3 [12, 13], a.Nodup) a h, fun x _ => List.mem_finRange x⟩).mp (by decide)⟩

end Cleap.Tests.REP185

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.lone_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.lone_in
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.alone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.alone
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.three
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.same_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.same_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.within_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.within_row
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.tests_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.tests_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Short.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Lists.Short.perm
/-- info: 'Cleap.Tests.REP185.in_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.in_erase
/-- info: 'Cleap.Tests.REP185.middles' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.middles
/-- info: 'Cleap.Tests.REP185.common_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.common_two
/-- info: 'Cleap.Tests.REP185.short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.short
/-- info: 'Cleap.Tests.REP185.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.left
/-- info: 'Cleap.Tests.REP185.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.remains
/-- info: 'Cleap.Tests.REP185.full_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.full_two
/-- info: 'Cleap.Tests.REP185.counts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.counts
/-- info: 'Cleap.Tests.REP185.classes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.classes
/-- info: 'Cleap.Tests.REP185.turned' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.turned
/-- info: 'Cleap.Tests.REP185.triples_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.triples_left
/-- info: 'Cleap.Tests.REP185.needed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.needed
/-- info: 'Cleap.Tests.REP185.four_alone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.four_alone
/-- info: 'Cleap.Tests.REP185.two_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185.two_differ
