import Cleap.Bridge.REP169Table
import Cleap.Bridge.REP171Anchors

/-!
# Cleap.Bridge.REP182Double: four spare words, two of them with the same fields (step REP182)

doc/TASK-LEAN-AFTER-1508.md; doc/NOTE-LEAN-1508-MASKS.md; results in doc/reports/REPORT-REP182.md. For each of seven fields four words
without it are given, and any two of these views agree. Four *masks* say which fields the words have. Here two masks are the same, `D`,
and the others, `S` and `T`, are different from it and from each other.

* `mask`, `Masks` and `Marks` are the common wording of steps REP180 to REP184. Step REP180 is to prove that masks and marks exist.
* `View`: the four words of a view, in the order of the masks. `Apart`: `D` is still different from `S` and from `T` there.
* **`steady_pair`**: how often the two words of `D` say yes to two questions together is the same in all such views. This also holds if
  `S` and `T` become equal.
* **`three`**: if no four rows show the views, three questions contradict each other on `D`, and no view where `D` is apart has all three.
* **`short`**: then the three are comparisons of six different fields. `D` and one other mask have all six, and differ in the seventh.
  The fourth mask lacks two of the six or more. The premise is that at most four fields are in all masks.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Double

open Minority (says Sees says_mem)
open Four (Parts Shows)
open Anchors (answers asks)

variable {α : Type} [DecidableEq α]

/-! ## The common wording -/

/-- The fields of a word, in the order of `xs`. So two words with the same fields have the same mask. -/
def mask (xs : List α) (w : List α) : List α := xs.filter fun x => decide (x ∈ w)

/-- **The masks of four slots**: what the words of each view have, is what the masks have without the field, as multisets. -/
structure Masks (P : α → List (List α)) (xs : List α) (ms : List (List α)) : Prop where
  four : ms.length = 4
  own : ∀ d ∈ ms, mask xs d = d
  shows : ∀ m ∈ xs, ((P m).map (mask xs)).Perm (ms.map (without m))

/-- **The marks of one question**: an answer in each slot, right in each view that sees the question. How often a full mask `d` is
marked is `rs.countP fun r => decide (r.1 = d) && r.2`. Masks that become equal in a view have their counts added. -/
structure Marks (P : α → List (List α)) (xs : List α) (ms : List (List α)) (q : α × α) (rs : List (List α × Bool)) : Prop where
  slots : (rs.map Prod.fst).Perm ms
  shows : ∀ m ∈ xs, Sees m q → ((P m).map fun w => (mask xs w, says q w)).Perm (rs.map fun r => (without m r.1, r.2))

/-! ## Lists -/

/-- An order of the images is one of the things. -/
theorem lift {γ δ : Type} (f : γ → δ) : ∀ {ys : List δ} {l : List γ}, (l.map f).Perm ys → ∃ l', l.Perm l' ∧ l'.map f = ys
  | [], l, p => ⟨[], by rw [List.map_eq_nil_iff.mp p.eq_nil], rfl⟩
  | y :: ys, l, p => by
    obtain ⟨x, hx, e⟩ := List.mem_map.mp (p.mem_iff.mpr (.head _))
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
    have q : (l₁ ++ x :: l₂).Perm (x :: (l₁ ++ l₂)) := List.perm_middle
    have p' : ((l₁ ++ l₂).map f).Perm ys := by
      have := (q.map f).symm.trans p
      rw [List.map_cons, e] at this
      exact this.cons_inv
    obtain ⟨l', h, e'⟩ := lift f p'
    exact ⟨x :: l', q.trans (h.cons x), by rw [List.map_cons, e, e']⟩

theorem lift₄ {γ δ : Type} {f : γ → δ} {l : List γ} {a b c d : δ} (p : (l.map f).Perm [a, b, c, d]) :
    ∃ u v s t, l.Perm [u, v, s, t] ∧ f u = a ∧ f v = b ∧ f s = c ∧ f t = d := by
  obtain ⟨l', h, e⟩ := lift f p
  match l', e with
  | [u, v, s, t], e =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
    exact ⟨u, v, s, t, h, e⟩

theorem count₄ {γ : Type} (p : γ → Bool) (a b c d : γ) :
    [a, b, c, d].countP p = (p a).toNat + (p b).toNat + (p c).toNat + (p d).toNat := by
  simp only [List.countP_cons, List.countP_nil]
  cases p a <;> cases p b <;> cases p c <;> cases p d <;> rfl

theorem toNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by revert h; cases a <;> cases b <;> decide

theorem third {i j k : Bool} : i ≠ j → i ≠ k → j = k := by revert i j k; decide

theorem count₃ {γ : Type} (p : γ → Bool) (a b c : γ) : [a, b, c].countP p = (p a).toNat + (p b).toNat + (p c).toNat := by
  simp only [List.countP_cons, List.countP_nil]
  cases p a <;> cases p b <;> cases p c <;> rfl

theorem count₂ {γ : Type} (p : γ → Bool) (a b : γ) : [a, b].countP p = (p a).toNat + (p b).toNat := by
  simp only [List.countP_cons, List.countP_nil]
  cases p a <;> cases p b <;> rfl

/-- Three tests of which each thing passes one. -/
theorem count_three {γ : Type} (p q r : γ → Bool) (h : ∀ a, (p a).toNat + (q a).toNat + (r a).toNat = 1) :
    ∀ l : List γ, l.length = l.countP p + l.countP q + l.countP r
  | [] => rfl
  | a :: l => by
    have := count_three p q r h l
    have e := h a
    simp only [List.countP_cons, List.length_cons]
    revert e
    cases p a <;> cases q a <;> cases r a <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, ite_true, ite_false] <;>
      omega

/-- A list with a repetition has a shorter one with the same members. -/
theorem shorter : ∀ {l : List α}, ¬ l.Nodup → ∃ l' : List α, l'.length < l.length ∧ ∀ a ∈ l, a ∈ l'
  | [], h => absurd List.nodup_nil h
  | a :: l, h => by
    by_cases i : a ∈ l
    · exact ⟨l, Nat.lt_succ_self _, fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ i) id⟩
    · obtain ⟨l', hl, s⟩ := shorter fun n => h (List.nodup_cons.mpr ⟨i, n⟩)
      exact ⟨a :: l', Nat.succ_lt_succ hl, fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ .head _) fun hb => .tail _ (s b hb)⟩

/-- How often two rows say yes to two questions together. -/
def pair {Q : Type} (u v : Q → Bool) (q r : Q) : Nat := (u q && u r).toNat + (v q && v r).toNat

/-- **Two pairs of rows that are alike on `o` with `q` and on `o` with `r` are alike on `q` with `r`**, if `o` tells the rows apart. -/
theorem pair_through {Q : Type} {u v a b : Q → Bool} {o q r : Q} (so : pair u v o o = 1) (eo : pair u v o o = pair a b o o)
    (eq : pair u v q q = pair a b q q) (er : pair u v r r = pair a b r r) (oq : pair u v o q = pair a b o q)
    (or : pair u v o r = pair a b o r) : pair u v q r = pair a b q r := by
  unfold pair at *
  generalize u o = uo at *; generalize v o = vo at *; generalize a o = ao at *; generalize b o = bo at *
  generalize u q = uq at *; generalize v q = vq at *; generalize a q = aq at *; generalize b q = bq at *
  generalize u r = ur at *; generalize v r = vr at *; generalize a r = ar at *; generalize b r = br at *
  revert uo vo ao bo uq vq aq bq ur vr ar br
  decide

/-- A question that doesn't tell the rows apart is alike with any other. -/
theorem pair_flat {Q : Type} {u v a b : Q → Bool} {q r : Q} (sq : pair u v q q ≠ 1) (eq : pair u v q q = pair a b q q)
    (er : pair u v r r = pair a b r r) : pair u v q r = pair a b q r := by
  unfold pair at *
  generalize u q = uq at *; generalize v q = vq at *; generalize a q = aq at *; generalize b q = bq at *
  generalize u r = ur at *; generalize v r = vr at *; generalize a r = ar at *; generalize b r = br at *
  revert uq vq aq bq ur vr ar br
  decide

theorem pair_comm {Q : Type} (u v : Q → Bool) (q r : Q) : pair u v q r = pair u v r q := by
  unfold pair; rw [Bool.and_comm, Bool.and_comm (v q)]

/-- Fewer than four rows are determined by the pairs of questions. -/
theorem few_pairs {β γ Q : Type} {f : β → Q → Bool} {g : γ → Q → Bool} {A : List β} {B : List γ} {qs : List Q}
    (e : A.length = B.length) (l : A.length < 4)
    (h : ∀ q ∈ qs, ∀ r ∈ qs, (A.countP fun w => f w q && f w r) = B.countP fun w => g w q && g w r) :
    (A.map fun r => qs.map (f r)).Perm (B.map fun r => qs.map (g r)) := by
  refine Anchors.few_rows f g qs 2 A B e l fun S hS mem => ?_
  match S, hS with
  | [], _ =>
    show A.countP (fun _ => true) = B.countP fun _ => true
    rw [List.countP_true, List.countP_true, e]
  | [q], _ =>
    have := h q (mem q (.head _)) q (mem q (.head _))
    simpa only [Anchors.yes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_self] using this
  | [q, r], _ =>
    have := h q (mem q (.head _)) r (mem r (.tail _ (.head _)))
    simpa only [Anchors.yes, List.all_cons, List.all_nil, Bool.and_true] using this
  | _ :: _ :: _ :: _, hS => exact absurd hS (by simp only [List.length_cons]; omega)

/-! ## Masks that become equal -/

section Merge
variable {xs D S T : List α}

theorem mem_mask {w : List α} {x : α} : x ∈ mask xs w ↔ x ∈ xs ∧ x ∈ w := by
  unfold mask; rw [List.mem_filter, decide_eq_true_iff]

theorem same_mask (hD : mask xs D = D) (hS : mask xs S = S) (h : ∀ x ∈ xs, x ∈ D ↔ x ∈ S) : D = S := by
  rw [← hD, ← hS]
  exact List.filter_congr fun x hx => decide_eq_decide.mpr (h x hx)

/-- Masks that are equal without a field have the other fields in common. -/
theorem off {m x : α} (h : without m D = without m S) (hx : x ≠ m) : x ∈ D ↔ x ∈ S :=
  ⟨fun a => (mem_without.mp (h ▸ mem_without.mpr ⟨a, hx⟩)).1, fun a => (mem_without.mp (h ▸ mem_without.mpr ⟨a, hx⟩)).1⟩

/-- **Two different masks become equal without one field at most.** -/
theorem one_field (hD : mask xs D = D) (hS : mask xs S = S) (ne : D ≠ S) {m n : α} (hm : without m D = without m S)
    (hn : without n D = without n S) : m = n :=
  Decidable.byContradiction fun e => ne (same_mask hD hS fun x _ =>
    if h : x = m then off hn (h ▸ e) else off hm h)

/-- **Three masks don't become equal in pairs without three fields.** -/
theorem not_three (hD : mask xs D = D) (hS : mask xs S = S) (ne : D ≠ S) {x y z : α} (hx : without x D = without x S)
    (hy : without y D = without y T) (hz : without z S = without z T) (xy : x ≠ y) (xz : x ≠ z) : False :=
  ne (same_mask hD hS fun w _ => if h : w = x then (off hy (h ▸ xy)).trans (off hz (h ▸ xz)).symm else off hx h)

/-- Some field tells different masks apart. -/
theorem differ {m : α} (hD : mask xs D = D) (hS : mask xs S = S)
    (h : without m D ≠ without m S) : ∃ x ∈ xs, x ≠ m ∧ decide (x ∈ D) ≠ decide (x ∈ S) := by
  refine Decidable.byContradiction fun no => h ?_
  rw [← hD, ← hS]
  unfold mask without
  rw [List.filter_filter, List.filter_filter]
  refine List.filter_congr fun x hx => ?_
  by_cases e : x = m
  · rw [decide_eq_true e]; rfl
  · rw [Decidable.byContradiction fun n => no ⟨x, hx, e, n⟩]

end Merge

/-! ## The two words of the repeated mask -/


/-- `D` twice, `S` and `T` are the masks of the views, all different, and each question has marks. -/
structure Twice (P : α → List (List α)) (xs : List α) (ms : List (List α)) (D S T : List α) : Prop where
  parts : Parts 4 P xs
  nodup : xs.Nodup
  seven : 7 ≤ xs.length
  masks : Masks P xs ms
  marks : ∀ q, ∃ rs, Marks P xs ms q rs
  order : ms.Perm [D, D, S, T]
  DS : D ≠ S
  DT : D ≠ T
  ST : S ≠ T

/-- `D` is still different from `S` and `T` without `m`. -/
def Apart (D S T : List α) (m : α) : Prop := without m D ≠ without m S ∧ without m D ≠ without m T

/-- All three masks are still different without `m`. -/
def Good (D S T : List α) (m : α) : Prop := Apart D S T m ∧ without m S ≠ without m T

instance (D S T : List α) (m : α) : Decidable (Apart D S T m) := inferInstanceAs (Decidable (_ ∧ _))
instance (D S T : List α) (m : α) : Decidable (Good D S T m) := inferInstanceAs (Decidable (_ ∧ _))

/-- **The words of a view, in the order of the masks.** -/
structure View (P : α → List (List α)) (xs D S T : List α) (m : α) (u v s t : List α) : Prop where
  perm : (P m).Perm [u, v, s, t]
  u : mask xs u = without m D
  v : mask xs v = without m D
  s : mask xs s = without m S
  t : mask xs t = without m T

/-- How often two words say yes to both questions. -/
abbrev both (u v : List α) (q r : α × α) : Nat := pair (fun q => says q u) (fun q => says q v) q r

variable {P : α → List (List α)} {xs : List α} {ms : List (List α)} {D S T : List α} {m n : α} {u v s t u' v' s' t' : List α} {q r : α × α}

theorem Twice.own (h : Twice P xs ms D S T) : mask xs D = D ∧ mask xs S = S ∧ mask xs T = T :=
  ⟨h.masks.own _ (h.order.mem_iff.mpr (.head _)), h.masks.own _ (h.order.mem_iff.mpr (.tail _ (.tail _ (.head _)))),
    h.masks.own _ (h.order.mem_iff.mpr (.tail _ (.tail _ (.tail _ (.head _)))))⟩

theorem Twice.view (h : Twice P xs ms D S T) (hm : m ∈ xs) : ∃ u v s t, View P xs D S T m u v s t := by
  obtain ⟨u, v, s, t, p, a, b, c, d⟩ := lift₄ ((h.masks.shows m hm).trans (h.order.map (without m)))
  exact ⟨u, v, s, t, p, a, b, c, d⟩

/-- **Any two questions leave a view where all three masks are different.** At most two fields make two masks equal. -/
theorem Twice.good (h : Twice P xs ms D S T) (q r : α × α) : ∃ m ∈ xs, Good D S T m ∧ Sees m q ∧ Sees m r := by
  have ⟨hD, hS, hT⟩ := h.own
  have out (few : List α) (l : few.length < 7) : ∃ m ∈ xs, m ∉ few := Extra.another h.nodup (Nat.lt_of_lt_of_le l h.seven)
  obtain ⟨a, ha, na⟩ := out [q.1, q.2, r.1, r.2] (by decide : 4 < 7)
  obtain ⟨b, hb, nb⟩ := out [q.1, q.2, r.1, r.2, a] (by decide : 5 < 7)
  obtain ⟨c, hc, nc⟩ := out [q.1, q.2, r.1, r.2, a, b] (by decide : 6 < 7)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at na nb nc
  have bad {m : α} (g : ¬ Good D S T m) : without m D = without m S ∨ without m D = without m T ∨ without m S = without m T :=
    if x : without m D = without m S then .inl x else if y : without m D = without m T then .inr (.inl y) else
      if z : without m S = without m T then .inr (.inr z) else absurd ⟨⟨x, y⟩, z⟩ g
  by_cases ga : Good D S T a
  · exact ⟨a, ha, ga, ⟨na.1, na.2.1⟩, na.2.2.1, na.2.2.2⟩
  by_cases gb : Good D S T b
  · exact ⟨b, hb, gb, ⟨nb.1, nb.2.1⟩, nb.2.2.1, nb.2.2.2.1⟩
  by_cases gc : Good D S T c
  · exact ⟨c, hc, gc, ⟨nc.1, nc.2.1⟩, nc.2.2.1, nc.2.2.2.1⟩
  have ba : b ≠ a := nb.2.2.2.2
  have ca : c ≠ a := nc.2.2.2.2.1
  have cb : c ≠ b := nc.2.2.2.2.2
  have DS := @one_field _ _ xs D S hD hS h.DS
  have DT := @one_field _ _ xs D T hD hT h.DT
  have ST := @one_field _ _ xs S T hS hT h.ST
  have no {x y z : α} (hx : without x D = without x S) (hy : without y D = without y T) (hz : without z S = without z T)
      (xy : x ≠ y) (xz : x ≠ z) : False := not_three hD hS h.DS hx hy hz xy xz
  rcases bad ga with x | x | x <;> rcases bad gb with y | y | y <;> rcases bad gc with z | z | z <;>
    first
    | exact absurd (DS x y).symm ba
    | exact absurd (DT x y).symm ba
    | exact absurd (ST x y).symm ba
    | exact absurd (DS x z).symm ca
    | exact absurd (DT x z).symm ca
    | exact absurd (ST x z).symm ca
    | exact absurd (DS y z).symm cb
    | exact absurd (DT y z).symm cb
    | exact absurd (ST y z).symm cb
    | exact (no x y z ba.symm ca.symm).elim
    | exact (no x z y ca.symm ba.symm).elim
    | exact (no y x z ba cb.symm).elim
    | exact (no y z x cb.symm ba).elim
    | exact (no z x y ca cb).elim
    | exact (no z y x cb ca).elim

/-- **One question.** How often the words of `D` say yes, and what those of `S` and `T` say, is the same in all views where the mask
isn't equal to another one. -/
theorem Twice.one (h : Twice P xs ms D S T) (q : α × α) : ∃ (k : Nat) (c d : Bool), ∀ m ∈ xs, Sees m q → ∀ u v s t,
    View P xs D S T m u v s t → (Apart D S T m → both u v q q = k) ∧
      (without m D ≠ without m S → without m S ≠ without m T → says q s = c) ∧
      (without m D ≠ without m T → without m S ≠ without m T → says q t = d) := by
  obtain ⟨rs, hr⟩ := h.marks q
  obtain ⟨⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩, ⟨_, d⟩, p, ea, eb, ec, ed⟩ := lift₄ (hr.slots.trans h.order)
  dsimp only at ea eb ec ed
  rw [ea, eb, ec, ed] at p
  refine ⟨a.toNat + b.toNat, c, d, fun m hm sm u v s t w => ?_⟩
  have e := ((w.perm.map fun w => (mask xs w, says q w)).symm.trans (hr.shows m hm sm)).trans (p.map fun r => (without m r.1, r.2))
  simp only [List.map_cons, List.map_nil, w.u, w.v, w.s, w.t] at e
  have key (k : List α) := e.countP_eq fun r => decide (r.1 = k) && r.2
  simp only [count₄] at key
  refine ⟨fun ⟨x, y⟩ => ?_, fun x y => ?_, fun x y => ?_⟩
  · have := key (without m D)
    simp only [eq_self, decide_true, Bool.true_and, decide_eq_false (Ne.symm x), decide_eq_false (Ne.symm y), Bool.false_and] at this
    simp only [both, pair, Bool.and_self]
    exact this
  · have := key (without m S)
    simp only [eq_self, decide_true, Bool.true_and, decide_eq_false x, decide_eq_false (Ne.symm y), Bool.false_and, Bool.toNat_false,
      Nat.zero_add, Nat.add_zero] at this
    exact toNat_inj this
  · have := key (without m T)
    simp only [eq_self, decide_true, Bool.true_and, decide_eq_false x, decide_eq_false y, Bool.false_and, Bool.toNat_false,
      Nat.zero_add, Nat.add_zero] at this
    exact toNat_inj this

/-- **Two questions, counted over all four words**, are said yes to equally often in any two views. -/
theorem Twice.total (h : Twice P xs ms D S T) (hm : m ∈ xs) (hn : n ∈ xs) (mq : Sees m q) (mr : Sees m r) (nq : Sees n q)
    (nr : Sees n r) (a : View P xs D S T m u v s t) (b : View P xs D S T n u' v' s' t') :
    both u v q r + (says q s && says r s).toNat + (says q t && says r t).toNat =
      both u' v' q r + (says q s' && says r s').toNat + (says q t' && says r t').toNat := by
  have p := (a.perm.map (answers [q, r])).symm.trans ((Anchors.share ⟨h.parts.size, h.parts.nodup, h.parts.over, h.parts.agree⟩ hm hn
    (List.forall_mem_cons.mpr ⟨mq, List.forall_mem_singleton.mpr mr⟩)
    (List.forall_mem_cons.mpr ⟨nq, List.forall_mem_singleton.mpr nr⟩)).trans (b.perm.map (answers [q, r])))
  have := p.countP_eq fun l => l.getD 0 false && l.getD 1 false
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.map_cons, List.map_cons, List.map_cons,
    List.map_cons, List.map_nil, count₄, count₄] at this
  exact this

/-- What a word says of a field is what its mask says. -/
theorem says_field {x : α} {w k : List α} (hx : x ∈ xs) (h : mask xs w = without m k) (ne : x ≠ m) : says (x, x) w = decide (x ∈ k) := by
  show (if x = x then decide (x ∈ w) else _) = _
  rw [ite_eq_left rfl]
  refine decide_eq_decide.mpr ⟨fun a => ?_, fun a => ?_⟩
  · exact (mem_without.mp (h ▸ mem_mask.mpr ⟨hx, a⟩)).1
  · exact (mem_mask.mp (h.symm ▸ mem_without.mpr ⟨a, ne⟩)).2

/-- **How often the two words of `D` say yes to two questions together is the same in all views where `D` is apart.** If `S` and `T`
are equal in one of them, a field that tells `D` from both is asked too. -/
theorem Twice.steady_pair (h : Twice P xs ms D S T) (hm : m ∈ xs) (hn : n ∈ xs) (am : Apart D S T m) (gn : Good D S T n)
    (mq : Sees m q) (mr : Sees m r) (nq : Sees n q) (nr : Sees n r) (a : View P xs D S T m u v s t)
    (b : View P xs D S T n u' v' s' t') : both u v q r = both u' v' q r := by
  have ⟨hD, hS, hT⟩ := h.own
  by_cases st : without m S = without m T
  · -- a field besides `m` and `n` that tells `D` from both
    have : ∃ x ∈ xs, x ≠ m ∧ x ≠ n ∧ decide (x ∈ D) ≠ decide (x ∈ S) ∧ decide (x ∈ D) ≠ decide (x ∈ T) := by
      obtain ⟨x, hx, xn, dx⟩ := differ hD hS gn.1.1
      by_cases xm : x = m
      · obtain ⟨y, hy, yn, dy⟩ := differ hD hT gn.1.2
        by_cases ym : y = m
        · -- then `S` and `T` are the same at `m` too
          refine absurd (same_mask hS hT fun z _ => ?_) h.ST
          by_cases zm : z = m
          · rw [zm]; rw [xm] at dx; rw [ym] at dy
            exact decide_eq_decide.mp (third dx dy)
          · exact off st zm
        · exact ⟨y, hy, ym, yn, by rwa [decide_eq_decide.mpr (off st ym)], dy⟩
      · exact ⟨x, hx, xm, xn, dx, by rwa [← decide_eq_decide.mpr (off st xm)]⟩
    obtain ⟨x, hx, xm, xn, xS, xT⟩ := this
    have p := (a.perm.map (answers [(x, x), q, r])).symm.trans ((Anchors.share
      ⟨h.parts.size, h.parts.nodup, h.parts.over, h.parts.agree⟩ hm hn
      (List.forall_mem_cons.mpr ⟨⟨Ne.symm xm, Ne.symm xm⟩, List.forall_mem_cons.mpr ⟨mq, List.forall_mem_singleton.mpr mr⟩⟩)
      (List.forall_mem_cons.mpr ⟨⟨Ne.symm xn, Ne.symm xn⟩, List.forall_mem_cons.mpr ⟨nq, List.forall_mem_singleton.mpr nr⟩⟩)).trans
        (b.perm.map (answers [(x, x), q, r])))
    have := p.countP_eq fun l => (l.getD 0 false == decide (x ∈ D)) && (l.getD 1 false && l.getD 2 false)
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.map_cons, List.map_cons, List.map_cons,
      List.map_cons, List.map_nil, count₄, count₄] at this
    have cut (w : List α) : ((answers [(x, x), q, r] w).getD 0 false == decide (x ∈ D) && ((answers [(x, x), q, r] w).getD 1 false &&
      (answers [(x, x), q, r] w).getD 2 false)) = (says (x, x) w == decide (x ∈ D) && (says q w && says r w)) := rfl
    simp only [cut] at this
    rw [says_field hx a.u xm, says_field hx a.v xm, says_field hx a.s xm, says_field hx a.t xm, says_field hx b.u xn,
      says_field hx b.v xn, says_field hx b.s xn, says_field hx b.t xn] at this
    have no {i j : Bool} (e : i ≠ j) : (j == i) = false := by revert e; cases i <;> cases j <;> decide
    simp only [no xS, no xT, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.toNat_false, Nat.add_zero] at this
    exact this
  · have := h.total hm hn mq mr nq nr a b
    obtain ⟨_, c, d, one⟩ := h.one q
    obtain ⟨_, c', d', one'⟩ := h.one r
    rw [(one m hm mq _ _ _ _ a).2.1 am.1 st, (one m hm mq _ _ _ _ a).2.2 am.2 st, (one n hn nq _ _ _ _ b).2.1 gn.1.1 gn.2,
      (one n hn nq _ _ _ _ b).2.2 gn.1.2 gn.2, (one' m hm mr _ _ _ _ a).2.1 am.1 st, (one' m hm mr _ _ _ _ a).2.2 am.2 st,
      (one' n hn nr _ _ _ _ b).2.1 gn.1.1 gn.2, (one' n hn nr _ _ _ _ b).2.2 gn.1.2 gn.2] at this
    omega

/-! ## Four rows, or three questions that contradict each other -/

/-- A view that sees two questions, where all three masks are different. -/
def base (xs D S T : List α) (q r : α × α) : Option α := xs.find? fun m => decide (Good D S T m ∧ Sees m q ∧ Sees m r)

/-- **How often the words of `D` say yes to two questions together**, read off in one view where the masks are different. -/
def joint (P : α → List (List α)) (xs D S T : List α) (q r : α × α) : Nat :=
  match base xs D S T q r with
  | none => 0
  | some m => (P m).countP fun w => decide (mask xs w = without m D) && (says q w && says r w)

/-- What the word of a mask that is there once says. -/
def lone (P : α → List (List α)) (xs D S T k : List α) (q : α × α) : Bool :=
  match base xs D S T q q with
  | none => false
  | some m => Nat.blt 0 ((P m).countP fun w => decide (mask xs w = without m k) && says q w)

theorem Twice.base_spec (h : Twice P xs ms D S T) (q r : α × α) :
    ∃ m, base xs D S T q r = some m ∧ m ∈ xs ∧ Good D S T m ∧ Sees m q ∧ Sees m r := by
  obtain ⟨m, hm, g⟩ := h.good q r
  unfold base
  match e : xs.find? fun m => decide (Good D S T m ∧ Sees m q ∧ Sees m r) with
  | none => exact absurd (decide_eq_true g) (List.find?_eq_none.mp e m hm)
  | some n =>
    have s := List.find?_some e
    exact ⟨n, rfl, List.mem_of_find?_eq_some e, of_decide_eq_true s⟩

theorem View.count_pair (a : View P xs D S T m u v s t) (g : Apart D S T m) (q r : α × α) :
    ((P m).countP fun w => decide (mask xs w = without m D) && (says q w && says r w)) = both u v q r := by
  rw [a.perm.countP_eq, count₄, a.u, a.v, a.s, a.t, decide_eq_true rfl, decide_eq_false (Ne.symm g.1), decide_eq_false (Ne.symm g.2)]
  exact rfl

/-- **The count is right in every view where `D` is apart.** -/
theorem Twice.joint_eq (h : Twice P xs ms D S T) (hm : m ∈ xs) (g : Apart D S T m) (mq : Sees m q) (mr : Sees m r)
    (a : View P xs D S T m u v s t) : joint P xs D S T q r = both u v q r := by
  obtain ⟨n, e, hn, gn, nq, nr⟩ := h.base_spec q r
  obtain ⟨_, _, _, _, b⟩ := h.view hn
  unfold joint
  rw [e, h.steady_pair hm hn g gn mq mr nq nr a b]
  exact b.count_pair gn.1 q r

theorem Twice.lone_S (h : Twice P xs ms D S T) (hm : m ∈ xs) (x : without m D ≠ without m S) (y : without m S ≠ without m T)
    (mq : Sees m q) (a : View P xs D S T m u v s t) : lone P xs D S T S q = says q s := by
  obtain ⟨n, e, hn, gn, nq, _⟩ := h.base_spec q q
  obtain ⟨u', v', s', t', b⟩ := h.view hn
  obtain ⟨_, _, _, one⟩ := h.one q
  rw [(one m hm mq _ _ _ _ a).2.1 x y, ← (one n hn nq _ _ _ _ b).2.1 gn.1.1 gn.2]
  unfold lone
  rw [e]
  show Nat.blt 0 _ = _
  rw [b.perm.countP_eq, count₄, b.u, b.v, b.s, b.t, decide_eq_true (rfl : without n S = _), decide_eq_false gn.1.1,
    decide_eq_false (Ne.symm gn.2)]
  cases says q u' <;> cases says q v' <;> cases says q s' <;> cases says q t' <;> decide

theorem Twice.lone_T (h : Twice P xs ms D S T) (hm : m ∈ xs) (x : without m D ≠ without m T) (y : without m S ≠ without m T)
    (mq : Sees m q) (a : View P xs D S T m u v s t) : lone P xs D S T T q = says q t := by
  obtain ⟨n, e, hn, gn, nq, _⟩ := h.base_spec q q
  obtain ⟨u', v', s', t', b⟩ := h.view hn
  obtain ⟨_, _, _, one⟩ := h.one q
  rw [(one m hm mq _ _ _ _ a).2.2 x y, ← (one n hn nq _ _ _ _ b).2.2 gn.1.2 gn.2]
  unfold lone
  rw [e]
  show Nat.blt 0 _ = _
  rw [b.perm.countP_eq, count₄, b.u, b.v, b.s, b.t, decide_eq_true (rfl : without n T = _), decide_eq_false gn.1.2,
    decide_eq_false gn.2]
  cases says q u' <;> cases says q v' <;> cases says q s' <;> cases says q t' <;> decide

/-- One of the two words of `D` says yes, the other says no. -/
def Splits (P : α → List (List α)) (xs D S T : List α) (q : α × α) : Prop := joint P xs D S T q q = 1

/-- **Three questions contradict each other**: each tells the two words of `D` apart, and an odd number of their pairs says that the
words answer differently. No two words do that. -/
def Odd (P : α → List (List α)) (xs D S T : List α) (c x y : α × α) : Prop :=
  (Splits P xs D S T c ∧ Splits P xs D S T x ∧ Splits P xs D S T y) ∧
    (joint P xs D S T c x + joint P xs D S T c y + joint P xs D S T x y) % 2 = 0

instance (q : α × α) : Decidable (Splits P xs D S T q) := inferInstanceAs (Decidable (_ = _))
instance (c x y : α × α) : Decidable (Odd P xs D S T c x y) := inferInstanceAs (Decidable (_ ∧ _))

/-- The first row of `D`: it says yes to `c`, if `c` tells the words apart. -/
def first (P : α → List (List α)) (xs D S T : List α) (c q : α × α) : Bool :=
  if Splits P xs D S T q then decide (joint P xs D S T c q = 1) else decide (joint P xs D S T q q = 2)

/-- The second row of `D`. -/
def second (P : α → List (List α)) (xs D S T : List α) (c q : α × α) : Bool :=
  if Splits P xs D S T q then !decide (joint P xs D S T c q = 1) else decide (joint P xs D S T q q = 2)

theorem pair_le {Q : Type} (u v : Q → Bool) (q r : Q) : pair u v q r ≤ pair u v q q := by
  unfold pair
  cases u q <;> cases v q <;> cases u r <;> cases v r <;> decide

theorem pair_le_two {Q : Type} (u v : Q → Bool) (q r : Q) : pair u v q r ≤ 2 := by
  unfold pair
  cases u q <;> cases v q <;> cases u r <;> cases v r <;> decide

/-- Some words of a view say how often. -/
theorem Twice.some_pair (h : Twice P xs ms D S T) (q r : α × α) : ∃ m ∈ xs, ∃ u v s t, View P xs D S T m u v s t ∧
    Good D S T m ∧ Sees m q ∧ Sees m r ∧ joint P xs D S T q r = both u v q r ∧ joint P xs D S T q q = both u v q q ∧
      joint P xs D S T r r = both u v r r := by
  obtain ⟨m, hm, g, mq, mr⟩ := h.good q r
  obtain ⟨u, v, s, t, a⟩ := h.view hm
  exact ⟨m, hm, u, v, s, t, a, g, mq, mr, h.joint_eq hm g.1 mq mr a, h.joint_eq hm g.1 mq mq a, h.joint_eq hm g.1 mr mr a⟩

theorem Twice.joint_comm (h : Twice P xs ms D S T) (q r : α × α) : joint P xs D S T q r = joint P xs D S T r q := by
  obtain ⟨m, hm, u, v, s, t, a, g, mq, mr, e, _⟩ := h.some_pair q r
  rw [e, h.joint_eq hm g.1 mr mq a]
  exact pair_comm _ _ _ _

/-- A question that tells the words of `D` apart compares two different fields of `D`. -/
theorem Twice.fields (h : Twice P xs ms D S T) (c : Splits P xs D S T q) : q.1 ∈ D ∧ q.2 ∈ D ∧ q.1 ≠ q.2 := by
  obtain ⟨m, hm, u, v, s, t, a, g, mq, _, e, _⟩ := h.some_pair q q
  unfold Splits at c
  rw [c] at e
  have get {w : List α} (hw : w ∈ P m) (e : mask xs w = without m D) (y : says q w = true) : q.1 ∈ D ∧ q.2 ∈ D :=
    have o := h.parts.over m hm w hw
    ⟨(mem_without.mp (e ▸ mem_mask.mpr ⟨(o _ (says_mem y).1).1, (says_mem y).1⟩)).1,
      (mem_without.mp (e ▸ mem_mask.mpr ⟨(o _ (says_mem y).2).1, (says_mem y).2⟩)).1⟩
  have hu : u ∈ P m := a.perm.mem_iff.mpr (.head _)
  have hv : v ∈ P m := a.perm.mem_iff.mpr (.tail _ (.head _))
  have inD : q.1 ∈ D ∧ q.2 ∈ D := by
    cases yu : says q u with
    | true => exact get hu a.u yu
    | false =>
      cases yv : says q v with
      | true => exact get hv a.v yv
      | false => simp only [both, pair, yu, yv] at e; exact absurd e (by decide)
  refine ⟨inD.1, inD.2, fun same => ?_⟩
  have up : q.1 ∈ xs := (mem_mask.mp (h.own.1.symm ▸ inD.1)).1
  have q' : q = (q.1, q.1) := by rw [Prod.ext_iff]; exact ⟨rfl, same.symm⟩
  have yu := says_field up a.u (Ne.symm mq.1)
  have yv := says_field up a.v (Ne.symm mq.1)
  rw [← q', decide_eq_true inD.1] at yu yv
  simp only [both, pair, yu, yv] at e
  exact absurd e (by decide)

/-- **No view where `D` is apart sees three questions that contradict each other.** -/
theorem Twice.unseen (h : Twice P xs ms D S T) {c x y : α × α} (o : Odd P xs D S T c x y) (hm : m ∈ xs) (g : Apart D S T m)
    (mc : Sees m c) (mx : Sees m x) (my : Sees m y) : False := by
  obtain ⟨u, v, s, t, a⟩ := h.view hm
  obtain ⟨⟨sc, sx, sy⟩, e⟩ := o
  unfold Splits at sc sx sy
  rw [h.joint_eq hm g mc mc a] at sc
  rw [h.joint_eq hm g mx mx a] at sx
  rw [h.joint_eq hm g my my a] at sy
  rw [h.joint_eq hm g mc mx a, h.joint_eq hm g mc my a, h.joint_eq hm g mx my a] at e
  unfold both pair at *
  dsimp only at *
  revert sc sx sy e
  generalize says c u = cu; generalize says c v = cv; generalize says x u = xu; generalize says x v = xv
  generalize says y u = yu; generalize says y v = yv
  revert cu cv xu xv yu yv
  decide

/-- **The two rows of `D` are right for two questions**, if no three questions contradict each other. -/
theorem Twice.rows_pair (h : Twice P xs ms D S T) {c : α × α}
    (hc : Splits P xs D S T c ∨ ∀ q, ¬ Splits P xs D S T q) (no : ∀ x y, ¬ Odd P xs D S T c x y) (q r : α × α) :
    pair (first P xs D S T c) (second P xs D S T c) q r = joint P xs D S T q r := by
  have self (q) : joint P xs D S T q q = pair (first P xs D S T c) (second P xs D S T c) q q := by
    unfold pair first second
    by_cases s : Splits P xs D S T q
    · rw [ite_eq_left s, ite_eq_left s, show joint P xs D S T q q = 1 from s]
      cases decide (joint P xs D S T c q = 1) <;> decide
    · rw [ite_eq_right s, ite_eq_right s]
      obtain ⟨_, _, u, v, _, _, _, _, _, _, e, _⟩ := h.some_pair q q
      have l : joint P xs D S T q q ≤ 2 := e ▸ pair_le_two _ _ _ _
      unfold Splits at s
      revert s l
      generalize joint P xs D S T q q = k
      intro s l
      match k with
      | 0 => decide
      | 1 => exact absurd rfl s
      | 2 => decide
      | k + 3 => omega
  obtain ⟨m, hm, u, v, s, t, a, g, mq, mr, e, eq, er⟩ := h.some_pair q r
  by_cases sq : Splits P xs D S T q
  · by_cases sr : Splits P xs D S T r
    · have sc := hc.resolve_right fun n => n q sq
      have small {a b} (s : Splits P xs D S T a) : joint P xs D S T a b ≤ 1 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, e, e', _⟩ := h.some_pair a b
        rw [e]
        unfold Splits at s
        rw [e'] at s
        exact s ▸ pair_le _ _ _ _
      have l₁ := small (b := q) sc
      have l₂ := small (b := r) sc
      have l₃ := small (b := r) sq
      have n := fun e => no q r ⟨⟨sc, sq, sr⟩, e⟩
      unfold pair first second
      rw [ite_eq_left sq, ite_eq_left sr, ite_eq_left sq, ite_eq_left sr]
      revert l₁ l₂ l₃ n
      generalize joint P xs D S T c q = i; generalize joint P xs D S T c r = j; generalize joint P xs D S T q r = k
      intro l₁ l₂ l₃ n
      match i, j, k, l₁, l₂, l₃ with
      | 0, 0, 0, _, _, _ => exact absurd rfl n
      | 0, 0, 1, _, _, _ => decide
      | 0, 1, 0, _, _, _ => decide
      | 0, 1, 1, _, _, _ => exact absurd rfl n
      | 1, 0, 0, _, _, _ => decide
      | 1, 0, 1, _, _, _ => exact absurd rfl n
      | 1, 1, 0, _, _, _ => exact absurd rfl n
      | 1, 1, 1, _, _, _ => decide
    · rw [pair_comm, h.joint_comm q r, h.joint_eq hm g.1 mr mq a]
      exact (pair_flat (fun n => sr (er.trans n)) (er.symm.trans (self r)) (eq.symm.trans (self q))).symm
  · rw [e]
    exact (pair_flat (fun n => sq (eq.trans n)) (eq.symm.trans (self q)) (er.symm.trans (self r))).symm

/-- **If no three questions contradict each other, four rows show the views.** -/
theorem Twice.shows (h : Twice P xs ms D S T) {c : α × α} (hc : Splits P xs D S T c ∨ ∀ q, ¬ Splits P xs D S T q)
    (no : ∀ x y, ¬ Odd P xs D S T c x y) :
    Shows P xs [first P xs D S T c, second P xs D S T c, lone P xs D S T S, lone P xs D S T T] := by
  intro m hm qs hq
  obtain ⟨u, v, s, t, a⟩ := h.view hm
  have ⟨hD, hS, hT⟩ := h.own
  have pairs := h.rows_pair hc no
  -- over all four rows, two questions are right in each view
  have total {q r} (mq : Sees m q) (mr : Sees m r) : both u v q r + (says q s && says r s).toNat + (says q t && says r t).toNat =
      pair (first P xs D S T c) (second P xs D S T c) q r + (lone P xs D S T S q && lone P xs D S T S r).toNat +
        (lone P xs D S T T q && lone P xs D S T T r).toNat := by
    obtain ⟨n, hn, g, nq, nr⟩ := h.good q r
    obtain ⟨_, _, _, _, b⟩ := h.view hn
    rw [h.total hm hn mq mr nq nr a b, pairs, h.joint_eq hn g.1 nq nr b, h.lone_S hn g.1.1 g.2 nq b, h.lone_S hn g.1.1 g.2 nr b,
      h.lone_T hn g.1.2 g.2 nq b, h.lone_T hn g.1.2 g.2 nr b]
  have one {f g : α × α → Bool} (e : ∀ q ∈ qs, f q = g q) : qs.map f = qs.map g := List.map_congr_left e
  refine (a.perm.map _).trans ?_
  -- the words with one mask together
  by_cases x : without m D = without m S
  · have y : without m D ≠ without m T := fun y => h.ST (same_mask hS hT fun z _ =>
      if e : z = m then by
        rw [e]
        refine Decidable.byContradiction fun ne => ?_
        have i : ¬ (m ∈ D ↔ m ∈ S) := fun i => h.DS (same_mask hD hS fun z _ => if e : z = m then e ▸ i else off x e)
        have j : ¬ (m ∈ D ↔ m ∈ T) := fun i => h.DT (same_mask hD hT fun z _ => if e : z = m then e ▸ i else off y e)
        have : decide (m ∈ S) = decide (m ∈ T) :=
          third (i := decide (m ∈ D)) (fun e => i (decide_eq_decide.mp e)) fun e => j (decide_eq_decide.mp e)
        exact ne (decide_eq_decide.mp this)
      else (off x e).symm.trans (off y e))
    have z : without m S ≠ without m T := x ▸ y
    have eT (q) (hq' : q ∈ qs) : says q t = lone P xs D S T T q := (h.lone_T hm y z (hq q hq') a).symm
    have p := few_pairs (f := fun w q => says q w) (g := fun (r : α × α → Bool) q => r q) (A := [u, v, s])
      (B := [first P xs D S T c, second P xs D S T c, lone P xs D S T S]) (qs := qs) rfl (by decide : 3 < 4) fun q hq' r hr => by
        have := total (hq q hq') (hq r hr)
        rw [eT q hq', eT r hr] at this
        rw [count₃, count₃]
        exact Nat.add_right_cancel this
    refine (p.append_right [_]).trans (.of_eq ?_)
    exact congrArg (fun k => [_, _, _, k]) (one eT)
  by_cases y : without m D = without m T
  · have z : without m S ≠ without m T := y ▸ Ne.symm x
    have eS (q) (hq' : q ∈ qs) : says q s = lone P xs D S T S q := (h.lone_S hm x z (hq q hq') a).symm
    have p := few_pairs (f := fun w q => says q w) (g := fun (r : α × α → Bool) q => r q) (A := [u, v, t])
      (B := [first P xs D S T c, second P xs D S T c, lone P xs D S T T]) (qs := qs) rfl (by decide : 3 < 4) fun q hq' r hr => by
        have := total (hq q hq') (hq r hr)
        rw [eS q hq', eS r hr] at this
        rw [count₃, count₃]
        simp only [both, pair] at this ⊢
        omega
    have sw {γ : Type} (a b c d : γ) : [a, b, c, d].Perm [a, b, d, c] := ((List.Perm.swap d c []).cons b).cons a
    refine (sw _ _ _ _).trans (((p.append_right [_]).trans (.of_eq ?_)).trans (sw _ _ _ _))
    exact congrArg (fun k => [_, _, _, k]) (one eS)
  -- `D` is apart
  have eD {q r} (hq' : q ∈ qs) (hr : r ∈ qs) : both u v q r = pair (first P xs D S T c) (second P xs D S T c) q r := by
    rw [pairs, h.joint_eq hm ⟨x, y⟩ (hq q hq') (hq r hr) a]
  have p := few_pairs (f := fun w q => says q w) (g := fun (r : α × α → Bool) q => r q) (A := [u, v])
    (B := [first P xs D S T c, second P xs D S T c]) (qs := qs) rfl (by decide : 2 < 4) fun q hq' r hr => by
      rw [count₂, count₂]; exact eD hq' hr
  refine p.append (l₂ := [_, _]) (t₂ := [_, _]) ?_
  exact few_pairs (f := fun w q => says q w) (g := fun (r : α × α → Bool) q => r q) (A := [s, t])
    (B := [lone P xs D S T S, lone P xs D S T T]) (qs := qs) rfl (by decide : 2 < 4) fun q hq' r hr => by
      have := total (hq q hq') (hq r hr)
      rw [eD hq' hr] at this
      rw [count₂, count₂]
      omega

/-- **Views that no four rows show have three comparisons that contradict each other on `D`.** -/
theorem Twice.three (h : Twice P xs ms D S T) (no : ¬ ∃ rows, Shows P xs rows) :
    ∃ c ∈ asks D, ∃ x ∈ asks D, ∃ y ∈ asks D, Odd P xs D S T c x y := by
  have inD {q} (s : Splits P xs D S T q) : q ∈ asks D := Anchors.mem_asks.mpr ⟨(h.fields s).1, (h.fields s).2.1⟩
  refine Decidable.byContradiction fun none => no ?_
  have none' {c x y} (o : Odd P xs D S T c x y) : False := none ⟨c, inD o.1.1, x, inD o.1.2.1, y, inD o.1.2.2, o⟩
  by_cases e : ∃ c ∈ asks D, Splits P xs D S T c
  · obtain ⟨c, _, s⟩ := e
    exact ⟨_, h.shows (.inl s) fun _ _ => none'⟩
  · obtain ⟨m, _⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 7) h.seven)
    exact ⟨_, h.shows (c := (m, m)) (.inr fun q s => e ⟨q, inD s, s⟩) fun _ _ => none'⟩

/-! ## The masks -/

/-- **One repeated mask, as this step leaves it.** The mask `D` and one more, `S`, are all fields and all but `g`, in this or the
other order. The third one, `W`, lacks at least two of the others. -/
structure Short (xs D S W : List α) (g : α) : Prop where
  mem : g ∈ xs
  full : (D = xs ∧ S = without g xs) ∨ (D = without g xs ∧ S = xs)
  lacks : 2 ≤ (xs.filter fun x => decide (x ≠ g) && !decide (x ∈ W)).length

/-- The six fields of three comparisons. -/
def six (c x y : α × α) : List α := [c.1, c.2, x.1, x.2, y.1, y.2]

/-- **The end of the argument**, for `D` and `S` that are equal without `g`: any other field is in one of the three questions. -/
theorem short_of (hn : xs.Nodup) (h₇ : xs.length = 7) (hD : mask xs D = D) (hS : mask xs S = S) (ne : D ≠ S) {g : α} (hg : g ∈ xs)
    (e : without g D = without g S) (all : ∀ x ∈ xs, x ≠ g → x ∈ D)
    (few : (xs.filter fun x => decide (x ∈ D) && decide (x ∈ S) && decide (x ∈ T)).length ≤ 4) : Short xs D S T g := by
  have all' : ∀ x ∈ xs, x ≠ g → x ∈ S := fun x hx n => (off e n).mp (all x hx n)
  have whole {k : List α} (hk : mask xs k = k) (a : ∀ x ∈ xs, x ≠ g → x ∈ k) (i : g ∈ k) : k = xs := by
    rw [← hk]
    exact List.filter_eq_self.mpr fun x hx => decide_eq_true (if n : x = g then n ▸ i else a x hx n)
  have but {k : List α} (hk : mask xs k = k) (a : ∀ x ∈ xs, x ≠ g → x ∈ k) (i : g ∉ k) : k = without g xs := by
    rw [← hk]
    refine List.filter_congr fun x hx => ?_
    by_cases n : x = g
    · rw [decide_eq_true n, n, decide_eq_false i]; rfl
    · rw [decide_eq_false n, decide_eq_true (a x hx n)]; rfl
  refine ⟨hg, ?_, ?_⟩
  · by_cases i : g ∈ D
    · refine .inl ⟨whole hD all i, but hS all' fun j => ne ?_⟩
      rw [whole hD all i, whole hS all' j]
    · refine .inr ⟨but hD all i, whole hS all' (Decidable.byContradiction fun j => ne ?_)⟩
      rw [but hD all i, but hS all' j]
  · have sum := count_three (fun x => decide (x ≠ g) && !decide (x ∈ T)) (fun x => decide (x ≠ g) && decide (x ∈ T))
      (fun x => decide (x = g)) (fun x => by
        by_cases i : x = g
        · rw [decide_eq_true i, decide_eq_false (fun n => n i)]; cases decide (x ∈ T) <;> decide
        · rw [decide_eq_false i, decide_eq_true i]; cases decide (x ∈ T) <;> decide) xs
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at sum
    have once : (xs.countP fun x => decide (x = g)) ≤ 1 := by
      have := List.nodup_iff_count.mp hn g
      unfold List.count at this
      refine Nat.le_trans (Nat.le_of_eq (List.countP_congr fun x _ => ?_)) this
      rw [decide_eq_true_iff, beq_iff_eq]
    have sub : (xs.filter fun x => decide (x ≠ g) && decide (x ∈ T)).length ≤
        (xs.filter fun x => decide (x ∈ D) && decide (x ∈ S) && decide (x ∈ T)).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      refine List.countP_mono_left fun x hx p => ?_
      have ⟨p, q⟩ := Bool.and_eq_true_iff.mp p
      have n := of_decide_eq_true p
      rw [decide_eq_true (all x hx n), decide_eq_true (all' x hx n), q]; rfl
    omega

/-- **The fourth mask.** If no four rows show the views of seven fields, and at most four fields are in all masks, then `D` and `S`,
or `D` and `T`, are all fields and all but one, and the other mask lacks two of the others. Three comparisons of the six fields, all
different, contradict each other. -/
theorem Twice.short (h : Twice P xs ms D S T) (h₇ : xs.length = 7) (no : ¬ ∃ rows, Shows P xs rows)
    (few : (xs.filter fun x => ms.all fun d => decide (x ∈ d)).length ≤ 4) :
    ∃ g, (Short xs D S T g ∨ Short xs D T S g) ∧ ∃ c x y, Odd P xs D S T c x y ∧ (g :: six c x y).Nodup := by
  have ⟨hD, hS, hT⟩ := h.own
  obtain ⟨c, _, x, _, y, _, o⟩ := h.three no
  have ⟨c₁, c₂, _⟩ := h.fields o.1.1
  have ⟨x₁, x₂, _⟩ := h.fields o.1.2.1
  have ⟨y₁, y₂, _⟩ := h.fields o.1.2.2
  have inD : ∀ a ∈ six c x y, a ∈ D := by
    unfold six
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
  -- without a field besides the six, `D` is equal to `S` or `T`
  have bad {m} (hm : m ∈ xs) (out : m ∉ six c x y) : without m D = without m S ∨ without m D = without m T := by
    refine if i : without m D = without m S then .inl i else if j : without m D = without m T then .inr j else (?_ : False).elim
    unfold six at out
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out
    exact h.unseen o hm ⟨i, j⟩ ⟨out.1, out.2.1⟩ ⟨out.2.2.1, out.2.2.2.1⟩ ⟨out.2.2.2.2.1, out.2.2.2.2.2⟩
  have few' : (xs.filter fun x => decide (x ∈ D) && decide (x ∈ S) && decide (x ∈ T)).length ≤ 4 := by
    refine Nat.le_trans (Nat.le_of_eq (congrArg _ (List.filter_congr fun a _ => ?_))) few
    refine Bool.eq_iff_iff.mpr ?_
    rw [List.all_eq_true]
    refine ⟨fun e d hd => ?_, fun e => ?_⟩
    · have ⟨e, z⟩ := Bool.and_eq_true_iff.mp e
      have ⟨x, y⟩ := Bool.and_eq_true_iff.mp e
      have := h.order.mem_iff.mp hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl <;> assumption
    · rw [e D (h.order.mem_iff.mpr (.head _)), e S (h.order.mem_iff.mpr (.tail _ (.tail _ (.head _)))),
        e T (h.order.mem_iff.mpr (.tail _ (.tail _ (.tail _ (.head _)))))]; rfl
  obtain ⟨g, hg, ng⟩ := Extra.another h.nodup (few := six c x y) (by rw [h₇]; exact (by decide : 6 < 7))
  -- two such fields would leave five that are in all masks
  have single {a} (ha : a ∈ xs) (na : a ∉ six c x y) : a = g := by
    refine Decidable.byContradiction fun ne => ?_
    have two {i j} (hi : without i D = without i S) (hj : without j D = without j T) (hi' : i ∈ xs) (hj' : j ∈ xs) (ij : i ≠ j) : False := by
      have third {b} (hb : b ∈ xs) (bi : b ≠ i) (bj : b ≠ j) : b ∈ six c x y := Decidable.byContradiction fun nb =>
        (bad hb nb).elim (fun e => bi (one_field hD hS h.DS e hi)) (fun e => bj (one_field hD hT h.DT e hj))
      obtain ⟨l, hl⟩ : ∃ l, l = (xs.filter fun x => decide (x ∈ D) && decide (x ∈ S) && decide (x ∈ T)) := ⟨_, rfl⟩
      obtain ⟨b, hb, nb⟩ := Extra.another h.nodup (few := i :: j :: l) (by
        rw [h₇, hl]; simp only [List.length_cons]; omega)
      simp only [List.mem_cons, not_or] at nb
      have bD := inD b (third hb nb.1 nb.2.1)
      refine nb.2.2 (hl ▸ List.mem_filter.mpr ⟨hb, ?_⟩)
      rw [decide_eq_true bD, decide_eq_true ((off hi nb.1).mp bD), decide_eq_true ((off hj nb.2.1).mp bD)]; rfl
    rcases bad ha na with i | i <;> rcases bad hg ng with j | j
    · exact ne (one_field hD hS h.DS i j)
    · exact two i j ha hg ne
    · exact two j i hg ha (Ne.symm ne)
    · exact ne (one_field hD hT h.DT i j)
  have all : ∀ a ∈ xs, a ≠ g → a ∈ D := fun a ha n => inD a (Decidable.byContradiction fun na => n (single ha na))
  have nodup : (g :: six c x y).Nodup := Decidable.byContradiction fun nd => by
    obtain ⟨l, hl, sub⟩ := shorter nd
    obtain ⟨a, ha, na⟩ := Extra.another h.nodup (few := l) (by rw [h₇]; exact hl)
    refine na (sub a ?_)
    by_cases e : a = g
    · exact e ▸ .head _
    · exact .tail _ (Decidable.byContradiction (p := a ∈ six c x y) fun na => e (single ha na))
  refine ⟨g, ?_, c, x, y, o, nodup⟩
  rcases bad hg ng with e | e
  · exact .inl (short_of h.nodup h₇ hD hS h.DS hg e all few')
  · refine .inr (short_of h.nodup h₇ hD hT h.DT hg e all (Nat.le_trans (Nat.le_of_eq (congrArg _ (List.filter_congr fun a _ => ?_))) few'))
    rw [Bool.and_assoc, Bool.and_comm (decide (a ∈ T)), ← Bool.and_assoc]

end Cleap.Trace.Obs.FieldsEnv.Double
