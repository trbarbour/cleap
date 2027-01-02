import Cleap.Bridge.REP203Three

/-!
# Cleap.Bridge.REP214Repeats: how often a list can be absent (step REP214)

doc/trace/REP214.md; results in doc/reports/REPORT-REP214.md. A table lacks the lists `gone`, which need not differ. No search is used here,
and the number of fields is free.

* **`count_le`**: if no absent list has the field `y`, a list with `k` fields is absent at most `k / 2` times. The words that become `w`
  without `y` have `y` at different places, and no two of these places are neighbours (`apart`).
* **`crowd`**: the words that become `u` without `x`, and the absent lists that do, are at most `u.length + 2` different ones.
* **`reversed`**: so two different absent lists with the same three fields are each other's reverse.
* **`triple_two`**: so at most two absent lists have the same three fields, if some field is in no absent list. **`never_triple`**.
-/

namespace Cleap.Trace.Obs.FieldsEnv.REP214

open Absent (pos)
open Two (common)
open Three (both shape Never)

variable {α : Type} [DecidableEq α]

/-! ## Places -/

/-- The word with `y` at the place `i`. -/
def put (y : α) (i : Nat) (w : List α) : List α := w.take i ++ y :: w.drop i

theorem pair_nodup {β : Type} {a b : β} (h : a ≠ b) : [a, b].Nodup :=
  List.nodup_cons.mpr ⟨fun m => h (List.mem_singleton.mp m), List.nodup_cons.mpr ⟨nofun, List.nodup_nil⟩⟩

/-- **A word is what it is without `y`, with `y` at its place.** -/
theorem put_pos {y : α} : ∀ {v : List α}, v.Nodup → y ∈ v → v = put y (pos y v) (without y v) ∧ pos y v ≤ (without y v).length
  | [], _, h => nomatch h
  | a :: v, n, h => by
    obtain ⟨na, n⟩ := List.nodup_cons.mp n
    by_cases e : y = a
    · subst e
      have p : pos y (y :: v) = 0 := ite_eq_left rfl
      have w : without y (y :: v) = v := without_same.trans (without_self na)
      rw [p, w]; exact ⟨rfl, Nat.zero_le _⟩
    · have p : pos y (a :: v) = pos y v + 1 := ite_eq_right e
      obtain ⟨h₁, h₂⟩ := put_pos n ((List.mem_cons.mp h).resolve_left e)
      rw [p, without_other fun h => e h.symm]
      exact ⟨congrArg (a :: ·) h₁, Nat.succ_le_succ h₂⟩

section
variable {ws gone : List (List α)} {xs : List α} (S : Lacks ws gone xs)
include S

/-- The words that serve a demand. -/
theorem served {x : α} (hx : x ∈ xs) {u : List α} (hu : u.Nodup) (ou : ∀ z ∈ u, z ∈ xs ∧ z ≠ x) :
    (ws.filter fun v => decide (without x v = u)).length = 1 + serving x u gone := S.quota x hx u hu ou

/-- **The places of `y` in two words that become `w` without `y` aren't neighbours**, if no absent list has `y`: without the field between
them, the two words are the same. -/
theorem apart {y : α} (fresh : ∀ g ∈ gone, y ∉ g) {v v' : List α} (hv : v ∈ ws) (hv' : v' ∈ ws) (my : y ∈ v) (my' : y ∈ v')
    (e : without y v = without y v') : pos y v' ≠ pos y v + 1 := fun h => by
  obtain ⟨p, _⟩ := put_pos (S.nodup v hv) my
  obtain ⟨p', l'⟩ := put_pos (S.nodup v' hv') my'
  rw [← e] at p' l'
  rw [h] at p' l'
  have ny : y ∉ without y v := fun h => (mem_without.mp h).2 rfl
  have nw : (without y v).Nodup := without_nodup (S.nodup v hv)
  have ow : ∀ z ∈ without y v, z ∈ xs := fun z hz => S.over v hv z (mem_without.mp hz).1
  have hy : y ∈ xs := S.over v hv y my
  generalize pos y v = i at *
  generalize without y v = w at *
  -- the field between the two places
  have hd : w.drop i = w[i] :: w.drop (i + 1) := List.drop_eq_getElem_cons l'
  have ht : w.take (i + 1) = w.take i ++ [w[i]] := (List.take_append_getElem l').symm
  have hz : w[i] ∈ w := List.getElem_mem l'
  generalize w[i] = z at *
  have zy : y ≠ z := fun e => ny (e ▸ hz)
  unfold put at p p'
  rw [hd] at p
  rw [ht, List.append_assoc] at p'
  have same : without z v = without z v' := by
    rw [p, p']
    unfold without
    rw [List.filter_append, List.filter_append]
    refine congrArg _ ?_
    show without z (y :: z :: _) = without z (z :: y :: _)
    rw [without_other zy, without_same, without_same, without_other zy]
  have yv : y ∈ without z v := mem_without.mpr ⟨my, zy⟩
  have q := served S (ow z hz) (without_nodup (m := z) (S.nodup v hv)) (without_over (S.over v hv))
  have none_ : serving z (without z v) gone = 0 := by
    refine List.length_eq_zero_iff.mpr ?_
    match e : gone.filter fun g => decide (without z g = without z v) with
    | [] => rfl
    | g :: _ =>
      obtain ⟨hg, d⟩ := List.mem_filter.mp (e ▸ List.mem_cons_self : g ∈ gone.filter fun g => decide (without z g = without z v))
      exact (fresh g hg (mem_without.mp (of_decide_eq_true d ▸ yv)).1).elim
  have ne : v ≠ v' := fun e => by
    rw [← e] at h p'
    have := p.symm.trans p'
    have := List.append_cancel_left this
    exact zy (List.cons.inj this).1
  have two := length_le_of_nodup (l := [v, v']) (xs := ws.filter fun x => decide (without z x = without z v))
    (pair_nodup ne)
    (List.forall_mem_cons.mpr ⟨List.mem_filter.mpr ⟨hv, decide_eq_true rfl⟩,
      List.forall_mem_singleton.mpr (List.mem_filter.mpr ⟨hv', decide_eq_true same.symm⟩)⟩)
  rw [q, none_] at two
  exact absurd (show 2 ≤ 1 from two) (by decide)

/-- **A list with `k` fields is absent at most `k / 2` times**, if some field is in no absent list. -/
theorem count_le {y : α} (hy : y ∈ xs) (fresh : ∀ g ∈ gone, y ∉ g) {w : List α} (hw : w ∈ gone) (nw : w.Nodup) (ow : ∀ z ∈ w, z ∈ xs) :
    2 * gone.count w ≤ w.length := by
  have q := served S hy nw fun z hz => ⟨ow z hz, fun e => fresh w hw (e ▸ hz)⟩
  have c : serving y w gone = gone.count w := by
    unfold serving
    rw [List.count, List.countP_eq_length_filter]
    refine congrArg _ (List.filter_congr fun g hg => ?_)
    rw [without_self (fresh g hg), Bool.eq_iff_iff, decide_eq_true_iff]; exact beq_iff_eq.symm
  rw [c] at q
  have mem {v : List α} (h : v ∈ ws.filter fun v => decide (without y v = w)) : v ∈ ws ∧ without y v = w ∧ y ∈ v := by
    obtain ⟨h, e⟩ := List.mem_filter.mp h
    have e := of_decide_eq_true e
    refine ⟨h, e, Decidable.byContradiction fun n => S.absent w hw ?_⟩
    rw [without_self n] at e; exact e ▸ h
  have nV : (ws.filter fun v => decide (without y v = w)).Nodup := S.distinct.sublist List.filter_sublist
  generalize ws.filter (fun v => decide (without y v = w)) = V at *
  have nP : (V.map (pos y)).Nodup := nodup_map nV fun a ha b hb e => by
    obtain ⟨a₁, a₂, a₃⟩ := mem ha
    obtain ⟨b₁, b₂, b₃⟩ := mem hb
    rw [(put_pos (S.nodup a a₁) a₃).1, (put_pos (S.nodup b b₁) b₃).1, a₂, b₂, e]
  have all := length_le_of_nodup (l := V.map (pos y) ++ (V.map (pos y)).map (· + 1)) (xs := List.range (w.length + 2))
    (List.nodup_append.mpr ⟨nP, nodup_map nP fun _ _ _ _ e => Nat.succ.inj e, fun i hi j hj e => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
      exact apart S fresh (mem ha).1 (mem hb).1 (mem ha).2.2 (mem hb).2.2 ((mem ha).2.1.trans (mem hb).2.1.symm) e⟩)
    fun i hi => by
      have le {a : List α} (ha : a ∈ V) : pos y a ≤ w.length := (mem ha).2.1 ▸ (put_pos (S.nodup a (mem ha).1) (mem ha).2.2).2
      rcases List.mem_append.mp hi with h | h
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
        have := le ha
        exact List.mem_range.mpr (by omega)
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
        have := le ha
        exact List.mem_range.mpr (by omega)
  rw [List.length_append, List.length_map (· + 1), List.length_map, q, List.length_range] at all
  omega

/-- **Only so many words become `u` without `x`**: those of the table, and different absent lists `D`. -/
theorem crowd {x : α} (hx : x ∈ xs) {u : List α} (hu : u.Nodup) (ou : ∀ z ∈ u, z ∈ xs ∧ z ≠ x) (hg : ∀ g ∈ gone, g.Nodup)
    {D : List (List α)} (nD : D.Nodup) (hD : ∀ d ∈ D, d ∈ gone ∧ without x d = u) : serving x u gone + D.length ≤ u.length + 1 := by
  have q := served S hx hu ou
  have all := length_le_of_nodup (l := (ws.filter fun v => decide (without x v = u)) ++ D)
    (xs := u :: (List.range (u.length + 1)).map (put x · u))
    (List.nodup_append.mpr ⟨S.distinct.sublist List.filter_sublist, nD, fun a ha b hb e =>
      S.absent b (hD b hb).1 (e ▸ (List.mem_filter.mp ha).1)⟩) fun v hv => by
    have ⟨n, e⟩ : v.Nodup ∧ without x v = u := by
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨h, e⟩ := List.mem_filter.mp h
        exact ⟨S.nodup v h, of_decide_eq_true e⟩
      · exact ⟨hg v (hD v h).1, (hD v h).2⟩
    by_cases m : x ∈ v
    · obtain ⟨p, l⟩ := put_pos n m
      rw [e] at p l
      exact .tail _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le l), p.symm⟩)
    · rw [without_self m] at e
      exact e ▸ .head _
  rw [List.length_append, q, List.length_cons, List.length_map, List.length_range] at all
  omega

/-! ## Lists with the same three fields -/

/-- Two different absent lists of three fields don't become the same without one of them. -/
theorem differ (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ z ∈ g, z ∈ xs) {p q : List α} (hp : p ∈ gone) (hq : q ∈ gone) (ne : p ≠ q)
    (l : p.length = 3) {x : α} (hx : x ∈ p) : without x p ≠ without x q := fun e => by
  have D : ∀ d ∈ [p, q], d ∈ gone ∧ without x d = without x p :=
    List.forall_mem_cons.mpr ⟨⟨hp, rfl⟩, List.forall_mem_singleton.mpr ⟨hq, e.symm⟩⟩
  have nD : [p, q].Nodup := pair_nodup ne
  have c := crowd S ((hg p hp).2 x hx) (without_nodup (hg p hp).1) (without_over (hg p hp).2) (fun g h => (hg g h).1) nD D
  have two := length_le_of_nodup (xs := gone.filter fun g => decide (without x g = without x p)) nD fun d hd =>
    List.mem_filter.mpr ⟨(D d hd).1, decide_eq_true (D d hd).2⟩
  have := without_length (hg p hp).1 hx
  unfold serving at c
  rw [show [p, q].length = 2 from rfl] at c two
  omega

end

set_option linter.unusedSimpArgs false in
/-- Two words of the same three letters that differ without each letter are each other's reverse. -/
theorem backwards {p q : List α} (l : p.length = 3) (n : p.Nodup) (s : p.Perm q) (h : ∀ x ∈ p, without x p ≠ without x q) :
    q = p.reverse := by
  match p, l with
  | [a, b, c], _ =>
  have l' := s.length_eq
  match q, l' with
  | [d, e, f], _ =>
  have n' := s.nodup_iff.mp n
  have m : ∀ z ∈ [d, e, f], z = a ∨ z = b ∨ z = c := fun z hz => by
    have := s.mem_iff.mpr hz
    rwa [List.mem_cons, List.mem_cons, List.mem_singleton] at this
  obtain ⟨na, nb⟩ := List.nodup_cons.mp n
  obtain ⟨nb, _⟩ := List.nodup_cons.mp nb
  have ab : a ≠ b := fun e => na (e ▸ .head _)
  have ac : a ≠ c := fun e => na (e ▸ .tail _ (.head _))
  have bc : b ≠ c := fun e => nb (e ▸ .head _)
  have ha := h a (.head _)
  have hb := h b (.tail _ (.head _))
  have hc := h c (.tail _ (.tail _ (.head _)))
  rcases m d (.head _) with rfl | rfl | rfl <;> rcases m e (.tail _ (.head _)) with rfl | rfl | rfl <;>
    rcases m f (.tail _ (.tail _ (.head _))) with rfl | rfl | rfl <;>
    first
    | rfl
    | exact ((List.nodup_cons.mp n').1 (.head _)).elim
    | exact ((List.nodup_cons.mp n').1 (.tail _ (.head _))).elim
    | exact ((List.nodup_cons.mp (List.nodup_cons.mp n').2).1 (.head _)).elim
    | (refine (ha ?_).elim; simp only [without_same, without_other, ne_eq, ab, ac, bc, ab.symm, ac.symm, bc.symm, not_false_eq_true]; done)
    | (refine (hb ?_).elim; simp only [without_same, without_other, ne_eq, ab, ac, bc, ab.symm, ac.symm, bc.symm, not_false_eq_true]; done)
    | (refine (hc ?_).elim; simp only [without_same, without_other, ne_eq, ab, ac, bc, ab.symm, ac.symm, bc.symm, not_false_eq_true]; done)

section
variable {ws gone : List (List α)} {xs : List α} (S : Lacks ws gone xs) (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ z ∈ g, z ∈ xs)
include S hg

/-- **Two different absent lists with the same three fields are each other's reverse.** -/
theorem reversed {p q : List α} (hp : p ∈ gone) (hq : q ∈ gone) (ne : p ≠ q) (l : p.length = 3) (s : p.Perm q) : q = p.reverse :=
  backwards l (hg p hp).1 s fun _ hx => differ S hg hp hq ne l hx

/-- **At most two absent lists have the same three fields**, if some field is in no absent list. -/
theorem triple_two {y : α} (hy : y ∈ xs) (fresh : ∀ g ∈ gone, y ∉ g) {D : List (List α)} (sub : D.Sublist gone) {t : List α}
    (l : t.length = 3) (hD : ∀ d ∈ D, d.Perm t) : D.length ≤ 2 := by
  have nD : D.Nodup := List.nodup_iff_count.mpr fun w => by
    by_cases h : w ∈ D
    · have c := count_le S hy fresh (sub.subset h) (hg w (sub.subset h)).1 (hg w (sub.subset h)).2
      rw [(hD w h).length_eq, l] at c
      have := sub.count_le w
      omega
    · rw [List.count_eq_zero_of_not_mem h]; exact Nat.zero_le _
  match D with
  | [] => exact Nat.zero_le _
  | p :: D =>
    refine length_le_of_nodup (xs := [p, p.reverse]) nD fun d hd => ?_
    by_cases e : p = d
    · exact e ▸ .head _
    · exact .tail _ (List.mem_singleton.mpr (reversed S hg (sub.subset (.head _)) (sub.subset hd) e ((hD p (.head _)).length_eq.trans l)
        ((hD p (.head _)).trans (hD d hd).symm)))

end

/-- **No table for six fields lacks just three lists with the same three fields**, whatever their orders are. -/
theorem never_triple : Never [3, 3, 3, 3, 3, 3, 3] := fun α _ ws xs p q r hx h₆ hp hq hr op oq or S sh => by
  have part := List.cons.inj sh
  obtain ⟨lp, sh⟩ := part
  obtain ⟨lq, sh⟩ := List.cons.inj sh
  obtain ⟨lr, sh⟩ := List.cons.inj sh
  obtain ⟨pq, sh⟩ := List.cons.inj sh
  obtain ⟨pr, _⟩ := List.cons.inj sh
  have same {q : List α} (hq : q.Nodup) (l : q.length = 3) (c : common p q = 3) : q.Perm p := by
    have a := List.filter_eq_self.mp (List.filter_sublist.eq_of_length (c.trans l.symm))
    have s : ∀ x ∈ q, x ∈ p := fun x h => of_decide_eq_true (a x h)
    refine Extra.same_perm hp hq fun x => ⟨s x, fun h => Decidable.byContradiction fun n => ?_⟩
    have := length_le_of_nodup (List.nodup_cons.mpr ⟨n, hq⟩) (List.forall_mem_cons.mpr ⟨h, s⟩)
    rw [List.length_cons] at this
    omega
  have all : ∀ d ∈ [p, q, r], d.Perm p := List.forall_mem_cons.mpr ⟨.refl _, List.forall_mem_cons.mpr ⟨same hq lq pq,
    List.forall_mem_singleton.mpr (same hr lr pr)⟩⟩
  -- a fourth field
  obtain ⟨y, hy, ny⟩ : ∃ y ∈ xs, y ∉ p := by
    cases e : xs.any fun y => !decide (y ∈ p) with
    | true =>
      obtain ⟨y, hy, e⟩ := List.any_eq_true.mp e
      exact ⟨y, hy, by rwa [Bool.not_eq_true', decide_eq_false_iff_not] at e⟩
    | false =>
      have := length_le_of_nodup hx fun y hy => Decidable.byContradiction fun n => by
        rw [List.any_eq_true.mpr ⟨y, hy, by rw [decide_eq_false n]; rfl⟩] at e; cases e
      omega
  have := triple_two S (List.forall_mem_cons.mpr ⟨⟨hp, op⟩, List.forall_mem_cons.mpr ⟨⟨hq, oq⟩, List.forall_mem_singleton.mpr ⟨hr, or⟩⟩⟩)
    hy (fun g hg h => ny ((all g hg).mem_iff.mp h)) (.refl _) lp all
  exact absurd (show 3 ≤ 2 from this) (by decide)

end Cleap.Trace.Obs.FieldsEnv.REP214

#print axioms Cleap.Trace.Obs.FieldsEnv.REP214.count_le
#print axioms Cleap.Trace.Obs.FieldsEnv.REP214.reversed
#print axioms Cleap.Trace.Obs.FieldsEnv.REP214.triple_two
#print axioms Cleap.Trace.Obs.FieldsEnv.REP214.never_triple
