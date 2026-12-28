import Cleap.Bridge.REP110Walk
import Cleap.Bridge.REP118Faces

/-!
# Cleap.Bridge.REP121Order: one absent list of four fields, and the order of the pairs (step REP121)

doc/TASK-LEAN-AFTER-1147.md; doc/DESIGN.md D24, D33, Q22. A table for six fields lacks one list `q`, and `q` is its only
surplus. If `q` has four fields or more, the pairs of the table are a linear order (step REP118). The fields get their
places in this order as names.

* **`Ranked`**: the table with these names. The pairs run forwards, and of three fields the tail that runs backwards is there.
* `Ranked.mirror`: the same table read backwards, with the places counted from the other end.
* **`refuted`**, `refuted_sound`: the search of step REP110 for one `q`, with a certificate for each start.
* **`ranked_of`**: each such table over any fields has this form, and the names are the places.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open Absent (Word pos)

namespace Single

/-! ## The form -/

/-- What each table has: the empty tail, the pairs that run forwards, and three fields backwards. -/
def sure : List Word :=
  [] :: (seqs (List.range 6) 3).filter fun
    | [a, b] => Nat.blt a b && Nat.blt b 6
    | [c, b, a] => Nat.blt a b && Nat.blt b c && Nat.blt c 6
    | _ => false

theorem of_sure {v : Word} (h : v ∈ sure) :
    v = [] ∨ (∃ a b, a < b ∧ b < 6 ∧ v = [a, b]) ∨ ∃ a b c, a < b ∧ b < c ∧ c < 6 ∧ v = [c, b, a] := by
  rcases List.mem_cons.mp h with h | h
  · exact .inl h
  have h := (List.mem_filter.mp h).2
  match v, h with
  | [a, b], h =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    exact .inr (.inl ⟨a, b, Nat.blt_eq.mp h₁, Nat.blt_eq.mp h₂, rfl⟩)
  | [c, b, a], h =>
    obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    exact .inr (.inr ⟨a, b, c, Nat.blt_eq.mp h₁, Nat.blt_eq.mp h₂, Nat.blt_eq.mp h₃, rfl⟩)

/-- **The only absent list is `q`, and the fields are named by their places.** -/
structure Ranked (ws : List Word) (q : Word) : Prop where
  table : Lacks ws [q] (List.range 6)
  words : ∀ v ∈ sure, v ∈ ws

/-- The place counted from the other end. -/
def turn (x : Nat) : Nat := if x < 6 then 5 - x else x

theorem turn_inj (x y : Nat) (e : turn x = turn y) : x = y := by
  unfold turn at e
  by_cases hx : x < 6 <;> by_cases hy : y < 6
  · rw [ite_eq_left hx, ite_eq_left hy] at e; omega
  · rw [ite_eq_left hx, ite_eq_right hy] at e; omega
  · rw [ite_eq_right hx, ite_eq_left hy] at e; omega
  · rw [ite_eq_right hx, ite_eq_right hy] at e; exact e

/-- A list read backwards, with the places from the other end. -/
def back (v : Word) : Word := v.reverse.map turn

theorem back_sure : ∀ v ∈ sure, back v ∈ sure := by decide +kernel
theorem back_back_sure : ∀ v ∈ sure, back (back v) = v := by decide +kernel

theorem Ranked.mirror {ws : List Word} {q : Word} (P : Ranked ws q) : Ranked (ws.map back) (back q) where
  table := by
    have T := (P.table.mirror.map turn_inj).congr (ys := List.range 6) fun x => by
      rw [show (List.range 6).map turn = (List.range 6).reverse from rfl, List.mem_reverse]
    rw [List.map_map] at T
    exact T
  words v hv := List.mem_map.mpr ⟨back v, P.words _ (back_sure v hv), back_back_sure v hv⟩

/-! ## The search -/

/-- The demands of `q`, first those of its own fields: many lists `q` have no start left after these. -/
def asks (q : Word) : List (Word × Nat) :=
  (q ++ (List.range 6).filter fun x => !q.elem x).map fun m => (q, m)

/-- The starts: all choices of words for these demands. -/
def starts (q : Word) : List (List Word) := Pairs.contexts (List.range 6) [q] [q] (asks q) [sure]

/-- Each start has a certificate. -/
def refuted (Z : Reuse.Setup) (t : Reuse.Tree Nat) (r : Reuse.Tree (Nat × List Nat)) : List Word → List (List (List Nat)) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | q :: qs, cs :: css => Pairs.closed Z t r [q] (starts q) cs && refuted Z t r qs css

/-- The certificates of each list `q`. An empty one marks the end of a list. -/
def split : List (List Nat) → List (List Nat) → List (List (List Nat))
  | [], _ => []
  | [] :: cs, l => l.reverse :: split cs []
  | c :: cs, l => split cs (c :: l)

/-- Some of the fields, each once. -/
def fields (q : Word) : Bool := q.all (Nat.blt · 6) && decide q.Nodup

theorem closed_not_ranked {Z : Reuse.Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) (hx : Z.xs = List.range 6) {k : Nat} {q : Word}
    (hq : fields q = true) {cs : List (List Nat)} (h : Pairs.closed Z (Z.masks k) (Z.rows k) [q] (starts q) cs = true)
    (ws : List Word) : ¬ Ranked ws q := fun P => by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hq
  have ok : ∀ g ∈ [q], g.Nodup ∧ ∀ x ∈ g, x ∈ List.range 6 := fun g hg => List.mem_singleton.mp hg ▸
    ⟨of_decide_eq_true h₂, fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp h₁ x hx))⟩
  obtain ⟨C, hC, R⟩ := Pairs.contexts_sound P.table ok (no := [q]) P.table.absent (ds := asks q) (Gs := [sure])
    (fun d hd => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
      refine ⟨List.mem_singleton_self _, ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact (ok q (List.mem_singleton_self _)).2 m hm
      · exact (List.mem_filter.mp hm).1)
    ⟨_, List.mem_singleton_self _, by decide +kernel, P.words⟩
  exact Pairs.closed_sound G hl (hx ▸ ok) h C hC ws (hx ▸ P.table) R

theorem refuted_sound {Z : Reuse.Setup} (G : Z.Good) (hl : Z.xs.length ≤ Z.long) (hx : Z.xs = List.range 6) {k : Nat} :
    ∀ {qs : List Word} {css : List (List (List Nat))}, qs.all fields = true → refuted Z (Z.masks k) (Z.rows k) qs css = true →
      ∀ q ∈ qs, ∀ ws, ¬ Ranked ws q
  | q :: qs, cs :: css, hq, h, p, hp => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    rw [List.all_cons] at hq
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp hq
    rcases List.mem_cons.mp hp with rfl | hp
    · exact closed_not_ranked G hl hx a h₁
    · exact refuted_sound G hl hx b h₂ p hp

/-! ## Any fields -/

variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs q : List α}

/-- **Each table has this form.** `ys` lists the fields along the pairs. -/
theorem ranked_of (S : Rest.Surplus ws xs [q]) (hx : xs.Nodup) (h₆ : xs.length = 6) (ho : [] ∈ ws) (hd : ws.Nodup)
    (hq : q.Nodup) (oq : ∀ x ∈ q, x ∈ xs) (h₄ : 4 ≤ q.length) (absent : q ∉ ws) :
    ∃ ys : List α, ys.Perm xs ∧ Runs ws ys ∧ ∃ vs, Ranked vs (q.map fun x => pos x ys) := by
  have long : ∀ r ∈ [q], r.Nodup ∧ 4 ≤ r.length := fun r hr => List.mem_singleton.mp hr ▸ ⟨hq, h₄⟩
  have L := S.line hx ho long
  have p := arrange_perm ws xs
  have R := L.runs hx fun _ h => h
  generalize arrange ws xs = ys at p R
  have hy := p.nodup_iff.mpr hx
  have hf : ∀ x ∈ xs, ∀ y ∈ xs, pos x ys = pos y ys → x = y := fun x hx y hy =>
    Absent.pos_inj (p.mem_iff.mpr hx) (p.mem_iff.mpr hy)
  have e : ys.map (fun x => pos x ys) = List.range 6 := by
    have h := Absent.pos_list (s := 0) hy
    rw [p.length_eq, h₆] at h
    exact (List.map_congr_left fun _ _ => (Nat.zero_add _).symm).trans (h.trans List.range_eq_range'.symm)
  have T := S.map hx (fun r hr => List.mem_singleton.mp hr ▸ oq) hf
  have T := Lacks.of_surplus T (nodup_map hx hf) (List.mem_map.mpr ⟨[], ho, rfl⟩)
    (List.pairwise_map.mpr (hd.imp_of_mem fun ha hb ne e => ne (Rest.names_inj hf (S.over _ ha) (S.over _ hb) e)))
    (fun g hg => by
      obtain rfl := List.mem_singleton.mp hg
      intro h
      obtain ⟨v, hv, e⟩ := List.mem_map.mp h
      exact absent (Rest.names_inj hf (S.over _ hv) oq e ▸ hv))
  refine ⟨ys, p, R, _, T.congr fun x => ?_, fun v hv => ?_⟩
  · rw [← e, (p.map _).mem_iff]
  · have len : ys.length = 6 := p.length_eq.trans h₆
    have at_ {i : Nat} (hi : i < ys.length) : pos ys[i] ys = i := by
      have := congrArg (·[i]?) e
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        List.getElem?_range (len ▸ hi : i < 6)] at this
      exact Option.some.inj this
    have pair {i j : Nat} (h : i < j) (hj : j < 6) : [ys[i], ys[j]] ∈ ws :=
      List.pairwise_iff_getElem.mp R i j _ _ h
    rcases of_sure hv with rfl | ⟨a, b, h₁, h₂, rfl⟩ | ⟨a, b, c, h₁, h₂, h₃, rfl⟩
    · exact List.mem_map.mpr ⟨[], ho, rfl⟩
    · exact List.mem_map.mpr ⟨_, pair h₁ h₂, by rw [List.map_cons, List.map_cons, at_, at_]; rfl⟩
    · exact List.mem_map.mpr ⟨_, S.line_three hx ho long (pair h₁ (Nat.lt_trans h₂ h₃)) (pair h₂ h₃), by
        rw [List.map_cons, List.map_cons, List.map_cons, at_, at_, at_]; rfl⟩

end Single

end Cleap.Trace.Obs.FieldsEnv
