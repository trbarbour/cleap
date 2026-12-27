import Cleap.Bridge.REP110Walk
import Cleap.Bridge.REP95Reduce

/-!
# Cleap.Bridge.REP110Reduce: two absent tails with the same three fields, in one form (step REP110)

doc/TASK-LEAN-AFTER-1033.md. A table lacks two tails `p` and `q` that have the same three fields.

* `name`: the fields get the names `0`, `1`, `2` and so on, in a given order. `Lacks.named`.
* **`turned_back`**: `q` is `p` read backwards. The tails for the three fields alone show it, so it holds for any number of
  fields. No other of the six orders is possible, nor is `q = p`.
* **`Normal`**, **`normal_of`**: with six fields, `p` is `0, 1, 2`, the tails `0, 1` and `2, 0` are there, and the pairs of
  the other three fields run forwards. Each table has this form under other names, or also read backwards.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open Absent (pos pos_inj pos_list)

namespace Lacks

section
variable {α : Type} [DecidableEq α] {ws gone : List (List α)} {xs : List α} (h : Lacks ws gone xs)
include h

/-- **A face**: the tails without a field that all absent tails have are a tight table for the others. -/
theorem face {i : α} (hi : ∀ g ∈ gone, i ∈ g) {ys : List α} (hs : ∀ y ∈ ys, y ∈ xs ∧ y ≠ i) : Tight (keep ys ws) ys where
  empty := mem_keep.mpr ⟨h.empty, nofun⟩
  distinct := h.distinct.sublist List.filter_sublist
  nodup v hv := h.nodup v (mem_keep.mp hv).1
  over v hv := (mem_keep.mp hv).2
  each m hm u hu hi := by
    obtain ⟨v, hv, e⟩ := h.each (hs m hm).1 hu fun x hx => ⟨(hs x (hi x hx).1).1, (hi x hx).2⟩
    refine ⟨v, mem_keep.mpr ⟨hv, fun x hx => ?_⟩, e⟩
    by_cases c : x = m
    · exact c ▸ hm
    · exact (hi x (e ▸ mem_without.mpr ⟨hx, c⟩)).1
  once m hm v hv v' hv' e := h.once (hs m hm).1 (mem_keep.mp hv).1 (mem_keep.mp hv').1 e fun g hg e' => by
    have : i ∈ without m v := e' ▸ mem_without.mpr ⟨hi g hg, (hs m hm).2.symm⟩
    exact (hs i ((mem_keep.mp hv).2 i (mem_without.mp this).1)).2 rfl

end

/-- **Each pair is there in one of its orders**, if no absent tail is the field `j` alone. -/
theorem either {ws gone : List (List Nat)} {xs : List Nat} (h : Lacks ws gone xs) {i j : Nat} (hi : i ∈ xs) (hj : j ∈ xs)
    (ne : i ≠ j) (hg : ∀ g ∈ gone, without j g ≠ []) : [i, j] ∈ ws ∨ [j, i] ∈ ws := by
  obtain ⟨v, hv, e⟩ := h.each hi (u := [j]) (List.pairwise_singleton _ _) fun x hx =>
    List.mem_singleton.mp hx ▸ ⟨hj, ne.symm⟩
  have m := Reuse.mem_inserts (m := i) (h.nodup v hv)
  rw [e] at m
  rcases List.mem_cons.mp m with rfl | m
  · have e : without j [j] = [] := without_same
    have := h.once hj hv h.empty e fun g hg' e' => hg g hg' (e'.trans e)
    cases this
  · rcases List.mem_cons.mp m with rfl | m
    · exact .inl hv
    · cases List.mem_singleton.mp m; exact .inr hv

end Lacks

namespace Pairs

open Absent (Word)

/-! ## Names -/

/-- The place of a number in the list `q`. Other numbers get names above these. -/
def name (q : List Nat) (x : Nat) : Nat := if x ∈ q then pos x q else x + q.length

theorem name_inj {q : List Nat} (x y : Nat) (e : name q x = name q y) : x = y := by
  unfold name at e
  by_cases hx : x ∈ q <;> by_cases hy : y ∈ q
  · rw [ite_eq_left hx, ite_eq_left hy] at e; exact pos_inj hx hy e
  · rw [ite_eq_left hx, ite_eq_right hy] at e; have := Missing.pos_lt hx; omega
  · rw [ite_eq_right hx, ite_eq_left hy] at e; have := Missing.pos_lt hy; omega
  · rw [ite_eq_right hx, ite_eq_right hy] at e; omega

theorem name_list {q : List Nat} (hq : q.Nodup) : q.map (name q) = List.range q.length := by
  have e : ∀ x ∈ q, name q x = 0 + pos x q := fun x hx => (ite_eq_left hx).trans (Nat.zero_add _).symm
  rw [List.map_congr_left e, pos_list hq]
  exact List.range_eq_range'.symm

/-- The table under these names. -/
theorem named {ws gone : List Word} {xs q : List Nat} (S : Lacks ws gone xs) (hq : q.Nodup) (hm : ∀ x, x ∈ xs ↔ x ∈ q) :
    Lacks (ws.map (List.map (name q))) (gone.map (List.map (name q))) (List.range q.length) :=
  name_list hq ▸ (S.congr hm).map name_inj

/-! ## Three fields -/

/-- Without choices for the demands of the absent words there is no table. -/
theorem none_of {ws gone : List Word} {xs : List Nat} (S : Lacks ws gone xs) (hg : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ xs)
    {G : List Word} (P : Part ws G) (h : contexts xs gone gone (asked xs gone) [G] = []) : False := by
  obtain ⟨_, hC, _⟩ := contexts_sound S hg (no := gone) S.absent mem_asked ⟨G, List.mem_singleton_self _, P⟩
  rw [h] at hC
  cases hC

/-- The six orders of three letters. -/
def threes : List Word := (seqs [0, 1, 2] 3).filter fun v => Nat.beq v.length 3

theorem three_ok : ∀ q ∈ threes, q = [2, 1, 0] ∨
    contexts (List.range 3) [[0, 1, 2], q] [[0, 1, 2], q] (asked (List.range 3) [[0, 1, 2], q]) [[[]]] = [] := by
  decide +kernel

/-- **One of two absent tails with the same three fields is the other one read backwards**, whatever other fields there
are. -/
theorem turned_back {ws : List Word} {xs p q : List Nat} (S : Lacks ws [p, q] xs) (hp : p.Nodup) (hq : q.Nodup)
    (ho : ∀ x ∈ p, x ∈ xs) (h₃ : p.length = 3) (same : ∀ x, x ∈ p ↔ x ∈ q) : q = p.reverse := by
  have N := named (S.within ho) hp fun _ => Iff.rfl
  have len : q.length = 3 := (Absent.perm_of hq hp fun x => (same x).symm).length_eq.trans h₃
  have inj := name_inj (q := p)
  have e : p.map (name p) = [0, 1, 2] := (name_list hp).trans (h₃ ▸ rfl)
  have hq' : (q.map (name p)).Nodup := nodup_map hq fun x _ y _ => inj x y
  have mem : ∀ x ∈ q.map (name p), x ∈ [0, 1, 2] := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact e ▸ List.mem_map_of_mem ((same y).mpr hy)
  have len' : (q.map (name p)).length = 3 := (List.length_map _).trans len
  rw [show [p, q].map (List.map (name p)) = [p.map (name p), q.map (name p)] from rfl, e, h₃] at N
  rcases three_ok (q.map (name p)) (List.mem_filter.mpr
    ⟨mem_seqs_of hq' mem (Nat.le_of_eq len'), by rw [len']; rfl⟩) with h | h
  · refine (List.map_inj_right fun x y => inj x y).mp (h.trans ?_)
    rw [List.map_reverse, e]; rfl
  · refine (none_of N (fun g hg => ?_) ⟨List.pairwise_singleton _ _, fun v hv => List.mem_singleton.mp hv ▸ N.empty⟩ h).elim
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨by decide, by decide⟩
    · cases List.mem_singleton.mp hg
      exact ⟨hq', fun x hx => (by decide : ∀ x ∈ [0, 1, 2], x ∈ List.range 3) x (mem x hx)⟩

/-! ## Six fields -/

/-- The absent words of the search. -/
def gone : List Word := [[0, 1, 2], [2, 1, 0]]

theorem gone_ok : ∀ g ∈ gone, g.Nodup ∧ ∀ x ∈ g, x ∈ List.range 6 := by decide

/-- The form that the search needs. -/
structure Normal (ws : List Word) : Prop where
  table : Lacks ws gone (List.range 6)
  one : [0, 1] ∈ ws
  two : [2, 0] ∈ ws
  low : [3, 4] ∈ ws
  mid : [3, 5] ∈ ws
  high : [4, 5] ∈ ws

/-- **Names**: the absent tails become `0, 1, 2` and `2, 1, 0`, and the pairs of the other fields run forwards. -/
theorem forwards {xs : List Nat} (hx : xs.Nodup) (hl : xs.length = 6) {ws : List Word} {a b c : Nat} (hw : [a, b, c].Nodup)
    (ho : ∀ x ∈ [a, b, c], x ∈ xs) (S : Lacks ws [[a, b, c], [c, b, a]] xs) :
    ∃ ws' : List Word, Lacks ws' gone (List.range 6) ∧ [3, 4] ∈ ws' ∧ [3, 5] ∈ ws' ∧ [4, 5] ∈ ws' := by
  have T := S.face (i := a) (fun g hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact List.mem_cons_self
    · cases List.mem_singleton.mp hg
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (ys := without a xs) fun y hy => mem_without.mp hy
  have hr₀ : (xs.filter fun x => decide (x ∉ [a, b, c])).Nodup := hx.sublist List.filter_sublist
  have p := arrange_perm (keep (without a xs) ws) (xs.filter fun x => decide (x ∉ [a, b, c]))
  have R := T.arrange_runs hr₀ fun y hy => mem_without.mpr
    ⟨(List.mem_filter.mp hy).1, fun e => of_decide_eq_true (List.mem_filter.mp hy).2 (e ▸ List.mem_cons_self)⟩
  generalize arrange (keep (without a xs) ws) (xs.filter fun x => decide (x ∉ [a, b, c])) = r at p R
  have mem {x : Nat} : x ∈ r ↔ x ∈ xs ∧ x ∉ [a, b, c] := by rw [p.mem_iff, List.mem_filter, decide_eq_true_iff]
  have hq : ([a, b, c] ++ r).Nodup :=
    List.nodup_append.mpr ⟨hw, p.nodup_iff.mpr hr₀, fun x hx y hy e => (mem.mp hy).2 (e ▸ hx)⟩
  have hm : ∀ x, x ∈ xs ↔ x ∈ [a, b, c] ++ r := fun x => by
    rw [List.mem_append, mem]
    by_cases e : x ∈ [a, b, c]
    · exact ⟨fun _ => .inl e, fun _ => ho x e⟩
    · exact ⟨fun h => .inr ⟨h, e⟩, fun h => (h.resolve_left e).1⟩
  have len := (Absent.perm_of hx hq hm).length_eq.symm.trans hl
  have N := named S hq hm
  have m := name_list hq
  rw [len] at N m
  generalize name ([a, b, c] ++ r) = f at N m
  have m : ([a, b, c] ++ r).map f = [0, 1, 2] ++ [3, 4, 5] := m
  rw [List.map_append] at m
  obtain ⟨m₁, m₂⟩ := List.append_inj m rfl
  have e : [[a, b, c], [c, b, a]].map (List.map f) = gone := by
    show [[a, b, c].map f, [a, b, c].reverse.map f] = _
    rw [List.map_reverse, m₁]; rfl
  rw [e] at N
  have len : r.length = 3 := (List.length_map f).symm.trans (congrArg List.length m₂)
  match r, len, m₂, R with
  | [d, e, g], _, m₂, R =>
    obtain ⟨e₁, m₂⟩ := List.cons.inj m₂
    obtain ⟨e₂, m₂⟩ := List.cons.inj m₂
    obtain ⟨e₃, _⟩ := List.cons.inj m₂
    obtain ⟨h₁, R⟩ := List.pairwise_cons.mp R
    have pair {x y i j : Nat} (h : [x, y] ∈ keep (without a xs) ws) (hi : f x = i) (hj : f y = j) :
        [i, j] ∈ ws.map (List.map f) := List.mem_map.mpr ⟨_, (mem_keep.mp h).1, by rw [← hi, ← hj]; rfl⟩
    exact ⟨_, N, pair (h₁ e List.mem_cons_self) e₁ e₂, pair (h₁ g (List.mem_cons_of_mem _ List.mem_cons_self)) e₁ e₃,
      pair ((List.pairwise_cons.mp R).1 g List.mem_cons_self) e₂ e₃⟩

/-- `0` and `2` change places. -/
def crossed (x : Nat) : Nat := if x < 3 then 2 - x else x

theorem crossed_crossed (x : Nat) : crossed (crossed x) = x := by
  unfold crossed
  repeat' split
  all_goals omega

section
variable {ws : List Word} (S : Lacks ws gone (List.range 6))
include S

/-- **The table read backwards**, with the names of step REP95's `turned`: the absent words stay. -/
theorem back : Lacks ((ws.map List.reverse).map (List.map Missing.turned)) gone (List.range 6) :=
  (S.mirror.map (f := Missing.turned) fun x y e => by rw [← Missing.turned_turned x, e, Missing.turned_turned]).congr
    (by
      rw [show (List.range 6).map Missing.turned = [2, 1, 0, 5, 4, 3] by decide]
      intro x
      exact ⟨(by decide : ∀ x ∈ [2, 1, 0, 5, 4, 3], x ∈ List.range 6) x,
        (by decide : ∀ x ∈ List.range 6, x ∈ [2, 1, 0, 5, 4, 3]) x⟩)

/-- **The first and the last field change places**: so do the absent words. -/
theorem across : Lacks (ws.map (List.map crossed)) gone (List.range 6) :=
  (S.map (f := crossed) fun x y e => by rw [← crossed_crossed x, e, crossed_crossed]).swap.congr
    (by
      rw [show (List.range 6).map crossed = [2, 1, 0, 3, 4, 5] by decide]
      intro x
      exact ⟨(by decide : ∀ x ∈ [2, 1, 0, 3, 4, 5], x ∈ List.range 6) x,
        (by decide : ∀ x ∈ List.range 6, x ∈ [2, 1, 0, 3, 4, 5]) x⟩)

omit S in
theorem mem_back {v u : Word} (hv : v ∈ ws) (e : v.reverse.map Missing.turned = u) :
    u ∈ (ws.map List.reverse).map (List.map Missing.turned) := List.mem_map.mpr ⟨_, List.mem_map_of_mem hv, e⟩

omit S in
theorem mem_across {v u : Word} (hv : v ∈ ws) (e : v.map crossed = u) : u ∈ ws.map (List.map crossed) :=
  List.mem_map.mpr ⟨_, hv, e⟩

/-- Two of the eight ways in which the three pairs can run are impossible. -/
theorem no_way {G : List Word} (hG : G = [[], [0, 1], [0, 2], [1, 2]] ∨ G = [[], [1, 0], [2, 0], [2, 1]])
    (hs : ∀ v ∈ G, v ∈ ws) : False := by
  refine none_of S gone_ok ⟨?_, hs⟩ ?_
  · rcases hG with rfl | rfl <;> decide
  · rcases hG with rfl | rfl <;> decide +kernel

/-- **Each table has the form that the search needs**, under other names or also read backwards. -/
theorem normal (h₁ : [3, 4] ∈ ws) (h₂ : [3, 5] ∈ ws) (h₃ : [4, 5] ∈ ws) : ∃ ws' : List Word, Normal ws' := by
  have a := S.either (i := 0) (j := 1) (by decide) (by decide) (by decide) (by decide)
  have b := S.either (i := 0) (j := 2) (by decide) (by decide) (by decide) (by decide)
  have c := S.either (i := 1) (j := 2) (by decide) (by decide) (by decide) (by decide)
  have all {x y z : Word} (hx : x ∈ ws) (hy : y ∈ ws) (hz : z ∈ ws) : ∀ v ∈ [[], x, y, z], v ∈ ws := fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact S.empty
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hx
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hy
    · exact List.mem_singleton.mp hv ▸ hz
  rcases b with b | b
  · rcases a with a | a
    · rcases c with c | c
      · exact (no_way S (.inl rfl) (all a b c)).elim
      · exact ⟨_, across S, mem_across c rfl, mem_across b rfl, mem_across h₁ rfl, mem_across h₂ rfl, mem_across h₃ rfl⟩
    · exact ⟨_, across (back S), mem_across (mem_back a rfl) rfl, mem_across (mem_back b rfl) rfl,
        mem_across (mem_back h₃ rfl) rfl, mem_across (mem_back h₂ rfl) rfl, mem_across (mem_back h₁ rfl) rfl⟩
  · rcases a with a | a
    · exact ⟨ws, S, a, b, h₁, h₂, h₃⟩
    · rcases c with c | c
      · exact ⟨_, back S, mem_back c rfl, mem_back b rfl, mem_back h₃ rfl, mem_back h₂ rfl, mem_back h₁ rfl⟩
      · exact (no_way S (.inr rfl) (all a b c)).elim

end

/-- **From any table for six fields or more** that lacks two tails with the same three fields. -/
theorem normal_of {ws : List Word} {xs p q : List Nat} (hx : xs.Nodup) (hl : 6 ≤ xs.length) (S : Lacks ws [p, q] xs)
    (hp : p.Nodup) (hq : q.Nodup) (ho : ∀ x ∈ p, x ∈ xs) (h₃ : p.length = 3) (same : ∀ x, x ∈ p ↔ x ∈ q) :
    ∃ ws' : List Word, Normal ws' := by
  cases turned_back S hp hq ho h₃ same
  obtain ⟨ys, hy, hl, hpy, hs⟩ := Missing.six_of hx hl hp ho h₃
  have S := S.within hs
  match p, h₃, hp, hpy, S with
  | [a, b, c], _, hp, hpy, S =>
    obtain ⟨_, S', h₁, h₂, h₃⟩ := forwards hy hl hp hpy S
    exact normal S' h₁ h₂ h₃

end Pairs

end Cleap.Trace.Obs.FieldsEnv
