import Cleap.Bridge.REP122Weigh

/-!
# Cleap.Bridge.REP122Runs: nine tests where many runs of `x₂` show one value (step REP122)

Brief REP122 of the work packages after #1147 (#1203); doc/DESIGN.md D24, D33, Q22. All runs of `x₂` show one value,
and there is no bound on their number.

* **`Weighed`**: a condition on the environment alone, with a weight for each side of a choice and a tree `q` that
  some runs of `x₂` leave. Ends that are fewer than the runs of `x₂` are also lighter, and lighter ends show `q`
  often.
* `half_w`: then of two pieces that pass the tests, the one with the lighter ends has at most as many own runs.
* **`enough_weighed`**: so there are always enough ends.
* **`Full₂`, `Weighed₂`, `More`**: the same for programs, decided by a kernel computation. **`more_env`**: then the
  nine tests give `y` and `2y` in one environment, wherever the pieces toss.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open KicsLean Uses
open Tr

section Condition

variable {S : Type} {W : World S} {s : S} {R R' : Pc} {w : Bool} {ω : Wt} {q : Tr (Bool × Bool)}

/-- What is counted of some ends: their number, their weight, and the weight of those that show `q`. -/
abbrev Load := Nat × Nat × Nat

def joinLoad (ω : Wt) (p : Option Nat) (a b : Load) : Load :=
  (a.1 + b.1, ω p false * a.2.1 + ω p true * b.2.1, ω p false * a.2.2 + ω p true * b.2.2)

def oneLoad (L : List (Tr (Bool × Bool))) (w : Bool) (q t : Tr (Bool × Bool)) : List Load :=
  if t ∈ L ∨ t = .leaf (false, w) ∨ t = .leaf (true, w) then [(1, 1, if t = q then 1 else 0)] else []

/-- All ways to show with ends after `x₂` what the start shows. -/
def loads (W : World S) (s : S) (w : Bool) (ω : Wt) (q : Tr (Bool × Bool)) : List Load :=
  tiles (oneLoad (shown W w (W.ask true s)) w q) (joinLoad ω) (look W s)

theorem gather_load : ∀ D : Tr (Bool × S), gather (joinLoad ω) (fun y => (1, 1, hits W q y)) D =
    (D.size, wsize ω D, wsum ω (hits W q) D)
  | .leaf _ => rfl
  | .node _ l r => by
    unfold gather
    rw [gather_load l, gather_load r]; rfl

theorem cut_load (o : One W s w) (l : Late W s) {x : Bool × S} {D : Tr (Bool × S)} (c : Cut W s R R' x D) :
    (D.size, wsize ω D, wsum ω (hits W q) D) ∈ loads W s w ω q := by
  unfold loads
  rw [← c.start, look_same c.rests, ← gather_load]
  refine tiles_mem fun y hy => ?_
  have k := c.knows o l y hy
  have h : hits W q y = if look W y.2 = q then 1 else 0 := by
    unfold hits
    by_cases e : look W y.2 = q
    · rw [ite_eq_left e, ite_eq_left ⟨⟨w, k⟩, e⟩]
    · rw [ite_eq_right e, ite_eq_right fun h => e h.2]
  unfold oneLoad
  rw [c.start, ite_eq_left (past_look (c.past y hy) k), h]
  exact List.mem_singleton_self _

/-- **The condition on the environment.** `ω` are the weights, and `q` is a tree that some runs of `x₂` leave. Ends
that are fewer than the runs of `x₂` are lighter than they are, and ends that are lighter show `q` often. -/
structure Weighed (W : World S) (s : S) (w : Bool) (ω : Wt) (q : Tr (Bool × Bool)) : Prop where
  one : One W s w
  fair : Fair W s ω
  big : Waits q
  some : 1 ≤ wsum ω (hits W q) (W.ask true s)
  few : ∀ a ∈ loads W s w ω q, 2 ≤ a.1 → a.1 < (W.ask true s).size → a.2.1 < wsize ω (W.ask true s)
  often : ∀ a ∈ loads W s w ω q, 2 ≤ a.1 → a.2.1 < wsize ω (W.ask true s) →
    wsum ω (hits W q) (W.ask true s) * (wsize ω (W.ask true s) - 1) ≤ (wsize ω (W.ask true s) - a.2.1) * a.2.2

/-! ## Why it does -/

theorem both_ge_w (pos : Counts ω) (h : Weighed W s w ω q) : wsize ω (W.ask true s) + 1 ≤ wboth W s ω := by
  refine Nat.le_trans (Nat.add_le_add_left h.some _) ?_
  unfold wboth wsize
  rw [← h.fair.sum fun _ => 1, ← wsum_add]
  refine wsum_le fun t ht => ?_
  show 1 + hits W q t ≤ wsize ω (W.ask false t.2)
  by_cases k : Knows W false t.2
  · rw [hits_zero h.big k]
    exact wsize_pos pos _
  · have := Nat.le_trans (two_of_not k) (sum_le_wsum pos _)
    refine Nat.le_trans ?_ this
    unfold hits
    split <;> decide

theorem opens_pos_w (pos : Counts ω) (l : Late W s) {x : Bool × S} (hx : (run W R s).Mem x) (e : x.2 = s) :
    1 ≤ wsum ω (opens W) (run W R s) := Nat.le_trans (opens_pos l.wait hx e) (sum_le_wsum pos _)

/-- **Where one piece ends at the start, and the other one goes on with lighter ends**, the other one has at most as
many own runs without `x₁`. If they have equally many, the other one never ends at the start. -/
theorem half_w (pos : Counts ω) (h : Weighed W s w ω q) (l : Late W s) (hR : Loc W s R R' R R') {x : Bool × S}
    {D : Tr (Bool × S)} (c : Cut W s R R' x D) (few : wsize ω D < wsize ω (W.ask true s)) :
    wskip ω w R' ≤ wskip ω w R ∧ (wskip ω w R' = wskip ω w R → wsum ω (opens W) (run W R' s) = 0) ∧
      ∀ x D, Cut W s R R' x D → wsize ω D < wsize ω (W.ask true s) := by
  have o := h.one
  have n := both_ge_w pos h
  have K := opens_pos_w pos l c.mem c.start
  have w₁ := wways_same o l h.fair R
  have w₂ := wways_opens (ω := ω) l R
  have e := c.wsize (ω := ω) o l hR
  have two : 2 ≤ wsize ω (W.ask true s) := Nat.le_trans (two_of_not l.wait) (sum_le_wsum pos _)
  -- all such places have ends of the same weight
  have a' : 1 ≤ wskip ω w R' := by
    refine Nat.pos_of_ne_zero fun z => ?_
    rw [z, Nat.zero_mul, Nat.zero_mul] at e
    have a : wskip ω w R * wsize ω (W.ask true s) ≤ wskip ω w R * wboth W s ω := Nat.mul_le_mul_left _ (by omega)
    have b : 2 * wsum ω (opens W) (run W R s) ≤ wsize ω (W.ask true s) * wsum ω (opens W) (run W R s) :=
      Nat.mul_le_mul_right _ two
    omega
  have same : ∀ x D', Cut W s R R' x D' → wsize ω D' = wsize ω D := fun x D' c' => by
    have e' := c'.wsize (ω := ω) o l hR
    exact Nat.eq_of_mul_eq_mul_left a' (by omega)
  have small : ∀ x D, Cut W s R R' x D → wsize ω D < wsize ω (W.ask true s) := fun x D' c' => same x D' c' ▸ few
  have h₄ := (cmp l hR hR id).wcount (ω := ω) l c.apart (q := q)
    (M := wsum ω (hits W q) (W.ask true s) * (wsize ω (W.ask true s) - 1)) (j := wsize ω (W.ask true s) - wsize ω D)
    (fun x D' c' => same x D' c' ▸ h.often _ (cut_load o l c') c'.two (small x D' c')) (fun _ => id) fun _ => id
  have h₅ := at_start_w (ω := ω) o l h.big R'
  obtain ⟨j, hj⟩ : ∃ j, wsize ω (W.ask true s) = wsize ω D + j := ⟨wsize ω (W.ask true s) - wsize ω D, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, wboth W s ω = wsize ω D + j + u := ⟨wboth W s ω - wsize ω (W.ask true s), by omega⟩
  rw [hj, Nat.add_sub_cancel_left] at h₄
  rw [hu] at e
  rw [hu, hj] at w₁
  rw [hj] at w₂
  have t := counts h.some (by omega) e w₁ w₂ h₄ h₅
  have i : wskip ω w R' ≤ wskip ω w R :=
    Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_right ..) t) (show 1 ≤ u by omega)
  refine ⟨i, fun e => ?_, small⟩
  rw [e] at t
  have : j * wsum ω (opens W) (run W R' s) = 0 := by omega
  exact (Nat.mul_eq_zero.mp this).elim (fun h => by omega) id

/-- **The ends are enough for any two pieces that pass the tests.** There is no bound on the number of runs. -/
theorem enough_weighed (pos : Counts ω) (h : Weighed W s w ω q) (l : Late W s) (hR : Loc W s R R' R R') :
    Enough W s R R' := by
  intro b D c v
  have o := h.one
  have kD := c.knows o l
  by_cases e : v = w
  · subst e
    rw [cnt_start_sum, sum_congr (g := fun _ => 1) fun t ht => cnt_kn (o t ht ▸ kn_of_mem ht),
      sum_congr (t := D) (g := fun _ => 1) fun y hy => cnt_kn (kD y hy)]
    refine Nat.le_of_not_lt fun few => ?_
    obtain ⟨i, z, small⟩ := half_w pos h l hR c (h.few _ (cut_load o l c) c.two few)
    have wide : ∀ x D', Cut W s R' R x D' → wsize ω (W.ask true s) ≤ wsize ω D' := fun x D' c' =>
      Nat.le_of_not_lt fun few' => by
        have a := z (Nat.le_antisymm i (half_w pos h l hR.symm c' few').1)
        have b := opens_pos_w pos l c'.mem c'.start
        omega
    have m := (cmp l hR hR id).wmore pos o l hR c.apart i small wide (fun _ => id) (fun _ => id) hR.rests hR.reruns
    have K := opens_pos_w pos l c.mem c.start
    have w₁ := wways_same o l h.fair R
    have w₂ := wways_same o l h.fair R'
    rw [← wtotal_start o l hR] at w₂
    change wways W s ω R' + _ ≤ wways W s ω R at m
    obtain ⟨u, hu⟩ : ∃ u, wboth W s ω = wsize ω (W.ask true s) + u :=
      ⟨_, (Nat.add_sub_cancel' (Nat.le_of_succ_le (both_ge_w pos h))).symm⟩
    rw [hu, Nat.mul_add] at w₁ w₂
    have := Nat.mul_le_mul_right u i
    omega
  · rw [cnt_start_sum, zero_sum fun t ht => cnt_other (kn_of_mem ht) fun h => e (h.symm.trans (o t ht))]
    exact Nat.zero_le _

end Condition

/-! ## For programs -/

variable {d : Tm [] Duo} {e e' : Part}

/-- The two shared fields of an environment. -/
abbrev world₂ (d : Tm [] Duo) : World State := fields d (placeOf d)

/-- **Ends that show what the start shows are never fewer than the runs of `x₂`**, for each value. -/
def Full₂ (d : Tm [] Duo) : Prop := Full (world₂ d) empty
instance : Decidable (Full₂ d) := inferInstanceAs (Decidable (Full _ _))

/-- The weight `x` for the first side of each choice and `y` for the second one, wherever it is. -/
def sides (x y : Nat) : Wt := fun _ b => cond b y x

/-- The tree that the run of `x₂` with the number `i` leaves, among those that show `w`. -/
def leftBy (d : Tm [] Duo) (w : Bool) (i : Nat) : Tr (Bool × Bool) :=
  (shown (world₂ d) w (second₂ d)).getD i (.leaf (false, w))

/-- **The condition `Weighed` with one weight for each side**, and the tree that the run with the number `i` leaves.
-/
def Weighed₂ (d : Tm [] Duo) (x y i : Nat) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧ ∃ w, Weighed (world₂ d) empty w (sides x y) (leftBy d w i)

instance (d : Tm [] Duo) (w : Bool) : Decidable (One (world₂ d) empty w) :=
  inferInstanceAs (Decidable (∀ t, (second₂ d).Mem t → t.1 = w))

instance {S : Type} (W : World S) (s : S) (w : Bool) (ω : Wt) (q : Tr (Bool × Bool)) [Decidable (One W s w)] :
    Decidable (Weighed W s w ω q) :=
  let M := wsize ω (W.ask true s)
  let C := wsum ω (hits W q) (W.ask true s)
  decidable_of_iff (One W s w ∧ Fair W s ω ∧ Waits q ∧ 1 ≤ C ∧
      (∀ a ∈ loads W s w ω q, 2 ≤ a.1 → a.1 < (W.ask true s).size → a.2.1 < M) ∧
      ∀ a ∈ loads W s w ω q, 2 ≤ a.1 → a.2.1 < M → C * (M - 1) ≤ (M - a.2.1) * a.2.2)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

instance (d : Tm [] Duo) (x y i : Nat) : Decidable (Weighed₂ d x y i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ∃ _, _))

/-- **The environments for which nine tests are proved to do**: those of step REP113, and the two kinds of this step.
-/
def More (d : Tm [] Duo) : Prop := Kinds d ∨ Full₂ d ∨ ∃ x y i, Weighed₂ d x y i

theorem more_enough (l : Late (world₂ d) empty) (k : More d) {R R' : Pc} (hR : Loc (world₂ d) empty R R' R R') :
    Enough (world₂ d) empty R R' := by
  rcases k with k | k | ⟨x, y, i, a, b, w, k⟩
  · exact kinds_enough l k hR
  · exact enough_full k
  · exact enough_weighed (fun _ b' => by cases b' <;> assumption) k l hR

/-- **In one environment of these kinds nine tests give `y` and `2y`**, wherever the pieces toss. -/
theorem more_env (k : More d) (h : ∀ ds ∈ nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' (word [false, true] [.res]) ∧ Same d d e e' (word [false, true] [.fld true, .res]) :=
  env_of (fun _ _ _ _ all => (leaves_or _ _).elim (fun l => nine_give l all) fun l =>
    nine_ends l all fun hR => ⟨more_enough l k hR, more_enough l k hR.symm⟩) h

end Cleap.Trace.Obs.FieldsEnv.Nine
