import Cleap.Bridge.M222Later
import Cleap.Bridge.M223Rounds

/-!
# Cleap.Bridge.M229Steps: the search for a bound that isn't there (step M229, an experiment)

doc/TASK-LEAN-AFTER-1702.md M229; doc/reports/REPORT-M229.md. Two different things are said of an unknown, and this module keeps them apart.

* **About the guards**: `Grows rows j y`, a direction in which the unknown grows and no row does. With one feasible point it follows that no number is a limit (`Grows.endless`). Without one, every number is a limit (`vacuous`).
* **About the search**: `never_bounded`: where the facts have such a direction, `Tab.bound` doesn't end with a largest value. This needs no feasible point.

`near_uses`: **how many steps the search takes**, if some unknowns are above 0 at every feasible point (`Above`). Such an unknown is never a column of a corner, so that fewer choices of columns are left.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M229Steps

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (Tab Eqn State)
open Cleap.Bridge.M87Exact (view)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M187Enough (Fine all all_length)
open Cleap.Bridge.M204Bound
open Cleap.Bridge.M213Fact (Under cap)
open Cleap.Bridge.M222Sum (Seat amount)

variable {n j : Nat} {gs : List Con} {st : State} {t u : Tab} {rows : List Row}

/-! ## About the guards -/

/-- **A direction in which the unknown `j` grows for ever**, as whole numbers. At `h = 0` a side has no constant: it is what the row gains. -/
structure Grows (rows : List Row) (j : Nat) (y : Nat → Nat) : Prop where
  up : 0 < y j
  flat : ∀ r ∈ rows, side (fun i => y i) 0 r ≤ 0

/-- Fractions of 0 or more that satisfy the rows, with the denominator `h`. -/
structure Feasible (rows : List Row) (x : Nat → Nat) (h : Nat) : Prop where
  pos : 0 < h
  holds : ∀ r ∈ rows, side (fun i => x i) h r ≤ 0

theorem view_line (a b : Int) (i : Nat) : ∀ (cs : List Int) (C D : Nat → M87Exact.Vec), view (fun c => fun k => a * C c k + b * D c k) cs i = a * view C cs i + b * view D cs i
  | [], _, _ => by show (0 : Int) = a * 0 + b * 0; omega
  | c :: cs, C, D => by
    show c * (a * C 0 i + b * D 0 i) + view _ cs i = a * (c * C 0 i + view _ cs i) + b * (c * D 0 i + view _ cs i)
    rw [view_line a b i cs (fun c => C (c + 1)) fun c => D (c + 1), Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_left_comm c a, Int.mul_left_comm c b]; omega

/-- A side is linear in its numbers and the denominator. -/
theorem side_step (X Y : Nat → Int) (h T : Int) (r : Row) : side (fun i => X i + T * Y i) h r = side X h r + T * side Y 0 r := by
  have := view_line 1 T 0 (r.2 :: r.1) (place X h) (place Y 0)
  rw [Int.one_mul] at this
  refine Eq.trans ?_ this
  refine congrArg (fun C => view C (r.2 :: r.1) 0) (funext fun c => funext fun _ => ?_)
  cases c with
  | zero => show h = 1 * h + T * 0; omega
  | succ c => show X c + T * Y c = 1 * X c + T * Y c; rw [Int.one_mul]

/-- **No number is a limit for the unknown**: from the feasible point the direction goes past each. Both are needed (`vacuous`). -/
theorem Grows.endless {y x : Nat → Nat} {h : Nat} (G : Grows rows j y) (F : Feasible rows x h) (B : Nat) : ¬ Under rows j B := fun H => by
  have pos : (0 : Int) < h := Int.ofNat_lt.mpr F.pos
  have T0 : (0 : Int) ≤ (B + 1 : Int) * h := Int.mul_nonneg (by omega) (Int.le_of_lt pos)
  have := H (fun i => x i + ((B + 1 : Int) * h) * y i) h pos (fun k => Int.add_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg T0 (Int.natCast_nonneg _))) fun r hr => by
    rw [side_step]
    have h1 := F.holds r hr
    have h2 := Int.mul_nonneg T0 (Int.neg_nonneg_of_nonpos (G.flat r hr))
    rw [Int.mul_neg] at h2; omega
  have up := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ y j from Int.ofNat_le.mpr G.up) T0
  have := Int.natCast_nonneg (x j)
  omega

/-- **Where no fractions satisfy the rows, every number is a limit**, whatever directions there are. -/
theorem vacuous (a : Against rows) (j B : Nat) : Under rows j B := fun Y h hh hY hold => absurd hold (a Y h hh hY)

/-- The unknown is above 0 wherever the rows hold. -/
def Above (rows : List Row) (j : Nat) : Prop := ∀ (Y : Nat → Int) (h : Int), 0 < h → (∀ k, 0 ≤ Y k) → (∀ r ∈ rows, side Y h r ≤ 0) → 0 < Y j

/-- It is a contradiction of the rows with `j ≤ 0`. -/
theorem above_iff (hj : j < n) : Above rows j ↔ Against (rows ++ [cap n j 0]) := by
  have e : ∀ (Y : Nat → Int) (h : Int), side Y h (cap n j 0) = Y j := fun Y h => by rw [M213Second.side_cap hj]; show Y j - 0 * h = _; rw [Int.zero_mul, Int.sub_zero]
  constructor
  · intro A Y h hh hY hold
    have h1 := A Y h hh hY fun r hr => hold r (List.mem_append_left _ hr)
    have h2 := hold _ (List.mem_append_right _ (.head _))
    rw [e] at h2; omega
  · intro A Y h hh hY hold
    refine Int.not_le.mp fun c => A Y h hh hY fun r hr => ?_
    rcases List.mem_append.mp hr with hr | hr
    · exact hold r hr
    · rw [List.mem_singleton.mp hr, e]; exact c

/-- More rows keep it. -/
theorem Above.more {rows' : List Row} (A : Above rows j) (h : ∀ r ∈ rows, r ∈ rows') : Above rows' j := fun Y k hk hY hold => A Y k hk hY fun r hr => hold r (h r hr)

/-! ## About the search -/

/-- **The search doesn't end with a largest value** where the facts have a direction. This is no claim that they have a solution: the corner it starts from is one. -/
theorem never_bounded (told : Told n gs st) (S : Seat n gs st t) (hj : j < n) {y : Nat → Nat} (G : Grows (st.facts.map (·.2)) j y) {fuel k : Nat} {r : Eqn} : t.bound j fuel ≠ (.bounded u r, k) := fun e => by
  have S' := S.bound j fuel
  rw [e] at S'
  obtain ⟨S', hr, ho⟩ := S'
  have g := S'.stand.fine.good
  have := (S'.aimed told hj).most (fun cj m => by rw [List.mem_singleton.mp m]; exact hj) hr ho (M222Later.ends_up g hr e) (Y := fun i => y i) (h := 0) (fun _ => Int.natCast_nonneg _)
    fun f hf => G.flat _ (List.mem_map_of_mem hf)
  have am : amount [(1, j)] (fun i => (y i : Int)) = y j := by show 1 * (y j : Int) + 0 = _; omega
  rw [am, Int.mul_zero] at this
  have := Int.mul_pos (Int.ofNat_lt.mpr G.up) g.pos
  omega

/-- **An unknown that is above 0 is no column of a corner**, since the columns are 0 there. -/
theorem no_column (S : Stand n gs st t) (A : Above (st.facts.map (·.2)) j) : Src.unknown j ∉ t.columns := fun m => by
  obtain ⟨h1, h2⟩ := S.fit.facts S.low
  have := A (fun i => -value t (.unknown i)) t.den S.fine.good.pos (fun i => by have := h1 (.unknown i); omega) fun r hr => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr; exact h2 f hf
  rw [value_column S.fine.clean m] at this; omega

/-- Each table on the way is a corner. -/
theorem walk_stand : ∀ {len : Nat} {t u : Tab}, Walk (.unknown j) len t u → Stand n gs st t → Stand n gs st u
  | _, _, _, .nil _, S => S
  | _, _, _, .cons h r, S => walk_stand r
    ⟨S.fit.pivot h.mem h.nz, S.low.pivot S.fit.real.good h.mem h.pos h.least, h.fine S.fine, List.length_set.trans S.width⟩

/-- The steps that are always enough for the bound of one unknown, in a round with `m` facts and with `l` unknowns above 0. -/
def near (n l m : Nat) : Nat := choose (n + m - l) n - 1

/-- **Fewer steps than there are choices of columns among the other names.** -/
theorem walk_near {lifted : List Nat} (nd : lifted.Nodup) (hl : ∀ i ∈ lifted, i < n ∧ Above (st.facts.map (·.2)) i) {len : Nat} (w : Walk (.unknown j) len t u) (S : Stand n gs st t) :
    len < choose (n + st.facts.length - lifted.length) n := by
  have f := S.fine
  have once_ : Fine (once (all n st)) t := { f with columns := fun s h => mem_once.mpr (f.columns s h), owners := fun r h => mem_once.mpr (f.owners r h) }
  have l : LowBut (.unknown j) t := fun r hr _ => S.low r hr
  let out : List Src := lifted.map .unknown
  let rest := (once (all n st)).filter fun s => !out.contains s
  have mem : ∀ s, s ∈ rest ↔ s ∈ once (all n st) ∧ s ∉ out := fun s => by
    refine List.mem_filter.trans (and_congr_right fun _ => ?_)
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  have size : rest.length + lifted.length ≤ n + st.facts.length := by
    have nd' : (rest ++ out).Nodup := List.nodup_append.mpr ⟨(once_nodup _).filter _, by
      refine List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (Src.unknown.inj e)) nd), fun a ha b hb e => ((mem a).mp ha).2 (e ▸ hb)⟩
    have := nodup_le (ys := all n st) nd' fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact mem_once.mp ((mem s).mp hs).1
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
        exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr (hl i hi).1))
    rwa [List.length_append, all_length, List.length_map] at this
  obtain ⟨ks, e, nd, every⟩ := w.keys once_ l
  have := nodup_le (ys := picks rest n) nd fun k hk => by
    obtain ⟨m, v, w, rfl⟩ := every k hk
    have V := walk_stand w S
    have same : key (once (all n st)) v = rest.filter (v.columns.contains ·) := by
      refine Eq.trans (List.filter_congr fun s hs => ?_) (List.filter_filter ..).symm
      cases c : v.columns.contains s with
      | false => rfl
      | true =>
        have : s ∉ out := fun hs => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
          exact no_column V (hl i hi).2 (List.contains_iff_mem.mp c)
        rw [Bool.true_and, eq_comm, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]; exact this
    have hl := (key_length (once_nodup _) (w.fine once_ l).1).trans V.width
    have := filter_picks (v.columns.contains ·) rest
    rw [← same, hl] at this
    exact same ▸ this
  rw [picks_length] at this
  exact Nat.lt_of_lt_of_le (by omega) (choose_mono n (show rest.length ≤ _ by omega))

/-- **The search for a bound uses at most `near` steps**, with any limit. -/
theorem near_uses {lifted : List Nat} (nd : lifted.Nodup) (hl : ∀ i ∈ lifted, i < n ∧ Above (st.facts.map (·.2)) i) (S : Stand n gs st t) (j fuel : Nat) :
    fuel ≤ (t.bound j fuel).2 + near n lifted.length st.facts.length := by
  have w := bound_walk j fuel S.fine (Prod.eta (t.bound j fuel)).symm
  revert w
  unfold near
  generalize t.bound j fuel = r
  obtain ⟨b, left⟩ := r
  cases b with
  | bounded u r | unbounded u => exact fun ⟨len, e, w⟩ => by rw [e]; exact Nat.add_le_add_left (Nat.le_sub_one_of_lt (walk_near nd hl w S)) _
  | spent => exact fun ⟨u, w⟩ => Nat.le_trans (Nat.le_sub_one_of_lt (Nat.lt_of_succ_lt (walk_near nd hl w S))) (Nat.le_add_left ..)

/-- **The way to the first corner, or to a contradiction, uses at most `way` steps**, with any limit. -/
theorem settle_uses (told : Told n gs st) (fuel : Nat) : fuel ≤ ((M30Bound.start n st.facts).settle fuel).2 + M223Steps.way n st.facts.length := by
  by_cases c : M223Steps.way n st.facts.length ≤ fuel
  · obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le c
    rcases M223Steps.settle_decides told (Nat.le_refl _) with ⟨u, r, k, h, -⟩ | ⟨u, k, h, -⟩
    · rw [M70Probe.settle_more extra h nofun]; dsimp only; omega
    · rw [M70Probe.settle_more extra h nofun]; dsimp only; omega
  · omega

end Cleap.Bridge.M229Steps
