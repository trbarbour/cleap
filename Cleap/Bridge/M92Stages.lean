import Cleap.Bridge.M77Cut
import Cleap.Bridge.M87Run
import Cleap.Bridge.M92Joint

/-!
# Cleap.Bridge.M92Stages: how long the numbers get at each stage of the search (step M92)

doc/TASK-LEAN-AFTER-811.md M92; doc/reports/REPORT-M92.md. `M92Joint.find` checks tables, sums of the rounds, and the last sum. Here is what that says of **every** stage,
also of those that have no check of their own.

* `Stage`, `Caps.at`: the stages, and the bound for each, from the three limits and the number of unknowns.
* `Event.numbers`: what a stage makes, each number with its stage.
* `cut_ledger`: **where the extra bit of a cut goes**. Its sum can be a bit longer than its fact, the check reserves that bit, and the division gives it back.
* `walk_range`: **the divisors**. Each cut that the search asks for has a divisor from 2 to the largest coefficient of its fact. The loop sees to that, not a check.
* `find_covered`: **the bounds hold in every run**, whether it ends in a reply or at a limit.
* `final_fits`, `replay_fits`: the last sum, and the check of the finished derivation.

Of step M87 only the lengths of rows are used, and not that divisions are exact.
-/

namespace Cleap.Bridge.M92Stages

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round
open Cleap.Bridge.M30Bound (Reply Tab Eqn start lowest tryPoint push)
open Cleap.Bridge.M41Pair (Direction directions objective common)
open Cleap.Bridge.M46Allow (cut largest)
open Cleap.Bridge.M51Retire (propose Checked)
open Cleap.Bridge.M57Bits (len len_le len_mono len_div longest longest_le le_longest numbers)
open Cleap.Bridge.M66Width (size size_le size_mono formed loads exponent)
open Cleap.Bridge.M77Width (width width_le divide_width made)
open Cleap.Bridge.M83Sums (Engine Place cutBits firstHalf secondHalf)
open Cleap.Bridge.M92Joint

theorem len_size (z : Int) : len z = size z.natAbs := rfl

/-! ## The stages -/

inductive Stage where
  /-- A table, and what a pivot or a comparison makes. -/
  | table
  /-- The row for a sum of unknowns, while it is made. -/
  | objective
  /-- What is read off a table, with the steps to the common divisor. -/
  | terms
  /-- A sum of the rounds, a cut's included, and its division. -/
  | sum
  /-- The division of a row that was there. -/
  | single
  /-- A point on the rows. -/
  | point
  deriving DecidableEq, Repr

/-- **The bound for a stage**, in bits. -/
def _root_.Cleap.Bridge.M92Joint.Inner.at (c : Inner) (n : Nat) : Stage → Nat
  | .table | .terms => c.table
  | .objective => c.table + 1
  | .sum => c.rounds
  | .single => max c.table c.rounds
  | .point => 2 * c.table + exponent (n + 1)

/-- The running common divisors. -/
def gcds : Nat → List (Int × Src) → List Int
  | _, [] => []
  | g, p :: ps => (g.gcd p.1.natAbs : Nat) :: gcds (g.gcd p.1.natAbs) ps

/-- What it takes to try a point on one row: products, running sums, and the constant. -/
def dots : List Int → List Nat → List Int
  | c :: cs, x :: xs => (c * x) :: dot (c :: cs) (x :: xs) :: dots cs xs
  | _, _ => []

/-- The steps to the row for a sum of unknowns. -/
def steps (n : Nat) (t : Tab) (dir : Direction) : List Int :=
  (dir.flatMap fun p => (M57Bits.Tab.all t).map (p.1 * ·)) ++ (List.range (dir.length + 1)).flatMap fun i => numbers (objective n t (dir.take i))

/-- The row that is divided, and whether it is a sum. One fact that is taken once isn't added up. -/
def basis (n : Nat) (gs : List Con) (lines : List Line) (ps : List (Int × Src)) : Option (Row × Bool) := match ps with
  | [(1, s)] => match M23Round.find n gs lines lines.length s with
    | .ok r => some (r, false)
    | .error _ => none
  | _ => match total n (M23Round.find n gs lines lines.length) ps with
    | .ok r => some (r, true)
    | .error _ => none

/-- **Every number of a stage outside the tables**, with its stage. A sum without a row, for want of a source, has none here (as in step M66). -/
def _root_.Cleap.Bridge.M92Joint.Event.numbers (n : Nat) (gs : List Con) : Event → List (Stage × Int)
  | .objective t dir => (steps n t dir).map (.objective, ·)
  | .terms ps => (ps.map (·.1) ++ (lowest ps).map (·.1) ++ gcds 0 ps).map (.terms, ·)
  | .sum _ lines ps d => match basis n gs lines ps with
    | none => []
    | some (r, false) => (if d r ≤ 1 then [] else made (d r) r).map (.single, ·)
    | some (r, true) => (formed n (M23Round.find n gs lines lines.length) ps ++ if d r ≤ 1 then [] else made (d r) r).map (.sum, ·)
  | .point y => if y.length = n then (gs.flatMap fun g => dots g.cs y ++ [dot g.cs y + g.k]).map (.point, ·) else []

/-! ## Single stages -/

section One

variable {T : Nat}

theorem abs_le {z : Int} {k : Nat} : len z ≤ k ↔ z.natAbs ≤ 2 ^ k - 1 := by
  have := Nat.two_pow_pos k
  rw [len_le]; exact ⟨fun h => by omega, fun h => by omega⟩

theorem gcds_fit : ∀ (ps : List (Int × Src)) (g : Nat), len (g : Int) ≤ T → (∀ p ∈ ps, len p.1 ≤ T) → ∀ z ∈ gcds g ps, len z ≤ T
  | [], _, _, _, _, h => nomatch h
  | p :: ps, g, hg, hp, z, h => by
    have h1 : len ((g.gcd p.1.natAbs : Nat) : Int) ≤ T := by
      by_cases h0 : g = 0
      · rw [h0, Nat.gcd_zero_left]
        exact Nat.le_trans (len_mono (by rw [Int.natAbs_natCast]; exact Nat.le_refl _)) (hp p (.head _))
      · exact Nat.le_trans (len_mono (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact Nat.gcd_le_left _ (Nat.pos_of_ne_zero h0))) hg
    cases h with
    | head => exact h1
    | tail _ h => exact gcds_fit ps _ h1 (fun p hp' => hp p (.tail _ hp')) z h

theorem lowest_fit {ps : List (Int × Src)} (h : ∀ p ∈ ps, len p.1 ≤ T) : ∀ p ∈ lowest ps, len p.1 ≤ T := by
  unfold lowest
  dsimp only
  split
  · exact h
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact Nat.le_trans (len_div ..) (h q hq)

/-- **What is read off a table is no longer than the table**, down to the lowest terms. -/
theorem terms_fit {n : Nat} {gs : List Con} {c : Inner} {ps : List (Int × Src)} (h : ∀ p ∈ ps, len p.1 ≤ c.table) :
    ∀ x ∈ (Event.terms ps).numbers n gs, len x.2 ≤ c.at n x.1 := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  show len z ≤ c.table
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz; exact h p hp
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz; exact lowest_fit h p hp
  · exact gcds_fit ps 0 (Nat.zero_le _) h z hz

/-- The sum of the coefficients without their signs. -/
def weight (dir : Direction) : Nat := (dir.map (·.1.natAbs)).sum

theorem eqn_mem {t : Tab} {r : Eqn} (hr : r ∈ t.eqns) {z : Int} (hz : z ∈ numbers r) : z ∈ M57Bits.Tab.all t :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hz⟩)

theorem objective_abs {n : Nat} {t : Tab} {M : Nat} (h : ∀ z ∈ M57Bits.Tab.all t, z.natAbs ≤ M) : ∀ dir : Direction,
    ∀ z ∈ numbers (objective n t dir), z.natAbs ≤ weight dir * M := by
  have scale : ∀ (c z : Int), z.natAbs ≤ M → (c * z).natAbs ≤ c.natAbs * M := fun c z hz => by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hz
  have key : ∀ (dir : Direction) (z : Eqn) (K : Nat), (∀ x ∈ numbers z, x.natAbs ≤ K) →
      ∀ x ∈ numbers (dir.foldl (init := z) fun z (c, j) => match t.eqns.find? (·.owner == .unknown j) with
        | some r => ⟨z.owner, z.entries.zipWith (fun x y => x + c * y) r.entries, z.const + c * r.const⟩
        | none => ⟨z.owner, z.entries.zipWith (fun x s => if s == Src.unknown j then x - c * t.den else x) t.columns, z.const⟩), x.natAbs ≤ K + weight dir * M := by
    intro dir
    induction dir with
    | nil => intro z K hz x hx; exact Nat.le_trans (hz x hx) (Nat.le_add_right ..)
    | cons p dir ih =>
      obtain ⟨c, j⟩ := p
      intro z K hz x hx
      have e : K + weight ((c, j) :: dir) * M = K + c.natAbs * M + weight dir * M := by
        show K + (c.natAbs + weight dir) * M = _
        rw [Nat.add_mul, Nat.add_assoc]
      rw [e]
      refine ih _ (K + c.natAbs * M) ?_ x hx
      dsimp only
      intro x hx
      cases hf : t.eqns.find? (·.owner == .unknown j) with
      | some r =>
        rw [hf] at hx
        have hr := List.mem_of_find?_eq_some hf
        rcases List.mem_cons.mp hx with rfl | hx
        · have h1 := hz z.const (.head _)
          have h2 := scale c r.const (h _ (eqn_mem hr (.head _)))
          show (z.const + c * r.const).natAbs ≤ _
          omega
        · replace hx : x ∈ List.zipWith (fun x y => x + c * y) z.entries r.entries := hx
          rw [← List.map_uncurry_zip_eq_zipWith] at hx
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hx
          have h1 := hz a (.tail _ (List.of_mem_zip hab).1)
          have h2 := scale c b (h _ (eqn_mem hr (.tail _ (List.of_mem_zip hab).2)))
          show (a + c * b).natAbs ≤ _
          omega
      | none =>
        rw [hf] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_trans (hz z.const (.head _)) (Nat.le_add_right ..)
        · replace hx : x ∈ List.zipWith (fun x s => if s == Src.unknown j then x - c * t.den else x) z.entries t.columns := hx
          rw [← List.map_uncurry_zip_eq_zipWith] at hx
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hx
          have h1 := hz a (.tail _ (List.of_mem_zip hab).1)
          have h2 := scale c t.den (h _ (.head _))
          show (if (b == Src.unknown j) = true then a - c * t.den else a).natAbs ≤ _
          split <;> omega
  intro dir z hz
  have := key dir ⟨.unknown n, t.columns.map fun _ => 0, 0⟩ 0 (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_refl _
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact Nat.le_refl _) z hz
  rwa [Nat.zero_add] at this

theorem weight_take (dir : Direction) (i : Nat) : weight (dir.take i) ≤ weight dir := by
  induction dir generalizing i with
  | nil => rw [List.take_nil]; exact Nat.le_refl _
  | cons p dir ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact Nat.add_le_add_left (ih i) _

theorem weight_mem {dir : Direction} {p : Int × Nat} (h : p ∈ dir) : p.1.natAbs ≤ weight dir := by
  induction h with
  | head => exact Nat.le_add_right ..
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_add_left ..)

/-- **The row for a sum of two unknowns can be one bit longer than its table**, before anything has checked it. -/
theorem objective_fit {n : Nat} {gs : List Con} {c : Inner} {t : Tab} {dir : Direction} (h : M57Bits.Tab.size t ≤ c.table) (hd : weight dir ≤ 2) :
    ∀ x ∈ (Event.objective t dir).numbers n gs, len x.2 ≤ c.at n x.1 := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  show len z ≤ c.table + 1
  have hM : ∀ z ∈ M57Bits.Tab.all t, z.natAbs ≤ 2 ^ c.table - 1 := fun z hz => abs_le.mp (longest_le.mp h z hz)
  have two : z.natAbs ≤ 2 * (2 ^ c.table - 1) → len z ≤ c.table + 1 := fun h => by
    have := Nat.two_pow_pos c.table
    rw [len_le, Nat.pow_succ]; omega
  refine two ?_
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨p, hp, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (Nat.le_trans (weight_mem hp) hd) (hM y hy)
  · obtain ⟨i, -, hz⟩ := List.mem_flatMap.mp hz
    exact Nat.le_trans (objective_abs hM _ z hz) (Nat.mul_le_mul_right _ (Nat.le_trans (weight_take ..) hd))

/-- The search bounds one unknown from below, or a sum or difference of two. -/
theorem directions_weight {lim : M41Pair.Limits} {n : Nat} : ∀ dir ∈ directions lim n, weight dir ≤ 2 := by
  intro dir h
  unfold directions at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h; exact Nat.le_succ 1
    · cases h
  · split at h
    · obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨j, -, h⟩ := List.mem_flatMap.mp h
      unfold M41Pair.signs at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact Nat.le_refl 2
    · cases h

theorem dots_abs {M : Nat} : ∀ (cs : List Int) (y : List Nat), (∀ c ∈ cs, c.natAbs ≤ M) → (∀ v ∈ y, v ≤ M) →
    (dot cs y).natAbs ≤ y.length * (M * M) ∧ ∀ z ∈ dots cs y, z.natAbs ≤ y.length * (M * M)
  | [], _, _, _ => ⟨Nat.zero_le _, nofun⟩
  | _ :: _, [], _, _ => ⟨Nat.zero_le _, nofun⟩
  | c :: cs, x :: xs, hc, hy => by
    obtain ⟨h1, h2⟩ := dots_abs cs xs (fun c h => hc c (.tail _ h)) fun v h => hy v (.tail _ h)
    have h3 : (c * (x : Int)).natAbs ≤ M * M := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul (hc c (.head _)) (hy x (.head _))
    have e : (x :: xs).length * (M * M) = xs.length * (M * M) + M * M := Nat.succ_mul ..
    have h4 : (dot (c :: cs) (x :: xs)).natAbs ≤ (x :: xs).length * (M * M) := by
      show (c * x + dot cs xs).natAbs ≤ _
      omega
    refine ⟨h4, fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact h4
      · have := h2 z hz; omega

/-- **Trying a point has no check, but a bound**: twice the limit of the tables, and a few bits for the number of unknowns. -/
theorem point_fit {n : Nat} {gs : List Con} {c : Inner} {y : List Nat} (hg : ∀ g ∈ gs, width (g.cs, g.k) ≤ c.table) (hy : ∀ v ∈ y, len (v : Int) ≤ c.table) :
    ∀ x ∈ (Event.point y).numbers n gs, len x.2 ≤ c.at n x.1 := by
  intro x hx
  unfold Event.numbers at hx
  dsimp only at hx
  split at hx
  · rename_i hn
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    show len z ≤ 2 * c.table + exponent (n + 1)
    obtain ⟨g, hg', hz⟩ := List.mem_flatMap.mp hz
    have hw := width_le.mp (hg g hg')
    have hk := abs_le.mp hw.1
    obtain ⟨h1, h2⟩ := dots_abs (M := 2 ^ c.table - 1) g.cs y (fun c h => abs_le.mp (hw.2 c h)) fun v h => by have := abs_le.mp (hy v h); omega
    rw [hn] at h1 h2
    have hp := Nat.two_pow_pos c.table
    generalize hT : 2 ^ c.table = P at *
    have h5 : (n + 1) * (P * P) ≤ 2 ^ (2 * c.table + exponent (n + 1)) := by
      rw [Nat.pow_add, Nat.two_mul, Nat.pow_add, hT, Nat.mul_comm (n + 1)]
      exact Nat.mul_le_mul_left _ (M66Width.le_exponent _)
    have h6 : (P - 1) * (P - 1) + (P - 1) < P * P := by
      obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ]; omega
    have h7 : n * ((P - 1) * (P - 1)) ≤ n * (P * P) := Nat.mul_le_mul_left _ (by omega)
    have h8 : (n + 1) * (P * P) = n * (P * P) + P * P := Nat.succ_mul ..
    rw [len_le]
    have h9 : z.natAbs ≤ n * ((P - 1) * (P - 1)) + (P - 1) := by
      rcases List.mem_append.mp hz with hz | hz
      · exact Nat.le_trans (h2 z hz) (Nat.le_add_right ..)
      · rw [List.mem_singleton.mp hz]; dsimp only at hk; omega
    omega
  · cases hx

end One

/-! ## The sums of the rounds -/

section Sums

variable {n : Nat} {gs : List Con} {T R : Nat}

/-- The request's rows have an entry for each unknown and are no longer than the tables may be. -/
structure Given (n : Nat) (gs : List Con) (T : Nat) : Prop where
  one : 1 ≤ T
  length : ∀ g ∈ gs, g.cs.length = n
  width : ∀ g ∈ gs, width (g.cs, g.k) ≤ T

/-- The archive: step M23's check accepts it, and its rows are within `W`. -/
structure Archive (n : Nat) (gs : List Con) (W : Nat) (ls : List Line) : Prop where
  checked : Checked n gs ls
  length : ∀ l ∈ ls, l.says.1.length = n
  width : ∀ l ∈ ls, width l.says ≤ W

abbrev look (n : Nat) (gs : List Con) (ls : List Line) : Src → Except Why Row := M23Round.find n gs ls ls.length

theorem look_length {W : Nat} {ls : List Line} (a : Archive n gs W ls) {s : Src} {r : Row} (h : look n gs ls s = .ok r) : r.1.length = n :=
  M87Run.find_even a.length h

theorem look_width {W : Nat} {ls : List Line} (g : Given n gs T) (hT : T ≤ W) (a : Archive n gs W ls) {s : Src} {r : Row} (h : look n gs ls s = .ok r) :
    width r ≤ W := by
  cases s with
  | row i =>
    dsimp only [look, M23Round.find] at h
    split at h
    · rename_i c hc
      split at h
      · cases h; exact Nat.le_trans (g.width c (List.mem_of_getElem? hc)) hT
      · cases h
    · cases h
  | line i =>
    dsimp only [look, M23Round.find] at h
    split at h
    · rename_i l hl
      split at h
      · cases h; exact a.width l (List.mem_of_getElem? hl)
      · cases h
    · cases h
  | unknown j =>
    dsimp only [look, M23Round.find] at h
    split at h
    · cases h; exact Nat.le_trans (width_le.mpr ⟨Nat.zero_le _, M77Width.unit_len n j⟩) (Nat.le_trans g.one hT)
    · cases h

/-- **How the search asks for a new fact.** A divisor isn't free: it is a coefficient of the sum, the common divisor of its coefficients, or, for a cut, a number
from 2 to the largest coefficient of its fact. `walk_range` shows that the loop over the divisors keeps to it. -/
inductive Asked (n : Nat) (gs : List Con) (ls : List Line) : Place → List (Int × Src) → (Row → Nat) → Prop where
  | bound (j : Nat) (ps : List (Int × Src)) : Asked n gs ls (.bound j) ps fun row => (row.1.getD j 0).toNat
  | sum (dir : Direction) (ps : List (Int × Src)) : Asked n gs ls (.sum dir) ps common
  | cut {s : Src} {r : Row} {k : Nat} (h : look n gs ls s = .ok r) (h2 : 2 ≤ k) (hk : k ≤ largest r) : Asked n gs ls (.cut k) (cut s r k).1 fun _ => k

theorem single_cases (ps : List (Int × Src)) : (∃ s, ps = [(1, s)]) ∨ ((∀ s, ps ≠ [(1, s)]) ∧
    (∀ ls, basis n gs ls ps = match total n (look n gs ls) ps with | .ok r => some (r, true) | .error _ => none) ∧
    (∀ ls d, propose n gs ls ps d = (push n gs ls (.sum ps)).bind fun (lines, s, r) => if d r ≤ 1 then some (lines, s, r) else push n gs lines (.div (d r) s)) ∧
    ∀ ls, M66Find.need n gs ls ps = M66Find.needSum n gs ls ps) := by
  have one : (∃ s, ps = [(1, s)]) ∨ ∀ s, ps ≠ [(1, s)] := match ps with
    | [] => .inr nofun
    | _ :: _ :: _ => .inr nofun
    | [(m, s)] => if h : m = 1 then .inl ⟨s, by rw [h]⟩ else .inr fun s' e => h (by cases e; rfl)
  rcases one with h | h
  · exact .inl h
  · refine .inr ⟨h, fun ls => ?_, fun ls d => ?_, fun ls => ?_⟩
    · unfold basis; split
      · exact absurd rfl (h _)
      · rfl
    · unfold propose; dsimp only; split
      · exact absurd rfl (h _)
      · rfl
    · unfold M66Find.need; split
      · exact absurd rfl (h _)
      · rfl

/-- **What the check before a sum reads is an estimate for it**, also for a cut, where only the fact is read. -/
theorem asked_loads {W : Nat} {ls : List Line} {p : Place} {ps : List (Int × Src)} {d : Row → Nat} (a : Archive n gs W ls) (h : Asked n gs ls p ps d)
    (hs : ∀ s, ps ≠ [(1, s)]) (he : M83Sums.estimate n gs ls p ps ≤ R) {r : Row} (hr : total n (look n gs ls) ps = .ok r) :
    ∃ l, loads n (look n gs ls) ps = .ok l ∧ l.bits ≤ R := by
  have plain : M66Find.need n gs ls ps ≤ R → ∃ l, loads n (look n gs ls) ps = .ok l ∧ l.bits ≤ R := by
    intro he
    rcases single_cases (n := n) (gs := gs) ps with ⟨s, e⟩ | ⟨-, -, -, h4⟩
    · exact absurd e (hs s)
    · rw [h4] at he
      unfold M66Find.needSum at he
      split at he
      · rename_i l hl; exact ⟨l, hl, he⟩
      · rename_i w hl; rw [look, M66Width.loads_error.mp hl] at hr; cases hr
  cases h with
  | bound | sum => exact plain he
  | @cut s r0 k hl h2 hk =>
    obtain ⟨l, h3, h4⟩ := M83Sums.cut_loads hl (look_length a hl) (by omega) hk
    refine ⟨l, h3, Nat.le_trans h4 ?_⟩
    have e : M83Sums.estimate n gs ls (.cut k) (cut s r0 k).1 = cutBits r0 := by
      unfold M83Sums.estimate cut
      dsimp only
      rw [show M23Round.find n gs ls ls.length s = .ok r0 from hl]
    rwa [e] at he

theorem made_any {d : Nat} {r : Row} (hd : 0 < d) (h : len (d : Int) ≤ width r) : ∀ x ∈ made d r, len x ≤ width r := by
  have hw := width_le.mp (Nat.le_refl (width r))
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact Nat.le_trans (M77Width.remainder_len hd c) h
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact Nat.le_trans (len_div ..) (hw.2 c hc)
    · exact Nat.le_trans (M77Width.ceilSteps_len x hx) hw.1

theorem common_dvd (r : Row) : ∀ c ∈ r.1, c % (common r : Int) = 0 := by
  have key : ∀ (cs : List Int) (g : Nat), (cs.foldl (fun g c => g.gcd c.natAbs) g) ∣ g ∧ ∀ c ∈ cs, (cs.foldl (fun g c => g.gcd c.natAbs) g) ∣ c.natAbs := by
    intro cs
    induction cs with
    | nil => exact fun g => ⟨Nat.dvd_refl g, nofun⟩
    | cons c cs ih =>
      intro g
      have h := ih (g.gcd c.natAbs)
      refine ⟨Nat.dvd_trans h.1 (Nat.gcd_dvd_left ..), fun x hx => ?_⟩
      cases hx with
      | head => exact Nat.dvd_trans h.1 (Nat.gcd_dvd_right ..)
      | tail _ hx => exact h.2 x hx
  intro c hc
  exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr ((key r.1 0).2 c hc))

/-- **The division of a new fact makes nothing longer than the row that it divides.** -/
theorem asked_division {W : Nat} {ls : List Line} {p : Place} {ps : List (Int × Src)} {d : Row → Nat} (a : Archive n gs W ls) (h : Asked n gs ls p ps d)
    {r : Row} {b : Bool} (hr : basis n gs ls ps = some (r, b)) (hd : ¬ d r ≤ 1) : ∀ x ∈ made (d r) r, len x ≤ width r := by
  cases h with
  | bound j =>
    dsimp only at hd ⊢
    refine made_any (by omega) ?_
    rw [List.getD_eq_getElem?_getD] at hd ⊢
    cases e : r.1[j]? with
    | none => rw [e] at hd; exact absurd (Nat.zero_le _) hd
    | some c =>
      exact Nat.le_trans (len_mono (by show ((c.toNat : Int)).natAbs ≤ _; omega)) ((width_le.mp (Nat.le_refl (width r))).2 c (List.mem_of_getElem? e))
  | sum => exact M77Width.made_len (common_dvd r)
  | @cut s r0 k hl h2 hk =>
    rcases single_cases (n := n) (gs := gs) (cut s r0 k).1 with ⟨s', e⟩ | ⟨-, h2', -, -⟩
    · rw [e] at hr
      have : s' = s := by have h := congrArg List.head? e; cases h; rfl
      subst this
      unfold basis at hr
      replace hr : (match look n gs ls s' with | .ok r => some (r, false) | .error _ => none) = some (r, b) := hr
      rw [hl] at hr
      have e0 : r0 = r := (Prod.mk.inj (Option.some.inj hr)).1
      subst e0
      refine made_any (by omega) (len_le.mpr ?_)
      have := M77Cut.largest_le r0
      have := Nat.two_pow_pos (width r0)
      show k < 2 ^ width r0
      omega
    · rw [h2'] at hr
      have hs : total n (look n gs ls) (cut s r0 k).1 = .ok (M77Cut.summed k r0) :=
        M77Cut.cut_sum (by omega) (fun j hj => by dsimp only [look, M23Round.find]; rw [ite_eq_left hj]) hl (look_length a hl)
      rw [hs] at hr
      cases hr
      exact M77Width.made_len (M77Cut.summed_exact k r0)

/-- **A sum that the check lets through stays within its stage**, its division included. -/
theorem sum_fit {c : Inner} (g : Given n gs c.table) {ls : List Line} {p : Place} {ps : List (Int × Src)} {d : Row → Nat}
    (a : Archive n gs (max c.table c.rounds) ls) (h : Asked n gs ls p ps d) (he : M83Sums.estimate n gs ls p ps ≤ c.rounds) :
    (∀ x ∈ (Event.sum p ls ps d).numbers n gs, len x.2 ≤ c.at n x.1) ∧ ∀ r, basis n gs ls ps = some (r, true) → width r ≤ c.rounds := by
  have long : ∀ r, basis n gs ls ps = some (r, true) → (∀ x ∈ formed n (look n gs ls) ps, len x ≤ c.rounds) ∧ width r ≤ c.rounds := by
    intro r hr
    rcases single_cases (n := n) (gs := gs) ps with ⟨s, rfl⟩ | ⟨h1, h2, -, -⟩
    · unfold basis at hr
      split at hr
      · split at hr <;> cases hr
      · rename_i h; exact absurd rfl (h _)
    · rw [h2] at hr
      split at hr
      · rename_i r' ht
        cases hr
        obtain ⟨l, h3, h4⟩ := asked_loads a h h1 he ht
        have h5 := M66Width.total_size h3 ht
        exact ⟨fun x hx => Nat.le_trans (M66Width.formed_size h3 x hx) h4, width_le.mpr ⟨Nat.le_trans h5.2 h4, fun c hc => Nat.le_trans (h5.1 c hc) h4⟩⟩
      · cases hr
  refine ⟨fun x hx => ?_, fun r hr => (long r hr).2⟩
  unfold Event.numbers at hx
  dsimp only at hx
  split at hx
  · cases hx
  · rename_i r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    split at hz
    · cases hz
    · rename_i hd
      refine Nat.le_trans (asked_division a h hr hd z hz) ?_
      show width r ≤ max c.table c.rounds
      unfold basis at hr
      split at hr
      · split at hr
        · rename_i s r' hs; cases hr; exact look_width g (Nat.le_max_left ..) a hs
        · cases hr
      · split at hr <;> cases hr
  · rename_i r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    show len z ≤ c.rounds
    rcases List.mem_append.mp hz with hz | hz
    · exact (long r hr).1 z hz
    · split at hz
      · cases hz
      · rename_i hd
        exact Nat.le_trans (asked_division a h hr hd z hz) (long r hr).2

theorem push_archive {W : Nat} {ls ls' : List Line} {how : Rule} {s : Src} {r : Row} (a : Archive n gs W ls) (e : push n gs ls how = some (ls', s, r))
    (hw : derive n (look n gs ls) how = .ok r → width r ≤ W) : Archive n gs W ls' := by
  refine ⟨(M51Retire.push_checked a.checked e).1, (M87Run.push_even a.length e).1, ?_⟩
  unfold push at e
  split at e
  · rename_i r' hr
    cases e
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact a.width l hl
    · rw [List.mem_singleton.mp hl]; exact hw hr
  · cases e

/-- A new fact keeps the archive within its bound. -/
theorem propose_archive {W : Nat} (g : Given n gs T) (hT : T ≤ W) {ls ls' : List Line} {ps : List (Int × Src)} {d : Row → Nat} {s : Src} {r : Row}
    (a : Archive n gs W ls) (hb : ∀ r, basis n gs ls ps = some (r, true) → width r ≤ W) (e : propose n gs ls ps d = some (ls', s, r)) : Archive n gs W ls' := by
  have divided : ∀ {l1 : List Line} {s1 : Src} {k : Nat}, Archive n gs W l1 → push n gs l1 (.div k s1) = some (ls', s, r) → Archive n gs W ls' := by
    intro l1 s1 k a1 e
    refine push_archive a1 e fun hr => ?_
    obtain ⟨r', h1, -, -, h4⟩ := M77Width.derive_width hr
    exact Nat.le_trans h4 (look_width g hT a1 h1)
  rcases single_cases (n := n) (gs := gs) ps with ⟨s', rfl⟩ | ⟨-, h2, h3, -⟩
  · unfold propose at e
    dsimp only at e
    obtain ⟨⟨l1, s1, r1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp e
    replace h1 : (match M23Round.find n gs ls ls.length s' with | .ok r => some (ls, s', r) | .error _ => none) = some (l1, s1, r1) := h1
    split at h1
    · cases h1
      dsimp only at h2
      split at h2
      · cases h2; exact a
      · exact divided a h2
    · cases h1
  · rw [h3] at e
    obtain ⟨⟨l1, s1, r1⟩, h1, h4⟩ := Option.bind_eq_some_iff.mp e
    have a1 : Archive n gs W l1 := push_archive a h1 fun hr => hb r1 (by
      rw [h2, show total n (look n gs ls) ps = .ok r1 from hr])
    dsimp only at h4
    split at h4
    · cases h4; exact a1
    · exact divided a1 h4

end Sums

/-! ## Where the bit of a cut goes -/

/-- **The ledger of a cut**, with the limit `L` for the sums and a divisor in the range of the search:
the coefficients of a fact that is let through are at most `L - 1` bits long; all numbers up to the sum are within `L`, and `M83Tests.longer` needs the whole of it;
after the division the coefficients are within `L - 1` again, so **the bit is lent and not spent**; and the next cut of that row passes the same check. -/
theorem cut_ledger {n k L : Nat} {gs : List Con} {ls : List Line} {s : Src} {r : Row} (hr : look n gs ls s = .ok r) (hn : r.1.length = n) (h2 : 2 ≤ k)
    (hk : k ≤ largest r) (hL : cutBits r ≤ L) :
    (∀ c ∈ r.1, len c + 1 ≤ L) ∧ (∀ x ∈ formed n (look n gs ls) (cut s r k).1, len x ≤ L) ∧ (∀ c ∈ (divide k (M77Cut.summed k r)).1, len c + 1 ≤ L) ∧
      cutBits (divide k (M77Cut.summed k r)) ≤ cutBits r := by
  have h1 : ∀ c ∈ r.1, len c + 1 ≤ L := fun c hc =>
    Nat.le_trans (Nat.succ_le_succ (size_mono (M83Sums.le_largest hc))) (Nat.le_trans (Nat.le_max_left ..) hL)
  have low : ∀ (cs : List Int) (a b : Nat), a ≤ b → (cs.map (· / (k : Int))).foldl (fun m c => max m c.natAbs) a ≤ cs.foldl (fun m c => max m c.natAbs) b := by
    intro cs
    induction cs with
    | nil => exact fun a b h => h
    | cons c cs ih =>
      intro a b h
      refine ih _ _ ?_
      have := Int.natAbs_ediv_le_natAbs c k
      show max a (c / (k : Int)).natAbs ≤ max b c.natAbs
      omega
  rw [M77Cut.cut_divided (by omega)]
  refine ⟨h1, fun x hx => Nat.le_trans (M83Sums.cut_width hr hn (by omega) hk x hx) hL, fun c hc => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact Nat.le_trans (Nat.succ_le_succ (len_div ..)) (h1 b hb)
  · have h3 : largest (divide k r) ≤ largest r := low r.1 0 0 (Nat.le_refl _)
    have h4 : size (divide k r).2.natAbs ≤ size r.2.natAbs := size_mono (M77Width.ceil_abs r.2 k)
    have h5 := size_mono h3
    unfold cutBits
    omega

/-! ## A whole run -/

/-- Everything is noted. -/
def every : Notes (List M76Loop.Event) (List Event) := ⟨fun t s => .start t :: s, fun o s => .op o :: s, fun e s => e :: s⟩

/-- What a half has to keep to: a new fact comes with its lines, and only rows for at most two unknowns are asked for. -/
structure Orderly {σ : Type} (E : Engine σ) (n : Nat) (gs : List Con) : Prop where
  add : ∀ a p ps d, (E.lines (E.add a p ps d) = E.lines a ∧ ∀ f ∈ E.facts (E.add a p ps d), f ∈ E.facts a) ∨
    ∃ ls s r, propose n gs (E.lines a) ps d = some (ls, s, r) ∧ E.lines (E.add a p ps d) = ls ∧ ∀ f ∈ E.facts (E.add a p ps d), f ∈ E.facts a ∨ f = (s, r)
  dirs : ∀ dir ∈ E.dirs, weight dir ≤ 2

theorem first_orderly {n : Nat} {gs : List Con} {limit : Nat} {early : M63Joined.Early} : Orderly (firstHalf n gs limit early) n gs where
  dirs := nofun
  add a p ps d := by
    have e : (firstHalf n gs limit early).add a p ps d = (match propose n gs a.lines ps d with
      | none => a
      | some (lines, s, r) =>
        if a.facts.any (M30Bound.implied r ·.2) then a else if limit ≤ a.facts.length then { a with full := true } else { a with lines, facts := a.facts ++ [(s, r)] }) := rfl
    rw [e]
    cases h : propose n gs a.lines ps d with
    | none => exact .inl ⟨rfl, fun _ h => h⟩
    | some x =>
      obtain ⟨ls, s, r⟩ := x
      dsimp only
      split
      · exact .inl ⟨rfl, fun _ h => h⟩
      · split
        · exact .inl ⟨rfl, fun _ h => h⟩
        · exact .inr ⟨ls, s, r, h, rfl, fun f hf => (List.mem_append.mp hf).imp_right List.mem_singleton.mp⟩

theorem second_orderly {n : Nat} {gs : List Con} {lim : M51Retire.Limits} {early : M63Joined.Early} : Orderly (secondHalf n gs lim early) n gs where
  dirs := directions_weight
  add a p ps d := by
    have key : ∀ b : M51Retire.State, b.lines = a.lines → b.facts.map M51Retire.Fact.pair = a.facts.map M51Retire.Fact.pair →
        ((b.add lim n gs ps d).lines = a.lines ∧ ∀ f ∈ (b.add lim n gs ps d).facts.map M51Retire.Fact.pair, f ∈ a.facts.map M51Retire.Fact.pair) ∨
        ∃ ls s r, propose n gs a.lines ps d = some (ls, s, r) ∧ (b.add lim n gs ps d).lines = ls ∧
          ∀ f ∈ (b.add lim n gs ps d).facts.map M51Retire.Fact.pair, f ∈ a.facts.map M51Retire.Fact.pair ∨ f = (s, r) := by
      intro b h1 h2
      rcases M51Retire.add_cases (lim := lim) (n := n) (gs := gs) b ps d with ⟨e1, e2, -⟩ | ⟨ls, s, r, left, hp, hl, -, -, e1, e2, -⟩
      · exact .inl ⟨e1.trans h1, fun f hf => by rw [e2, h2] at hf; exact hf⟩
      · refine .inr ⟨ls, s, r, h1 ▸ hp, e1, fun f hf => ?_⟩
        rw [e2, List.map_append] at hf
        rcases List.mem_append.mp hf with hf | hf
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
          exact .inl (h2 ▸ List.mem_map_of_mem (hl g hg))
        · exact .inr (List.mem_singleton.mp hf)
    have touched : (a.touch ps).facts.map M51Retire.Fact.pair = a.facts.map M51Retire.Fact.pair := by
      unfold M51Retire.State.touch
      rw [List.map_map]
      refine List.map_congr_left fun f _ => ?_
      show M51Retire.Fact.pair (if _ then _ else _) = _
      split <;> rfl
    cases p with
    | cut => exact key a rfl rfl
    | bound | sum | final | replay => exact key (a.touch ps) rfl touched

section Run

variable {σ : Type} {E : Engine σ} {n : Nat} {gs : List Con} {c : Inner}

/-- What holds all the time. `F` has the facts that the round began with, which its cuts use. -/
structure Inv (E : Engine σ) (n : Nat) (gs : List Con) (c : Inner) (F : List (Src × Row)) (a : Kept σ (List M76Loop.Event) (List Event)) : Prop where
  tables : M76Loop.Covered c.table a.tables
  events : ∀ e ∈ a.events, ∀ x ∈ e.numbers n gs, len x.2 ≤ c.at n x.1
  archive : Archive n gs (max c.table c.rounds) (E.lines a.held.st)
  facts : ∀ f ∈ E.facts a.held.st, look n gs (E.lines a.held.st) f.1 = .ok f.2
  round : ∀ f ∈ F, look n gs (E.lines a.held.st) f.1 = .ok f.2

variable {F : List (Src × Row)} {a : Kept σ (List M76Loop.Event) (List Event)}

theorem Inv.note (h : Inv E n gs c F a) {e : Event} (he : ∀ x ∈ e.numbers n gs, len x.2 ≤ c.at n x.1) : Inv E n gs c F (note every e a) :=
  ⟨h.tables, fun e' h' => (List.mem_cons.mp h').elim (fun k => k ▸ he) (h.events e'), h.archive, h.facts, h.round⟩

theorem Inv.met (h : Inv E n gs c F a) {s : List M76Loop.Event} (hs : M76Loop.Covered c.table s) : Inv E n gs c F { a with tables := s } :=
  ⟨hs, h.events, h.archive, h.facts, h.round⟩

/-- **The step for a new fact.** -/
theorem Inv.add (O : Orderly E n gs) (g : Given n gs c.table) (h : Inv E n gs c F a) {p : Place} {ps : List (Int × Src)} {d : Row → Nat}
    (q : Asked n gs (E.lines a.held.st) p ps d) : Inv E n gs c F (a.add E n gs c every p ps d) := by
  unfold Kept.add M83Sums.gated
  dsimp only
  by_cases he : M83Sums.estimate n gs (E.lines a.held.st) p ps ≤ c.rounds
  · rw [ite_eq_left he]
    dsimp only
    rw [ite_eq_left rfl]
    obtain ⟨h1, h2⟩ := sum_fit g h.archive q he
    have ev : ∀ e ∈ Event.sum p (E.lines a.held.st) ps d :: a.events, ∀ x ∈ e.numbers n gs, len x.2 ≤ c.at n x.1 :=
      fun e' h' => (List.mem_cons.mp h').elim (fun k => k ▸ h1) (h.events e')
    rcases O.add a.held.st p ps d with ⟨e1, e2⟩ | ⟨ls, s, r, e0, e1, e2⟩
    · refine ⟨h.tables, ev, ?_, ?_, ?_⟩
      · dsimp only; rw [e1]; exact h.archive
      · dsimp only; rw [e1]; exact fun f hf => h.facts f (e2 f hf)
      · dsimp only; rw [e1]; exact h.round
    · have ha := propose_archive g (Nat.le_max_left ..) h.archive (fun r hr => Nat.le_trans (h2 r hr) (Nat.le_max_right ..)) e0
      obtain ⟨-, e3, ⟨more, e4⟩, -⟩ := M51Retire.propose_checked h.archive.checked e0
      have old : ∀ f : Src × Row, look n gs (E.lines a.held.st) f.1 = .ok f.2 → look n gs ls f.1 = .ok f.2 := fun f hf => by
        rw [e4]; exact M51Retire.find_grown (by rw [List.length_append]; exact Nat.le_add_right ..) hf
      refine ⟨h.tables, ev, ?_, ?_, ?_⟩
      · dsimp only; rw [e1]; exact ha
      · dsimp only; rw [e1]
        exact fun f hf => (e2 f hf).elim (fun k => old f (h.facts f k)) fun k => k ▸ e3
      · dsimp only; rw [e1]; exact fun f hf => old f (h.round f hf)
  · rw [ite_eq_right he]
    dsimp only
    rw [ite_eq_right (Nat.succ_ne_self _)]
    exact ⟨h.tables, h.events, h.archive, h.facts, h.round⟩

theorem Inv.visit (g : Given n gs c.table) {t : Tab} (ht : M57Bits.Tab.size t ≤ c.table) (h : Inv E n gs c F a) :
    Inv E n gs c F (visit n gs every t a).2 := by
  unfold M92Joint.visit
  cases e : t.corner n with
  | none => exact h
  | some y => exact h.note (point_fit g.width fun v hv => Nat.le_trans (M76Loop.corner_fits e v hv) ht)

/-- The equation that gives a bound is one of its table. -/
theorem bound_mem (j : Nat) : ∀ (fuel : Nat) (t : Tab) {u : Tab} {r : Eqn} {f : Nat}, t.bound j fuel = (.bounded u r, f) → r ∈ u.eqns := by
  intro fuel
  induction fuel with
  | zero =>
    intro t u r f h
    unfold M30Bound.Tab.bound at h
    dsimp only at h
    cases ho : t.eqns.find? (·.owner == .unknown j) with
    | none =>
      rw [ho] at h
      dsimp only at h
      split at h
      · rename_i e; cases e
      · cases h
      · split at h
        · cases h
        · cases h
        · rename_i k; cases k
    | some r' =>
      rw [ho] at h
      dsimp only at h
      split at h
      · rename_i e; cases e; cases h; exact List.mem_of_find?_eq_some ho
      · rename_i e; cases e
      · split at h
        · cases h
        · cases h
        · rename_i k; cases k
  | succ fuel ih =>
    intro t u r f h
    unfold M30Bound.Tab.bound at h
    dsimp only at h
    cases ho : t.eqns.find? (·.owner == .unknown j) with
    | none =>
      rw [ho] at h
      dsimp only at h
      split at h
      · rename_i e; cases e
      · cases h
      · split at h
        · cases h
        · rename_i k; cases k
        · rename_i k; cases k; exact ih _ h
    | some r' =>
      rw [ho] at h
      dsimp only at h
      split at h
      · rename_i e; cases e; cases h; exact List.mem_of_find?_eq_some ho
      · rename_i e; cases e
      · split at h
        · cases h
        · rename_i k; cases k
        · rename_i k; cases k; exact ih _ h

theorem clash_mem : ∀ (fuel : Nat) (t : Tab) {u : Tab} {r : Eqn} {f : Nat}, t.settle fuel = (.clash u r, f) → r ∈ u.eqns := by
  have pick : ∀ {t : Tab} {r : Eqn}, t.eqns.foldl (init := (none : Option Eqn)) (fun best r =>
      if 0 ≤ r.const then best else match best with
      | some b => if M30Bound.Src.before r.owner b.owner then some r else best
      | none => some r) = some r → r ∈ t.eqns := by
    intro t r h
    refine M87Run.picked ?_ h
    intro b r a h
    split at h
    · exact .inl h
    · split at h
      · split at h
        · cases h; exact .inr rfl
        · exact .inl h
      · cases h; exact .inr rfl
  intro fuel
  induction fuel with
  | zero =>
    intro t u r f h
    unfold M30Bound.Tab.settle at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hb
      split at h
      · cases h; exact pick hb
      · cases h
  | succ fuel ih =>
    intro t u r f h
    unfold M30Bound.Tab.settle at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hb
      split at h
      · cases h; exact pick hb
      · exact ih _ h

/-- One bound, with everything noted. -/
theorem bound_met {t : Tab} {j fuel : Nat} (ht : M57Bits.Tab.size t ≤ c.table) (h : Inv E n gs c F a) :
    match (every.meter c).bound j fuel t a.tables with
    | .error (_, s) => M76Loop.Covered c.table s
    | .ok ((b, _), s) => M76Loop.Covered c.table s ∧ match b with
      | .spent => True
      | .unbounded u => M57Bits.Tab.size u ≤ c.table
      | .bounded u r => M57Bits.Tab.size u ≤ c.table ∧ ∀ p ∈ u.parts r, len p.1 ≤ c.table := by
  have k := M76Loop.bound_covered (d := c.table) j fuel t ht h.tables
  change M76Loop.Covered c.table (M57Bits.Run.notes ((every.meter c).bound j fuel t a.tables)) ∧
    M76Loop.bestFits c.table ((every.meter c).bound j fuel t a.tables) at k
  cases e : (every.meter c).bound j fuel t a.tables with
  | error x => rw [e] at k; exact k.1
  | ok x =>
    obtain ⟨⟨b, f⟩, s⟩ := x
    rw [e] at k
    refine ⟨k.1, ?_⟩
    cases b with
    | spent => trivial
    | unbounded => exact k.2
    | bounded u r =>
      exact ⟨k.2, fun p hp => Nat.le_trans (M76Loop.parts_fits (bound_mem j fuel t (bound_ok e)) p hp) k.2⟩

theorem bounds_inv (O : Orderly E n gs) (g : Given n gs c.table) : ∀ (js : List Nat) (fuel : Nat) (t : Tab) (a : Kept σ (List M76Loop.Event) (List Event)),
    M57Bits.Tab.size t ≤ c.table → Inv E n gs c F a → Inv E n gs c F (bounds E n gs c every js fuel t a).2.2
  | [], _, _, _, _, h => h
  | j :: js, fuel, t, a, ht, h => by
    unfold bounds
    dsimp only
    have k := bound_met (j := j) (fuel := fuel) ht h
    generalize (every.meter c).bound j fuel t a.tables = x at k ⊢
    match x, k with
    | .error _, k => exact h.met k
    | .ok ((.spent, _), _), k => exact h.met k.1
    | .ok ((.unbounded u, fuel), s), k =>
      have h1 := (h.met k.1).visit g k.2
      dsimp only
      generalize visit n gs every u { a with tables := s } = v at h1 ⊢
      obtain ⟨o, b⟩ := v
      cases o with
      | some => exact h1
      | none => exact bounds_inv O g js fuel u b k.2 h1
    | .ok ((.bounded u r, fuel), s), k =>
      have h1 := (((h.met k.1).note (terms_fit k.2.2)).add O g (.bound j (lowest (u.parts r)))).visit g k.2.1
      dsimp only
      generalize visit n gs every u _ = v at h1 ⊢
      obtain ⟨o, b⟩ := v
      cases o with
      | some => exact h1
      | none => exact bounds_inv O g js fuel u b k.2.1 h1

theorem filter_size {t : Tab} (p : Eqn → Bool) : M57Bits.Tab.size { t with eqns := t.eqns.filter p } ≤ M57Bits.Tab.size t := by
  refine longest_le.mpr fun z hz => ?_
  rcases List.mem_cons.mp hz with rfl | hz
  · exact le_longest (.head _)
  · obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
    exact le_longest (eqn_mem (List.mem_filter.mp hr).1 hz)

theorem more_size {t : Tab} {z : Eqn} {T : Nat} (ht : M57Bits.Tab.size t ≤ T) (hz : longest (numbers z) ≤ T) :
    M57Bits.Tab.size { t with eqns := t.eqns ++ [z] } ≤ T := by
  refine longest_le.mpr fun x hx => ?_
  rcases List.mem_cons.mp hx with rfl | hx
  · exact longest_le.mp ht _ (.head _)
  · obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
    rcases List.mem_append.mp hr with hr | hr
    · exact longest_le.mp ht x (eqn_mem hr hx)
    · cases List.mem_singleton.mp hr; exact longest_le.mp hz x hx

theorem sums_inv (O : Orderly E n gs) (g : Given n gs c.table) : ∀ (ds : List Direction) (fuel : Nat) (t : Tab) (a : Kept σ (List M76Loop.Event) (List Event)),
    (∀ dir ∈ ds, weight dir ≤ 2) → M57Bits.Tab.size t ≤ c.table → Inv E n gs c F a → Inv E n gs c F (sums E n gs c every ds fuel t a).2.2
  | [], _, _, _, _, _, h => h
  | dir :: ds, fuel, t, a, hd, ht, h => by
    unfold sums
    dsimp only
    have h0 := h.note (objective_fit ht (hd dir (.head _)))
    have hd : ∀ dir ∈ ds, weight dir ≤ 2 := fun x hx => hd x (.tail _ hx)
    by_cases hz : longest (numbers (objective n t dir)) ≤ c.table
    · rw [ite_eq_left hz]
      have k := bound_met (j := n) (fuel := fuel) (more_size ht hz) h0
      generalize (every.meter c).bound n fuel { t with eqns := t.eqns ++ [objective n t dir] } _ = x at k ⊢
      match x, k with
      | .error _, k => exact h0.met k
      | .ok ((.spent, _), _), k => exact h0.met k.1
      | .ok ((.unbounded u, fuel), s), k =>
        have hu := Nat.le_trans (filter_size (t := u) (·.owner != .unknown n)) k.2
        have h1 := (h0.met k.1).visit g hu
        dsimp only
        generalize visit n gs every _ _ = v at h1 ⊢
        obtain ⟨o, b⟩ := v
        cases o with
        | some => exact h1
        | none => exact sums_inv O g ds fuel _ b hd hu h1
      | .ok ((.bounded u r, fuel), s), k =>
        have hu := Nat.le_trans (filter_size (t := u) (·.owner != .unknown n)) k.2.1
        have h1 := (((h0.met k.1).note (terms_fit k.2.2)).add O g (.sum dir (lowest (u.parts r)))).visit g hu
        dsimp only
        generalize visit n gs every _ _ = v at h1 ⊢
        obtain ⟨o, b⟩ := v
        cases o with
        | some => exact h1
        | none => exact sums_inv O g ds fuel _ b hd hu h1
    · rw [ite_eq_right hz]; exact h0

/-- **The loop keeps the divisors in range.** What every cut of a fact of the round by a number from 2 to its largest coefficient keeps, the walk keeps. -/
theorem walk_range {τ : Type} {stop : τ → Bool} {f : τ → M46Allow.Cut → τ} {P : τ → Prop} : ∀ (facts : List (Src × Row)) (allow : Nat) (b : τ),
    (∀ b s r k, (s, r) ∈ facts → 2 ≤ k → k ≤ largest r → P b → P (f b (cut s r k))) → P b → P (M63Joined.walk stop f facts allow b).1
  | [], _, _, _, h => h
  | (s, r) :: facts, allow, b, H, h => by
    have divs : ∀ (allow todo k : Nat) (b : τ), 2 ≤ k → (∀ i, i < todo → k + i ≤ largest r) → P b → P (M63Joined.divisors stop f s r allow todo k b).1 := by
      intro allow todo
      induction todo generalizing allow with
      | zero => intro k b _ _ h; unfold M63Joined.divisors; exact h
      | succ todo ih =>
        intro k b h2 hk h
        cases allow with
        | zero => exact h
        | succ allow =>
          unfold M63Joined.divisors
          split
          · exact h
          · refine ih allow (k + 1) _ (by omega) (fun i hi => ?_) (H b s r k (.head _) h2 (by have := hk 0 (Nat.succ_pos _); omega) h)
            have := hk (i + 1) (Nat.succ_lt_succ hi); omega
    unfold M63Joined.walk
    have h1 := divs allow (largest r - 1) 2 b (Nat.le_refl 2) (fun i hi => by omega) h
    generalize M63Joined.divisors stop f s r allow (largest r - 1) 2 b = e at h1 ⊢
    obtain ⟨b', l, m⟩ := e
    cases m with
    | some => exact h1
    | none => exact walk_range facts l b' (fun b s r k hs => H b s r k (.tail _ hs)) h1

theorem rounds_inv (O : Orderly E n gs) (g : Given n gs c.table) : ∀ (k fuel allow : Nat) (left : Option M63Joined.Left) (a : Kept σ (List M76Loop.Event) (List Event)),
    Inv E n gs c (E.facts a.held.st) a → ∃ F, Inv E n gs c F (rounds E n gs c every k fuel allow left a).last
  | 0, _, _, _, _, h => ⟨_, h⟩
  | k + 1, fuel, allow, left, a, h => by
    unfold rounds
    have q := M76Loop.solve_covered (d := c.table) fuel (start n (E.facts a.held.st)) h.tables
    change M76Loop.Covered c.table (M76Loop.notes ((every.meter c).solve fuel (start n (E.facts a.held.st)) a.tables)) ∧
      ∀ u k s', (every.meter c).solve fuel (start n (E.facts a.held.st)) a.tables = .ok ((.reached u, k), s') → M57Bits.Tab.size u ≤ c.table at q
    have q' := clash_fits (n := n) (c := c) (fuel := fuel) (t := start n (E.facts a.held.st)) (s := a.tables) h.tables
    generalize (every.meter c).solve fuel (start n (E.facts a.held.st)) a.tables = x at q q' ⊢
    match x, q, q' with
    | .error _, q, _ => exact ⟨_, h.met q.1⟩
    | .ok ((.spent, _), _), q, _ => exact ⟨_, h.met q.1⟩
    | .ok ((.clash t r, _), s), q, q' => exact ⟨_, (h.met q.1).note (terms_fit (q' t r _ _ rfl))⟩
    | .ok ((.reached t, fuel), s), q, _ =>
      have ht := q.2 _ _ _ rfl
      have h0 : Inv E n gs c (E.facts a.held.st) { a with tables := s } := h.met q.1
      have h1 := h0.visit g ht
      dsimp only
      generalize visit n gs every t { a with tables := s } = v at h1 ⊢
      obtain ⟨o, b⟩ := v
      cases o with
      | some => exact ⟨_, h1⟩
      | none =>
        dsimp only at h1 ⊢
        have h2 := bounds_inv O g (List.range n) fuel t b ht h1
        generalize bounds E n gs c every (List.range n) fuel t b = x at h2 ⊢
        obtain ⟨o, fuel, b⟩ := x
        cases o with
        | some => exact ⟨_, h2⟩
        | none =>
          dsimp only at h2 ⊢
          have h3 := sums_inv O g E.dirs fuel t b O.dirs ht h2
          generalize sums E n gs c every E.dirs fuel t b = x at h3 ⊢
          obtain ⟨o, fuel, b⟩ := x
          cases o with
          | some => exact ⟨_, h3⟩
          | none =>
            dsimp only at h3 ⊢
            have h4 := walk_range (stop := fun a => E.idle a.held.st) (f := Kept.cut E n gs c every) (P := Inv E n gs c (E.facts a.held.st)) (E.facts a.held.st) allow b
              (fun b s r k hs h2 hk hb => hb.add O g (.cut (hb.round (s, r) hs) h2 hk)) h3
            generalize M63Joined.walk (fun a => E.idle a.held.st) (Kept.cut E n gs c every) (E.facts a.held.st) allow b = x at h4 ⊢
            split
            · exact ⟨_, h4⟩
            · exact rounds_inv O g k fuel _ _ _ ⟨h4.tables, h4.events, h4.archive, h4.facts, h4.facts⟩
where
  clash_fits {n : Nat} {c : Inner} {fuel : Nat} {t : Tab} {s : List M76Loop.Event} (hs : M76Loop.Covered c.table s) (u : Tab) (r : Eqn) (k : Nat) (s' : List M76Loop.Event)
      (e : (every.meter c).solve fuel t s = .ok ((.clash u r, k), s')) : ∀ p ∈ (u.den, r.owner) :: u.parts r, len p.1 ≤ c.table := by
    have hr := clash_mem fuel t (solve_ok e)
    have hu : M57Bits.Tab.size u ≤ c.table := by
      unfold M76Loop.Meter.solve at e
      rcases M76Loop.enter_cases (every.meter c) t s with ⟨h, e'⟩ | ⟨_, e'⟩
      · rw [e'] at e
        have q := M76Loop.settle_covered (d := c.table) fuel t h (hs.cons (e := .start t) (longest_le.mp h))
        change M76Loop.Covered c.table (M57Bits.Run.notes ((every.meter c).settle fuel t ((every.meter c).begin t s))) ∧
          M76Loop.cornerFits c.table ((every.meter c).settle fuel t ((every.meter c).begin t s)) at q
        dsimp only at e
        generalize (every.meter c).settle fuel t ((every.meter c).begin t s) = x at e q
        match x, e, q with
        | .ok ((.clash _ _, _), _), e, q => cases e; exact q.2
      · rw [e'] at e; cases e
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.le_trans (le_longest (.head _)) hu
    · exact Nat.le_trans (M76Loop.parts_fits hr p hp) hu

end Run

/-- The bounds hold for what was noted. -/
def Within (n : Nat) (gs : List Con) (c : Inner) (tables : List M76Loop.Event) (events : List Event) : Prop :=
  M76Loop.Covered c.table tables ∧ ∀ e ∈ events, ∀ x ∈ e.numbers n gs, len x.2 ≤ c.at n x.1

section Whole

variable {n : Nat} {gs : List Con}

def given (gs : List Con) : List (Src × Row) := gs.zipIdx.map fun (g, i) => (.row i, (g.cs, g.k))

/-- **Where the first table is let through, the rows of the request are within the limit.** They are in it. -/
theorem given_of_start {T : Nat} (hn : ∀ g ∈ gs, g.cs.length = n) (h : M57Bits.Tab.size (start n (given gs)) ≤ T) : Given n gs T where
  one := longest_le.mp h 1 (.head _)
  length := hn
  width g hg := by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hg
    have hm : (⟨.row i, g.cs, -g.k⟩ : Eqn) ∈ (start n (given gs)).eqns :=
      List.mem_map.mpr ⟨(.row i, (g.cs, g.k)), List.mem_map.mpr ⟨(g, i), List.mk_mem_zipIdx_iff_getElem?.mpr (e ▸ List.getElem?_eq_getElem hi), rfl⟩, rfl⟩
    refine width_le.mpr ⟨?_, fun c hc => longest_le.mp h c (eqn_mem hm (.tail _ hc))⟩
    have := longest_le.mp h (-g.k) (eqn_mem hm (.head _))
    exact Nat.le_trans (len_mono (Nat.le_of_eq (Int.natAbs_neg _).symm)) this

theorem half_within {σ : Type} {E : Engine σ} (O : Orderly E n gs) {c : Inner} (hn : ∀ g ∈ gs, g.cs.length = n) {st : σ} (hl : E.lines st = [])
    (hf : E.facts st = given gs) {ts : List M76Loop.Event} {es : List Event} (h : Within n gs c ts es) (k fuel allow : Nat) (left : Option M63Joined.Left) :
    let e := rounds E n gs c every k fuel allow left ⟨{ st }, ts, es⟩
    Within n gs c e.last.tables e.last.events := by
  dsimp only
  by_cases hs : M57Bits.Tab.size (start n (given gs)) ≤ c.table
  · have g := given_of_start hn hs
    have found : ∀ f ∈ E.facts st, look n gs (E.lines st) f.1 = .ok f.2 := by
      rw [hf]
      intro f h
      obtain ⟨⟨c, i⟩, hc, rfl⟩ := List.mem_map.mp h
      have hc := List.mk_mem_zipIdx_iff_getElem?.mp hc
      dsimp only [look, M23Round.find]
      rw [hc]
      dsimp only
      rw [ite_eq_left (hn c (List.mem_of_getElem? hc))]
    obtain ⟨F, i⟩ := rounds_inv O g k fuel allow left ⟨{ st }, ts, es⟩ ⟨h.1, h.2, by
      show Archive n gs _ (E.lines st)
      rw [hl]; exact ⟨rfl, nofun, nofun⟩, found, found⟩
    exact ⟨i.tables, i.events⟩
  · cases k with
    | zero => exact h
    | succ k =>
      unfold rounds
      dsimp only
      rw [hf, M76Loop.solve_refused (g := every.meter c) (Nat.lt_of_not_le hs)]
      exact h

/-- What was noted in the whole run. The second half goes on with the notes of the first. -/
def tablesOf {ν μ : Type} (r : Result n gs ν μ) : ν := match r.second with | some b => b.ending.last.tables | none => r.first.ending.last.tables
def eventsOf {ν μ : Type} (r : Result n gs ν μ) : μ := match r.second with | some b => b.ending.last.events | none => r.first.ending.last.events

/-- **The bounds hold in every run**, whether it ends in a reply, for want of work, or at a limit, for all limits and requests:
each number of each table, of each operation on one, and of each stage outside the tables has at most so many bits as `Caps.at` says.
The hypothesis is that each row has one coefficient for each unknown. `system_length` and `valueSystem_length` say so of every request. -/
theorem find_covered (lim : Limits) (hn : ∀ g ∈ gs, g.cs.length = n) :
    Within n gs lim.caps.inner (tablesOf (find n gs lim every [] [])) (eventsOf (find n gs lim every [] [])) := by
  have h1 : Within n gs lim.caps.inner (firstPart n gs lim every [] []).ending.last.tables (firstPart n gs lim every [] []).ending.last.events :=
    half_within first_orderly hn (ts := []) (es := []) (st := M46Allow.initial gs) rfl rfl ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩ lim.rounds lim.pivots lim.divisors none
  unfold M92Joint.find
  dsimp only
  split
  · exact h1
  · exact half_within (E := secondHalf n gs lim.toLimits lim.early) second_orderly hn (st := M51Retire.initial gs) rfl
      (by show List.map _ (List.map _ _) = _; rw [List.map_map]; rfl) h1 lim.rounds _ _ none

/-! ## The end of a derivation -/

/-- **The last sum.** Where it is made, all its numbers are within its own limit. The part of its terms is `terms_fit`. -/
theorem final_fits {final : Nat} {ls : List Line} {ps : List (Int × Src)} (h : M66Find.needSum n gs ls ps ≤ final) {r : Row}
    (hr : total n (look n gs ls) ps = .ok r) : ∀ x ∈ formed n (look n gs ls) ps, len x ≤ final :=
  M66Find.sum_width h hr

/-- **The check of the finished derivation.** Where it accepts, its sums are within its limit, and all its lines are within that or the limit of the tables:
a division has no check, and needs none (step M77). -/
theorem replay_fits {T L : Nat} (g : Given n gs T) {D : Derivation} (h : M66Width.checkWithin L n gs D = .made none) :
    (∀ (i : Nat) (l : Line) ps, D.lines[i]? = some l → l.how = .sum ps → ∀ x ∈ formed n (M23Round.find n gs D.lines i) ps, len x ≤ L) ∧
      ∀ l ∈ D.lines, width l.says ≤ max T L := by
  have h0 : M66Width.firstWrongWithin L n gs D.lines 0 D.lines = .made none := by
    unfold M66Width.checkWithin at h
    split at h
    · cases h
    · cases h
    · assumption
  have step : ∀ (ls : List Line) (k : Nat), M66Width.firstWrongWithin L n gs D.lines k ls = .made none →
      ∀ (i : Nat) (l : Line), ls[i]? = some l → M66Width.deriveWithin L n (M23Round.find n gs D.lines (k + i)) l.how = .made (.ok l.says) := by
    intro ls
    induction ls with
    | nil => intro k _ i l e; cases e
    | cons l ls ih =>
      intro k h i l' e
      unfold M66Width.firstWrongWithin at h
      split at h
      · cases h
      · cases h
      · rename_i r hr
        split at h
        · rename_i hs
          cases i with
          | zero => cases e; rw [Nat.add_zero, hr, hs]
          | succ i =>
            have := ih (k + 1) h i l' e
            rwa [Nat.add_assoc, Nat.add_comm 1 i] at this
        · cases h
  have sums : ∀ (i : Nat) (l : Line) ps, D.lines[i]? = some l → l.how = .sum ps →
      total n (M23Round.find n gs D.lines i) ps = .ok l.says ∧ ∃ ld, loads n (M23Round.find n gs D.lines i) ps = .ok ld ∧ ld.bits ≤ L := by
    intro i l ps e hh
    have hi := step D.lines 0 h0 i l e
    rw [hh, Nat.zero_add] at hi
    replace hi : M66Width.sumWithin L n (M23Round.find n gs D.lines i) ps = .made (.ok l.says) := hi
    have ht := (M66Width.sumWithin_made hi).1
    refine ⟨ht.symm, ?_⟩
    unfold M66Width.sumWithin at hi
    split at hi
    · cases hi
    · rename_i ld hl
      split at hi
      · rename_i hb; exact ⟨ld, hl, hb⟩
      · cases hi
  refine ⟨fun i l ps e hh x hx => ?_, fun l hl => ?_⟩
  · obtain ⟨-, ld, h1, h2⟩ := sums i l ps e hh
    exact Nat.le_trans (M66Width.formed_size h1 x hx) h2
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hl
    refine M77Width.lines_width (Nat.le_trans g.one (Nat.le_max_left ..)) (fun x hx => Nat.le_trans (g.width x hx) (Nat.le_max_left ..)) ?_
      (M66Width.firstWrongWithin_made h0).symm (i + 1) i l (Nat.lt_succ_self i) (e ▸ List.getElem?_eq_getElem hi)
    intro l' hl' ps hh
    obtain ⟨i', hi', e'⟩ := List.getElem_of_mem hl'
    obtain ⟨h1, ld, h2, h3⟩ := sums i' l' ps (e' ▸ List.getElem?_eq_getElem hi') hh
    have h5 := M66Width.total_size h2 h1
    exact width_le.mpr ⟨Nat.le_trans h5.2 (Nat.le_trans h3 (Nat.le_max_right ..)), fun c hc => Nat.le_trans (h5.1 c hc) (Nat.le_trans h3 (Nat.le_max_right ..))⟩

end Whole

end Cleap.Bridge.M92Stages
