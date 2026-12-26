import Cleap.Bridge.M23Round
import Cleap.Bridge.M42Thin

/-!
# Cleap.Bridge.M52Norm: rows divided by their common divisor, and then compared (step M52, an experiment)

doc/TASK-LEAN-AFTER-654.md M52; doc/reports/REPORT-M52.md. Step M42 leaves rows out between two eliminations and changes none. Here a row is also divided by the
greatest common divisor of its coefficients, with the constant rounded up as in step M23. **No rule of the library and no table reads this module.**

* `norm`: one row divided. `norm_iff`: the same natural solutions. `norm_idem`: a second time changes nothing. `norm_scale`: a positive multiple of a row has the
  same normal form. `norm_sign`: no coefficient changes its sign, so no inequality is turned round.
* **A row whose coefficients are all 0 stays as it is** (`norm_zero`). It has no common divisor, and its constant alone says whether it can hold.
* `Cleaner`: any way to change and leave out rows, with the proof that the solutions stay. `ofRule`: those of step M42. `normal`: divide, then compare.
  `around`: compare, divide, compare again.
* `Chain`, `lift`, `run`: as in step M42, for any cleaner. `run_iff`: exact, with the original rows. `run_lift_same`: the same hidden numbers as step M35's.
* `run_of_run`: **where step M35's driver comes to the end, this one does too**. The same isn't true beside step M42's `pointwise`: a division can make a row weaker in
  that comparison (`M52Tests`).

**A normal form of a row isn't one of a set of solutions.** Different rows in normal form can have the same natural solutions, and so can different lists of them.
-/

namespace Cleap.Bridge.M52Norm

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M25Box
open Cleap.Bridge.M29Range hiding Stop
open Cleap.Bridge.M35Chain (Stop leaves)
open Cleap.Bridge.M23Round (ceil divide divide_iff)
open Cleap.Bridge.M42Thin (Rule clean_iff clean_sublist parts_same NoMore pointwise)

/-! ## One row -/

/-- The greatest common divisor, 0 where every number is 0. -/
def common : List Int → Nat
  | [] => 0
  | c :: cs => Nat.gcd c.natAbs (common cs)

/-- **The row divided by the common divisor of its coefficients**, with the constant rounded up. -/
def norm (r : Row) : Row := if common r.1 = 0 then r else divide (common r.1) r

theorem common_dvd : ∀ {cs : List Int}, ∀ c ∈ cs, common cs ∣ c.natAbs
  | _ :: _, _, .head _ => Nat.gcd_dvd_left _ _
  | _ :: _, c, .tail _ h => Nat.dvd_trans (Nat.gcd_dvd_right _ _) (common_dvd c h)

theorem common_emod {cs : List Int} {c : Int} (h : c ∈ cs) : c % (common cs : Int) = 0 :=
  Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.mpr (common_dvd c h))

/-- **All coefficients are 0**: the only rows without a common divisor. -/
theorem common_zero {cs : List Int} : common cs = 0 ↔ ∀ c ∈ cs, c = 0 := by
  constructor
  · intro h c hc
    have := common_dvd c hc
    rw [h] at this
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_zero_dvd this)
  · intro h
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have hh := List.forall_mem_cons.mp h
      show Nat.gcd c.natAbs (common cs) = 0
      rw [hh.1, ih hh.2]; rfl

/-- **Such a row isn't touched.** -/
theorem norm_zero {r : Row} (h : ∀ c ∈ r.1, c = 0) : norm r = r := ite_eq_left (common_zero.mpr h)

/-- **The same natural solutions.** -/
theorem norm_iff (r : Row) (y : List Nat) : value (norm r) y ≤ 0 ↔ value r y ≤ 0 := by
  unfold norm
  split
  · exact Iff.rfl
  · rename_i h
    have := divide_iff (n := r.1.length) (y := y) (Nat.pos_of_ne_zero h) fun c hc => common_emod hc
    exact ⟨fun hv => (this.mp ⟨List.length_map .., hv⟩).2, fun hv => (this.mpr ⟨rfl, hv⟩).2⟩

theorem norm_length (r : Row) : (norm r).1.length = r.1.length := by
  unfold norm; split
  · rfl
  · exact List.length_map ..

theorem sign_div {c : Int} {g : Nat} (hg : 0 < g) (h : c % (g : Int) = 0) : (0 < c / g ↔ 0 < c) ∧ (c / g < 0 ↔ c < 0) := by
  have hg : (0 : Int) < g := Int.natCast_pos.mpr hg
  have e : (g : Int) * (c / g) = c := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h)
  have hp : 0 < c / g → 0 < c := fun h => by rw [← e]; exact Int.mul_pos hg h
  have hn : c / g < 0 → c < 0 := fun h => by rw [← e]; exact Int.mul_neg_of_pos_of_neg hg h
  have hz : c / g = 0 → c = 0 := fun h => by rw [← e, h, Int.mul_zero]
  constructor <;> constructor <;> intro h <;> try first | exact hp h | exact hn h
  · rcases Int.lt_trichotomy (c / g) 0 with h' | h' | h'
    · have := hn h'; omega
    · have := hz h'; omega
    · exact h'
  · rcases Int.lt_trichotomy (c / g) 0 with h' | h' | h'
    · exact h'
    · have := hz h'; omega
    · have := hp h'; omega

/-- **No inequality is turned round**: each coefficient is divided by one positive number, and keeps its sign. -/
theorem norm_sign (r : Row) : ∃ g : Nat, 0 < g ∧ (norm r).1 = r.1.map (· / (g : Int)) ∧ ∀ c ∈ r.1, (0 < c / (g : Int) ↔ 0 < c) ∧ (c / (g : Int) < 0 ↔ c < 0) := by
  unfold norm
  split
  · refine ⟨1, Nat.one_pos, ?_, fun c _ => by rw [Int.natCast_one, Int.ediv_one]; exact ⟨Iff.rfl, Iff.rfl⟩⟩
    rw [Int.natCast_one]
    exact (List.map_id'' (fun c => Int.ediv_one c) r.1).symm
  · rename_i h
    exact ⟨_, Nat.pos_of_ne_zero h, rfl, fun c hc => sign_div (Nat.pos_of_ne_zero h) (common_emod hc)⟩

theorem ceil_one (k : Int) : ceil k 1 = k := by unfold ceil Diff.ceilDiv; rw [Int.natCast_one, Int.ediv_one, Int.neg_neg]

theorem norm_of_one {r : Row} (h : common r.1 = 1) : norm r = r := by
  unfold norm
  rw [ite_eq_right (by rw [h]; exact Nat.one_ne_zero), h]
  exact Prod.ext (by show r.1.map (· / ((1 : Nat) : Int)) = r.1; rw [Int.natCast_one]; exact List.map_id'' (fun c => Int.ediv_one c) r.1) (ceil_one r.2)

/-- **A row with the coefficient 1 or -1 is in normal form.** So a row that an elimination uses is never changed. -/
theorem norm_unit {r : Row} {c : Int} (hc : c ∈ r.1) (h : c.natAbs = 1) : norm r = r :=
  norm_of_one (Nat.dvd_one.mp (h ▸ common_dvd c hc))

theorem common_mul (m : Nat) : ∀ cs : List Int, common (cs.map ((m : Int) * ·)) = m * common cs
  | [] => rfl
  | c :: cs => by
    show Nat.gcd ((m : Int) * c).natAbs (common (cs.map ((m : Int) * ·))) = m * Nat.gcd c.natAbs (common cs)
    rw [common_mul m cs, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]

/-- The common divisor afterwards. -/
theorem common_norm {r : Row} (h : common r.1 ≠ 0) : common (norm r).1 = 1 := by
  unfold norm
  rw [ite_eq_right h]
  show common (r.1.map (· / (common r.1 : Int))) = 1
  have e : (r.1.map (· / (common r.1 : Int))).map ((common r.1 : Int) * ·) = r.1 := by
    rw [List.map_map]
    exact (List.map_congr_left fun c hc => Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (common_emod hc))).trans (List.map_id'' (fun _ => rfl) r.1)
  have := common_mul (common r.1) (r.1.map (· / (common r.1 : Int)))
  rw [e] at this
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h) (this.symm.trans (Nat.mul_one _).symm)

/-- **A second division changes nothing.** -/
theorem norm_idem (r : Row) : norm (norm r) = norm r := by
  by_cases h : common r.1 = 0
  · rw [show norm r = r from ite_eq_left h]; exact ite_eq_left h
  · exact norm_of_one (common_norm h)

/-- **A positive multiple has the same normal form**, where some coefficient isn't 0. A negative multiple is another inequality, and there is no such statement. -/
theorem norm_scale {m : Nat} (hm : 0 < m) {r : Row} (h : common r.1 ≠ 0) : norm (r.1.map ((m : Int) * ·), (m : Int) * r.2) = norm r := by
  have hm' : (0 : Int) < m := Int.natCast_pos.mpr hm
  unfold norm
  rw [ite_eq_right h]
  dsimp only
  rw [common_mul, ite_eq_right (Nat.mul_ne_zero (Nat.ne_of_gt hm) h)]
  unfold divide ceil Diff.ceilDiv
  dsimp only
  rw [Int.natCast_mul, ← Int.mul_neg, Int.mul_ediv_mul_of_pos _ _ hm', List.map_map]
  exact congrArg (·, _) (List.map_congr_left fun c _ => Int.mul_ediv_mul_of_pos _ _ hm')

/-! ## Lists of rows -/

theorem holds_map (y : List Nat) (rows : List Row) : Holds (rows.map norm) y ↔ Holds rows y :=
  ⟨fun h r hr => (norm_iff r y).mp (h _ (List.mem_map_of_mem hr)), fun h s hs => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs; exact (norm_iff r y).mpr (h r hr)⟩

/-- **Some of the rows, in their order, each as it was or divided.** -/
inductive Thin : List Row → List Row → Prop where
  | nil : Thin [] []
  | skip {rows' rows : List Row} (r : Row) : Thin rows' rows → Thin rows' (r :: rows)
  | keep {rows' rows : List Row} (r : Row) : Thin rows' rows → Thin (r :: rows') (r :: rows)
  | divided {rows' rows : List Row} (r : Row) : Thin rows' rows → Thin (norm r :: rows') (r :: rows)

theorem Thin.length_le {rows' rows : List Row} (h : Thin rows' rows) : rows'.length ≤ rows.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | skip _ _ ih => exact Nat.le_succ_of_le ih
  | keep _ _ ih | divided _ _ ih => exact Nat.succ_le_succ ih

theorem Thin.of_sublist {rows' rows : List Row} (h : rows'.Sublist rows) : Thin rows' rows := by
  induction h with
  | slnil => exact .nil
  | cons r _ ih => exact .skip r ih
  | cons_cons r _ ih => exact .keep r ih

theorem Thin.map : ∀ rows : List Row, Thin (rows.map norm) rows
  | [] => .nil
  | r :: rows => .divided r (Thin.map rows)

theorem Thin.trans {a b c : List Row} (h : Thin a b) (h' : Thin b c) : Thin a c := by
  induction h' generalizing a with
  | nil => exact h
  | skip r _ ih => exact .skip r (ih h)
  | keep r _ ih =>
    cases h with
    | skip _ h => exact .skip r (ih h)
    | keep _ h => exact .keep r (ih h)
    | divided _ h => exact .divided r (ih h)
  | divided r _ ih =>
    cases h with
    | skip _ h => exact .skip r (ih h)
    | keep _ h => exact .divided r (ih h)
    | divided _ h => rw [norm_idem]; exact .divided r (ih h)

theorem Thin.append {a b c d : List Row} (h : Thin a b) (h' : Thin c d) : Thin (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact h'
  | skip r _ ih => exact .skip r ih
  | keep r _ ih => exact .keep r ih
  | divided r _ ih => exact .divided r ih

/-- **A way to change rows and to leave some out**, with its proofs: the solutions stay, and nothing is there that wasn't, but for a division. -/
structure Cleaner where
  clean : List Row → List Row
  ok : ∀ (rows : List Row) (y : List Nat), Holds (clean rows) y ↔ Holds rows y
  thin : ∀ rows : List Row, Thin (clean rows) rows

/-- Step M42's. -/
def ofRule (R : Rule) : Cleaner := ⟨R.clean, fun rows y => clean_iff y rows, fun rows => .of_sublist (clean_sublist rows)⟩

/-- **Divide each row, then compare them.** -/
def normal (R : Rule) : Cleaner where
  clean rows := R.clean (rows.map norm)
  ok rows y := (clean_iff y _).trans (holds_map y rows)
  thin rows := (Thin.of_sublist (clean_sublist _)).trans (.map rows)

/-- **Compare, divide, and compare again.** A comparison that a division would spoil is made before it. -/
def around (R : Rule) : Cleaner where
  clean rows := R.clean ((R.clean rows).map norm)
  ok rows y := (clean_iff y _).trans ((holds_map y _).trans (clean_iff y rows))
  thin rows := ((Thin.of_sublist (clean_sublist _)).trans (.map _)).trans (.of_sublist (clean_sublist rows))

variable {R : Cleaner}

/-- **What `normal` leaves is in normal form.** -/
theorem normal_norm {R : Rule} {rows : List Row} : ∀ r ∈ (normal R).clean rows, norm r = r := fun r hr => by
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp ((clean_sublist _).subset hr); exact norm_idem s

theorem around_norm {R : Rule} {rows : List Row} : ∀ r ∈ (around R).clean rows, norm r = r := fun r hr => by
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp ((clean_sublist _).subset hr); exact norm_idem s

/-! ## Chains with cleaned rows -/

/-- **Eliminations one after another, with the rows cleaned after each.** As step M35's chain otherwise. -/
inductive Chain (R : Cleaner) : List Row → List Row → Type where
  | done {rows : List Row} : Chain R rows rows
  | take {rows out : List Row} (i : Nat) (p : Parts) (ok : split i 0 rows = .ok p) (rest : Chain R (R.clean p.project) out) : Chain R rows out

variable {α β : Type} {rows out : List Row}

/-- The list without the places of the chain. -/
def Chain.forget : {rows out : List Row} → Chain R rows out → List α → List α
  | _, _, .done, xs => xs
  | _, _, .take i _ _ rest, xs => rest.forget (without i xs)

/-- **The hidden numbers put back.** The rows that were left out aren't needed: each number is the least for the rows before its elimination. -/
def Chain.lift : {rows out : List Row} → Chain R rows out → List Nat → List Nat
  | _, _, .done, y => y
  | _, _, .take i p _ rest, y => let z := rest.lift y; insertAt i (p.witness z) z

def Chain.places : {rows out : List Row} → Chain R rows out → List Nat
  | _, _, .done => []
  | _, _, .take i _ _ rest => i :: rest.places

/-- Each place is one of the unknowns of that moment, for `n` at the start and `m` at the end. -/
def Chain.Fits : {rows out : List Row} → Chain R rows out → Nat → Nat → Prop
  | _, _, .done, n, m => n = m
  | _, _, .take i _ _ rest, n, m => i < n ∧ rest.Fits (n - 1) m

def Chain.kept (c : Chain R rows out) (n : Nat) : List Nat := c.forget (List.range n)

/-- The numbers of rows after each link: as they are made, and as they are left. -/
def Chain.counts : {rows out : List Row} → Chain R rows out → List (Nat × Nat)
  | _, _, .done => []
  | _, _, .take _ p _ rest => (leaves p, (R.clean p.project).length) :: rest.counts

theorem forget_map (f : α → β) : ∀ {rows out : List Row} (c : Chain R rows out) (xs : List α), c.forget (xs.map f) = (c.forget xs).map f
  | _, _, .done, _ => rfl
  | _, _, .take i _ _ rest, xs => by
    show rest.forget (without i (xs.map f)) = _
    rw [M35Chain.without_map, forget_map f rest]; rfl

theorem forget_length : ∀ {rows out : List Row} (c : Chain R rows out) {n m : Nat} {xs : List α}, c.Fits n m → xs.length = n →
    (c.forget xs).length = m
  | _, _, .done, _, _, _, h, hl => hl.trans h
  | _, _, .take i _ _ rest, _, _, xs, h, hl => forget_length rest h.2 (by
      have := length_without (y := xs) (hl ▸ h.1); omega)

theorem forget_eq_kept (c : Chain R rows out) (y : List Nat) : c.forget y = (c.kept y.length).map (at0 y) := by
  unfold Chain.kept
  rw [← forget_map, M35Chain.at0_map]

theorem lift_length : ∀ {rows out : List Row} (c : Chain R rows out) {n m : Nat} {y : List Nat}, c.Fits n m → y.length = m → (c.lift y).length = n
  | _, _, .done, _, _, _, h, hl => hl.trans h.symm
  | _, _, .take i p _ rest, n, _, y, h, hl => by
    have hi := h.1
    have := lift_length rest h.2 hl
    show (insertAt i (p.witness (rest.lift y)) (rest.lift y)).length = n
    rw [length_insertAt (by omega), this]; omega

theorem forget_lift : ∀ {rows out : List Row} (c : Chain R rows out) {n m : Nat} {y : List Nat}, c.Fits n m → y.length = m → c.forget (c.lift y) = y
  | _, _, .done, _, _, _, _, _ => rfl
  | _, _, .take i p _ rest, _, _, y, h, hl => by
    have hi := h.1
    show rest.forget (without i (insertAt i (p.witness (rest.lift y)) (rest.lift y))) = y
    rw [M35Chain.without_insertAt (by rw [lift_length rest h.2 hl]; omega)]
    exact forget_lift rest h.2 hl

/-- **From the end to the start**: the rows that were left out hold as well, and then step M29's witness completes the point. -/
theorem lift_holds : ∀ {rows out : List Row} (c : Chain R rows out) {y : List Nat}, Holds out y → Holds rows (c.lift y)
  | _, _, .done, _, h => h
  | _, _, .take _ p ok rest, _, h => (split_iff ok).mpr (p.at_witness ((R.ok _ _).mp (lift_holds rest h)))

theorem forget_holds : ∀ {rows out : List Row} (c : Chain R rows out) {n m : Nat} {z : List Nat}, c.Fits n m → z.length = n → Holds rows z →
    Holds out (c.forget z)
  | _, _, .done, _, _, _, _, _, h => h
  | _, _, .take i _ ok rest, _, _, z, hf, hl, h => by
    have hi' : i < z.length := hl ▸ hf.1
    refine forget_holds rest hf.2 (by have := length_without hi'; omega) ((R.ok _ _).mpr ((project_iff ok _).mpr ⟨at0 z i, ?_⟩))
    rw [insertAt_without hi']; exact h

/-! ## The driver -/

/-- The rows at the start are cleaned too. -/
structure Result (R : Cleaner) (rows : List Row) where
  out : List Row
  chain : Chain R (R.clean rows) out

/-- The numbers of rows at the start and after each link: as they are made, and as they are left. -/
def Result.counts (r : Result R rows) : List (Nat × Nat) := (rows.length, (R.clean rows).length) :: r.chain.counts

/-- **Step M35's driver with the rows cleaned.** The limit is for the rows as they are made, before any of them goes. -/
def go (R : Cleaner) (limit : Nat) : (names order : List Nat) → (after : Nat) → (rows : List Row) → Except Stop ((out : List Row) × Chain R rows out)
  | _, [], _, rows => .ok ⟨rows, .done⟩
  | names, x :: order, after, rows =>
    if x ∈ names then
      match ok : split (names.idxOf x) 0 rows with
      | .error why => .error (.unsupported x after why)
      | .ok p =>
        if leaves p ≤ limit then
          match go R limit (names.erase x) order (after + 1) (R.clean p.project) with
          | .error s => .error s
          | .ok r => .ok ⟨r.1, .take (names.idxOf x) p ok r.2⟩
        else .error (.rows x after (leaves p))
    else .error (.absent x after)

/-- For the rows of `n` unknowns. In a refusal, the number of the row is among the cleaned rows of that moment. -/
def run (R : Cleaner) (limit n : Nat) (order : List Nat) (rows : List Row) : Except Stop (Result R rows) :=
  match go R limit (List.range n) order 0 (R.clean rows) with
  | .error s => .error s
  | .ok r => .ok ⟨r.1, r.2⟩

variable {limit n : Nat} {order : List Nat}

theorem go_of_run {r : Result R rows} (h : run R limit n order rows = .ok r) : go R limit (List.range n) order 0 (R.clean rows) = .ok ⟨r.out, r.chain⟩ := by
  unfold run at h
  split at h
  · cases h
  · rename_i hg; cases h; exact hg

theorem go_spec {limit : Nat} : ∀ {order names : List Nat} {after : Nat} {rows : List Row} {r : (out : List Row) × Chain R rows out},
    go R limit names order after rows = .ok r →
    r.2.forget names = order.foldl List.erase names ∧ r.2.Fits names.length (names.length - order.length) ∧ order.length ≤ names.length ∧
      ∀ k ∈ r.2.counts, k.1 ≤ limit ∧ k.2 ≤ k.1
  | [], _, _, _, _, h => by cases h; exact ⟨rfl, rfl, Nat.zero_le _, nofun⟩
  | x :: order, names, after, rows, r, h => by
    unfold go at h
    split at h
    · rename_i hx
      split at h
      · cases h
      · rename_i p _
        split at h
        · rename_i hp
          split at h
          · cases h
          · rename_i r' hr
            cases h
            obtain ⟨h1, h2, h3, h4⟩ := go_spec hr
            obtain ⟨hw, hl, hi⟩ := M35Chain.without_idxOf x names hx
            have hl : (names.erase x).length = names.length - 1 := by omega
            rw [hl] at h2 h3
            refine ⟨?_, ⟨hi, ?_⟩, by rw [List.length_cons]; omega, List.forall_mem_cons.mpr ⟨⟨hp, ?_⟩, h4⟩⟩
            · show r'.2.forget (without (names.idxOf x) names) = _
              rw [hw]; exact h1
            · rw [List.length_cons, show names.length - (order.length + 1) = names.length - 1 - order.length by omega]; exact h2
            · exact M35Chain.project_length p ▸ (R.thin _).length_le
        · cases h
    · cases h

/-- **The driver is exact, for the original rows**: the last rows hold for some visible numbers exactly when hidden numbers complete them. -/
theorem run_iff {r : Result R rows} (h : run R limit n order rows = .ok r) {y : List Nat} (hy : y.length = n - order.length) :
    Holds r.out y ↔ ∃ z : List Nat, z.length = n ∧ Holds rows z ∧ (order.foldl List.erase (List.range n)).map (at0 z) = y := by
  obtain ⟨hk, hf, -⟩ := go_spec (go_of_run h)
  rw [List.length_range] at hf
  have hk : ∀ z : List Nat, z.length = n → r.chain.forget z = (order.foldl List.erase (List.range n)).map (at0 z) := fun z hz => by
    rw [forget_eq_kept, hz]; exact congrArg _ hk
  constructor
  · intro ho
    have hl := lift_length r.chain hf hy
    exact ⟨r.chain.lift y, hl, (R.ok _ _).mp (lift_holds r.chain ho), by rw [← hk _ hl]; exact forget_lift r.chain hf hy⟩
  · rintro ⟨z, hl, hz, e⟩
    rw [← e, ← hk z hl]
    exact forget_holds r.chain hf hl ((R.ok _ _).mpr hz)

/-- **The map from visible to complete solutions**: it gives a solution of the original rows, and it doesn't touch the visible numbers. -/
theorem run_lift {r : Result R rows} (h : run R limit n order rows = .ok r) {y : List Nat} (hy : y.length = n - order.length) (ho : Holds r.out y) :
    (r.chain.lift y).length = n ∧ Holds rows (r.chain.lift y) ∧ r.chain.forget (r.chain.lift y) = y := by
  have hf := (go_spec (go_of_run h)).2.1
  rw [List.length_range] at hf
  exact ⟨lift_length r.chain hf hy, (R.ok _ _).mp (lift_holds r.chain ho), forget_lift r.chain hf hy⟩

/-- **The sizes**: no list of rows was longer than the limit when it was made. -/
theorem run_counts {r : Result R rows} (h : run R limit n order rows = .ok r) : ∀ k ∈ r.chain.counts, k.1 ≤ limit ∧ k.2 ≤ k.1 :=
  (go_spec (go_of_run h)).2.2.2

/-- **The same visible relation as step M35's**, where both come to the end, with orders that take out the same unknowns. -/
theorem run_same {limit' : Nat} {order' : List Nat} {r : Result R rows} {r' : M35Chain.Result rows} (hp : order.Perm order')
    (h : run R limit n order rows = .ok r) (h' : M35Chain.run limit' n order' rows = .ok r') {y : List Nat} (hy : y.length = n - order.length) :
    Holds r.out y ↔ Holds r'.out y := by
  rw [run_iff h hy, M35Chain.run_iff h' (hp.length_eq ▸ hy), M35Chain.run_kept h', M35Chain.erase_all_perm hp]

/-- **Two orders, and two rules, leave the same visible relation.** -/
theorem run_perm {R' : Cleaner} {limit' : Nat} {order' : List Nat} {r : Result R rows} {r' : Result R' rows} (hp : order.Perm order')
    (h : run R limit n order rows = .ok r) (h' : run R' limit' n order' rows = .ok r') {y : List Nat} (hy : y.length = n - order.length) :
    Holds r.out y ↔ Holds r'.out y := by
  rw [run_iff h hy, run_iff h' (hp.length_eq ▸ hy), M35Chain.erase_all_perm hp]

theorem go_lift {limit limit' : Nat} : ∀ {order names : List Nat} {after after' : Nat} {rows rows' : List Row} {r : M35Chain.Result rows}
    {r' : (out : List Row) × Chain R rows' out}, (∀ y, Holds rows' y ↔ Holds rows y) → M35Chain.go limit names order after rows = .ok r →
    go R limit' names order after' rows' = .ok r' → ∀ {y : List Nat}, Holds r.out y → r'.2.lift y = r.chain.lift y
  | [], _, _, _, _, _, _, _, _, h, h', _, _ => by cases h; cases h'; rfl
  | x :: order, names, after, after', rows, rows', r, r', he, h, h', y, hy => by
    unfold M35Chain.go at h
    unfold go at h'
    split at h
    · rename_i hx
      rw [ite_eq_left hx] at h'
      split at h
      · cases h
      · rename_i p hp
        split at h
        · split at h
          · cases h
          · rename_i r₁ hr
            cases h
            split at h'
            · cases h'
            · rename_i p' hp'
              split at h'
              · split at h'
                · cases h'
                · rename_i r₂ hr'
                  cases h'
                  have hs := parts_same hp hp' he
                  have e := go_lift (fun y => (R.ok _ y).trans (hs y).1) hr hr' hy
                  have hz := M35Chain.lift_holds r₁.chain hy
                  show insertAt _ (p'.witness (r₂.2.lift y)) (r₂.2.lift y) = insertAt _ (p.witness (r₁.chain.lift y)) (r₁.chain.lift y)
                  rw [e, (hs _).2 hz]
              · cases h'
        · cases h
    · cases h

/-- **The same map from visible to complete solutions as step M35's**, for the same order: not only some completion, but the same numbers. -/
theorem run_lift_same {limit' : Nat} {r : M35Chain.Result rows} {r' : Result R rows} (h : M35Chain.run limit n order rows = .ok r)
    (h' : run R limit' n order rows = .ok r') {y : List Nat} (hy : Holds r.out y) : r'.chain.lift y = r.chain.lift y :=
  go_lift (fun y => R.ok rows y) h (go_of_run h') hy

/-! ## No order is lost -/

/-- A place with the coefficient 0 doesn't change the common divisor. -/
theorem common_without : ∀ {i : Nat} {cs : List Int}, cAt cs i = 0 → common (without i cs) = common cs
  | 0, [], _ | _ + 1, [], _ => rfl
  | 0, c :: cs, h => by
    have h : c = 0 := h
    show common cs = Nat.gcd c.natAbs (common cs)
    rw [h]; exact (Nat.gcd_zero_left _).symm
  | i + 1, c :: cs, h => congrArg (Nat.gcd c.natAbs) (common_without (i := i) (cs := cs) h)

theorem norm_without {i : Nat} {r : Row} (h : cAt r.1 i = 0) : (without i (norm r).1, (norm r).2) = norm (without i r.1, r.2) := by
  unfold norm
  rw [show common (without i r.1, r.2).1 = common r.1 from common_without h]
  split
  · rfl
  · exact congrArg (·, _) (M35Chain.without_map _ i r.1)

theorem cAt_mem : ∀ {i : Nat} {cs : List Int}, cAt cs i ≠ 0 → cAt cs i ∈ cs
  | 0, [], h | _ + 1, [], h => absurd rfl h
  | 0, _ :: _, _ => .head _
  | i + 1, _ :: cs, h => .tail _ (cAt_mem (i := i) (cs := cs) h)

theorem cAt_norm {i : Nat} {r : Row} (h : cAt r.1 i = 0) : cAt (norm r).1 i = 0 := by
  unfold norm
  split
  · exact h
  · show cAt (r.1.map (· / (common r.1 : Int))) i = 0
    generalize (common r.1 : Int) = g
    generalize r.1 = cs at h
    induction cs generalizing i with
    | nil => cases i <;> rfl
    | cons c cs ih =>
      cases i with
      | zero => have h : c = 0 := h; show c / g = 0; rw [h, Int.zero_ediv]
      | succ i => exact ih (i := i) h

/-- **The parts of thinner rows are thinner**, and no row that the elimination uses was changed. -/
theorem split_thin {i : Nat} {rows' rows : List Row} (h : Thin rows' rows) : ∀ (j j' : Nat) (p : Parts), split i j rows = .ok p →
    ∃ p', split i j' rows' = .ok p' ∧ Thin p'.free p.free ∧ p'.lowers.Sublist p.lowers ∧ p'.uppers.Sublist p.uppers := by
  induction h with
  | nil => intro _ _ _ h; cases h; exact ⟨⟨[], [], []⟩, rfl, .nil, .slnil, .slnil⟩
  | skip r _ ih =>
    intro j j' p h
    unfold split at h
    dsimp only at h
    split at h
    · obtain ⟨q, hq, rfl⟩ := map_ok h
      obtain ⟨p', h1, h2, h3, h4⟩ := ih _ j' _ hq
      exact ⟨p', h1, .skip _ h2, h3, h4⟩
    · split at h
      · obtain ⟨q, hq, rfl⟩ := map_ok h
        obtain ⟨p', h1, h2, h3, h4⟩ := ih _ j' _ hq
        exact ⟨p', h1, h2, .cons _ h3, h4⟩
      · split at h
        · obtain ⟨q, hq, rfl⟩ := map_ok h
          obtain ⟨p', h1, h2, h3, h4⟩ := ih _ j' _ hq
          exact ⟨p', h1, h2, h3, .cons _ h4⟩
        · cases h
  | keep r _ ih =>
    intro j j' p h
    exact step ih h
  | divided r _ ih =>
    intro j j' p h
    by_cases hc : cAt r.1 i = 0
    · unfold split at h
      dsimp only at h
      rw [ite_eq_left hc] at h
      obtain ⟨q, hq, rfl⟩ := map_ok h
      obtain ⟨p', h1, h2, h3, h4⟩ := ih _ (j' + 1) _ hq
      refine ⟨{ p' with free := norm (without i r.1, r.2) :: p'.free }, ?_, .divided _ h2, h3, h4⟩
      unfold split
      dsimp only
      rw [ite_eq_left (cAt_norm hc), h1, norm_without hc]; rfl
    · have hu : (cAt r.1 i).natAbs = 1 := by
        unfold split at h
        dsimp only at h
        rw [ite_eq_right hc] at h
        split at h
        · rename_i e; rw [e]; rfl
        · split at h
          · rename_i e; rw [e]; rfl
          · cases h
      rw [norm_unit (cAt_mem hc) hu]
      exact step ih h
where
  step {i j j' : Nat} {r : Row} {rows' rows : List Row} {p : Parts} (ih : ∀ (j j' : Nat) (p : Parts), split i j rows = .ok p →
      ∃ p', split i j' rows' = .ok p' ∧ Thin p'.free p.free ∧ p'.lowers.Sublist p.lowers ∧ p'.uppers.Sublist p.uppers)
      (h : split i j (r :: rows) = .ok p) :
      ∃ p', split i j' (r :: rows') = .ok p' ∧ Thin p'.free p.free ∧ p'.lowers.Sublist p.lowers ∧ p'.uppers.Sublist p.uppers := by
    unfold split at h
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨q, hq, rfl⟩ := map_ok h
      obtain ⟨p', h1, h2, h3, h4⟩ := ih _ (j' + 1) _ hq
      refine ⟨{ p' with free := (without i r.1, r.2) :: p'.free }, ?_, .keep _ h2, h3, h4⟩
      unfold split
      rw [ite_eq_left hc, h1]; rfl
    · rename_i hc
      split at h
      · rename_i hc1
        obtain ⟨q, hq, rfl⟩ := map_ok h
        obtain ⟨p', h1, h2, h3, h4⟩ := ih _ (j' + 1) _ hq
        refine ⟨{ p' with lowers := (without i r.1, r.2) :: p'.lowers }, ?_, h2, .cons_cons _ h3, h4⟩
        unfold split
        rw [ite_eq_right hc, ite_eq_left hc1, h1]; rfl
      · rename_i hc1
        split at h
        · rename_i hc2
          obtain ⟨q, hq, rfl⟩ := map_ok h
          obtain ⟨p', h1, h2, h3, h4⟩ := ih _ (j' + 1) _ hq
          refine ⟨{ p' with uppers := (without i r.1, r.2) :: p'.uppers }, ?_, h2, h3, .cons_cons _ h4⟩
          unfold split
          rw [ite_eq_right hc, ite_eq_right hc1, ite_eq_left hc2, h1]; rfl
        · cases h

theorem project_thin {p p' : Parts} (hf : Thin p'.free p.free) (hl : p'.lowers.Sublist p.lowers) (hu : p'.uppers.Sublist p.uppers) : Thin p'.project p.project :=
  (hf.append (.of_sublist hu)).append (.of_sublist (M42Thin.pairs_sublist hu hl))

theorem go_take {limit x after : Nat} {names order : List Nat} {rows : List Row} {p : Parts} (hx : x ∈ names) (hp : split (names.idxOf x) 0 rows = .ok p)
    (hl : leaves p ≤ limit) {r : (out : List Row) × Chain R (R.clean p.project) out}
    (h : go R limit (names.erase x) order (after + 1) (R.clean p.project) = .ok r) :
    go R limit names (x :: order) after rows = .ok ⟨r.1, .take (names.idxOf x) p hp r.2⟩ := by
  unfold go
  rw [ite_eq_left hx]
  split
  · rename_i he; rw [hp] at he; cases he
  · rename_i q hq
    have : p = q := Except.ok.inj (hp.symm.trans hq)
    subst this
    rw [ite_eq_left hl, h]

theorem go_of_go {limit : Nat} : ∀ {order names : List Nat} {after : Nat} {rows rows' : List Row} {r : M35Chain.Result rows}, Thin rows' rows →
    M35Chain.go limit names order after rows = .ok r → ∃ r' : (out : List Row) × Chain R rows' out, go R limit names order after rows' = .ok r' ∧
      NoMore (r'.2.counts.map Prod.fst) r.chain.counts ∧ r'.1.length ≤ r.out.length
  | [], _, _, _, _, _, hs, h => by cases h; exact ⟨⟨_, .done⟩, rfl, .nil, hs.length_le⟩
  | x :: order, names, after, rows, rows', r, hs, h => by
    unfold M35Chain.go at h
    split at h
    · rename_i hx
      split at h
      · cases h
      · rename_i p hp
        split at h
        · rename_i hl
          split at h
          · cases h
          · rename_i r₁ hr
            cases h
            obtain ⟨p', h1, h2, h3, h4⟩ := split_thin hs _ 0 _ hp
            have hps := project_thin h2 h3 h4
            have hle : leaves p' ≤ leaves p := by rw [← M35Chain.project_length, ← M35Chain.project_length]; exact hps.length_le
            obtain ⟨r', g1, g2, g3⟩ := go_of_go ((R.thin _).trans hps) hr
            exact ⟨⟨r'.1, .take _ p' h1 r'.2⟩, go_take hx h1 (Nat.le_trans hle hl) g1, .cons hle g2, g3⟩
        · cases h
    · cases h

/-- **Where step M35's driver comes to the end, this one does too**, for each cleaner and with the same limit. After each link it has made at most as many rows,
and at most as many are left at the end. The other direction is false: a row that goes can be the one that stops step M35. -/
theorem run_of_run {r : M35Chain.Result rows} (h : M35Chain.run limit n order rows = .ok r) :
    ∃ r' : Result R rows, run R limit n order rows = .ok r' ∧ NoMore (r'.chain.counts.map Prod.fst) r.chain.counts ∧ r'.out.length ≤ r.out.length := by
  obtain ⟨r', h1, h2, h3⟩ := go_of_go (R := R) (R.thin rows) h
  exact ⟨⟨r'.1, r'.2⟩, by unfold run; rw [h1], h2, h3⟩

/-! ## The values of a term -/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.ValueAnswer (reachOk_sound)

/-- **The values of the term, from the last rows**, as in step M35: its result is the first unknown, and the order doesn't take that out. -/
theorem derives_iff_visible {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} (hf : FirstResult ρ e = true)
    {r : Result R (rowsOf (system (numIx ρ) 0 e).2)} (h : run R limit (system (numIx ρ) 0 e).1 order (rowsOf (system (numIx ρ) 0 e).2) = .ok r)
    (hk : (order.foldl List.erase (List.range (system (numIx ρ) 0 e).1)).head? = some 0) {v : Val a} (hv : Total v) {m : Nat} (hm : v.num? = some m) :
    Derives ρ e v ↔ ∃ ys : List Nat, ys.length + 1 = (system (numIx ρ) 0 e).1 - order.length ∧ Holds r.out (m :: ys) := by
  obtain ⟨ks, hks⟩ : ∃ ks, order.foldl List.erase (List.range (system (numIx ρ) 0 e).1) = 0 :: ks := by
    cases hc : order.foldl List.erase (List.range (system (numIx ρ) 0 e).1) with
    | nil => rw [hc] at hk; cases hk
    | cons k ks => rw [hc] at hk; cases hk; exact ⟨ks, rfl⟩
  constructor
  · intro hd
    obtain ⟨y, m', h1, h2, -, h3, h4⟩ := equation_sol (Under.zero ρ) hv hd (first_result hf).2
    rw [hm] at h3; cases h3
    rw [dot_first_only] at h4
    have hl : ((0 :: ks).map (at0 y)).length = (system (numIx ρ) 0 e).1 - order.length := by
      have hs := go_spec (go_of_run h)
      rw [List.length_map, ← hks, ← hs.1, forget_length r.chain hs.2.1 rfl, List.length_range]
    refine ⟨ks.map (at0 y), hl, ?_⟩
    have := (run_iff h hl).mpr ⟨y, h1, rowsOf_holds.mpr h2, by rw [hks]⟩
    rwa [List.map_cons, show at0 y 0 = m by omega] at this
  · rintro ⟨ys, hl, h1⟩
    obtain ⟨z, hz, hh, he⟩ := (run_iff h (y := m :: ys) hl).mp h1
    rw [hks, List.map_cons] at he
    exact (reachOk_sound (reachOk_of_first hf hm hz (rowsOf_holds.mp hh) (List.cons.inj he).1)).derives

end Cleap.Bridge.M52Norm
