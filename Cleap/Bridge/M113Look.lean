import Cleap.Bridge.M113Round
import Cleap.Bridge.M92Stages

/-!
# Cleap.Bridge.M113Look: one look at the facts of a round in place of checks at its pivots (step M113, an experiment)

doc/TASK-LEAN-AFTER-928.md M113; doc/reports/REPORT-M113.md.

* `spend`, `small`: **the look.** It asks whether the absolute numbers of each fact have a sum below `2 ^ b`. It takes each number off an allowance and stops where one doesn't fit, so it makes no number of more than `b` bits (`rests_fit`).
* `small_size`: after it, no table of the round has a number of more than `b * (n + 1)` bits. This is step M95's bound.
* **Two contracts.** `Within limit all`: no number that an operation makes is longer than the limit (`metered`, step M92). `Kept within the limit`: only the tables are (`stored`). They have looks of their own: `room` for all numbers, `keep` for tables.
* `mixed`, `mixed_find`: no checks in a round after a look with `room`. **This is step M92's finder**: the same answers, stops, refusals and notes. `mixed_covered`: so step M92's bounds hold for it.
* `half`, `half_find`: the same for the contract of the tables.
* `stored_wider`, `metered_stored`: a run of the tables' contract that no table stopped is step M92's with `2 * d + 1` bits, and one of step M92's is one of the tables' contract.
* `stored_covered`: **every number of the tables' contract has at most `2 * d + 1` bits**, those of the first refused step included, in each run.
* `alone`, `alone_find`: a round is refused if the look says no. What it still answers is step M92's.

**Nothing here is trusted.** Of the commands only `#logic_neg_find` runs it (step LU4).
-/

open Cleap.Source (Ctx Ty Tm Val Env Total Derives)

namespace Cleap.Bridge.M113Look

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M30Bound (Tab Eqn start)
open Cleap.Bridge.M41Pair (Direction directions objective)
open Cleap.Bridge.M57Bits (Op longest numbers len longest_le le_longest len_le need_size need_fits)
open Cleap.Bridge.M76Loop (Meter Event)
open Cleap.Bridge.M83Sums (firstHalf secondHalf)
open Cleap.Bridge.M92Joint (Inner Caps Notes Limits Result)
open Cleap.Bridge.M95Reach (Reach Honest total weight start_bits)
open Cleap.Bridge.M113Guard
open Cleap.Bridge.M113Round

variable {ν μ : Type}

/-! ## The look -/

/-- `k` numbers, and their absolute values are at most `m` together. **Each is taken off what is left**, so no sum is made. -/
def spend : (k m : Nat) → List Int → Bool
  | 0, _, [] => true
  | k + 1, m, z :: zs => decide (z.natAbs ≤ m) && spend k (m - z.natAbs) zs
  | _, _, _ => false

/-- What is left on the way. -/
def rests : Nat → List Int → List Nat
  | m, [] => [m]
  | m, z :: zs => m :: rests (m - z.natAbs) zs

theorem rests_le : ∀ (m : Nat) (zs : List Int), ∀ r ∈ rests m zs, r ≤ m
  | _, [], _, h => by cases h with | head => exact Nat.le_refl _ | tail _ h => cases h
  | m, z :: zs, r, h => by
    cases h with
    | head => exact Nat.le_refl _
    | tail _ h => exact Nat.le_trans (rests_le _ zs r h) (Nat.sub_le ..)

/-- **The look makes no number of more than `b` bits**, however large the sums are. -/
theorem rests_fit (b : Nat) (zs : List Int) : ∀ r ∈ rests (2 ^ b - 1) zs, len (r : Int) ≤ b := fun r h =>
  len_le.mpr (Nat.lt_of_le_of_lt (rests_le _ zs r h) (Nat.sub_lt (Nat.pow_pos Nat.two_pos) Nat.one_pos))

theorem spend_ok : ∀ (k m : Nat) (zs : List Int), spend k m zs = true ↔ zs.length = k ∧ (zs.map Int.natAbs).sum ≤ m
  | 0, m, [] => ⟨fun _ => ⟨rfl, Nat.zero_le _⟩, fun _ => rfl⟩
  | 0, _, _ :: _ => ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | _ + 1, _, [] => ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | k + 1, m, z :: zs => by
    unfold spend
    rw [Bool.and_eq_true, decide_eq_true_eq, spend_ok k _ zs, List.map_cons, List.sum_cons, List.length_cons]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨congrArg _ h2, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, Nat.succ.inj h1, by omega⟩⟩

/-- **A fact with the name of an unknown must be that it is at least 0.** The finder makes such facts: a bound or a cut can give back `0 ≤ y`, under its own name. Step M95 reads the names so. -/
def honest (n : Nat) (f : Src × Row) : Bool := match f.1 with
  | .unknown j => decide (n ≤ j) || decide (f.2 = (AbsCases.unit n j (-1), 0))
  | _ => true

theorem honest_ok {n : Nat} {f : Src × Row} (h : honest n f = true) (j : Nat) (hj : j < n) (e : f.1 = .unknown j) : f.2 = (AbsCases.unit n j (-1), 0) := by
  unfold honest at h
  rw [e] at h
  exact (Bool.or_eq_true_iff.mp h).elim (fun h => absurd (of_decide_eq_true h) (Nat.not_le.mpr hj)) of_decide_eq_true

/-- **The look at a round's facts**: each has `n` coefficients, and its absolute numbers have a sum below `2 ^ b`. A sum of two unknowns needs `b ≥ 2`. -/
def small (b n : Nat) (facts : List (Src × Row)) : Bool :=
  decide (2 ≤ b) && let m := 2 ^ b - 1; facts.all fun f => honest n f && spend (n + 1) m (f.2.2 :: f.2.1)

theorem small_facts {b n : Nat} {facts : List (Src × Row)} (h : small b n facts = true) : 2 ≤ b ∧ Honest n facts ∧ ∀ f ∈ facts, total f.2 < 2 ^ b := by
  unfold small at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h2 := List.all_eq_true.mp h2
  have pos : 0 < 2 ^ b := Nat.pow_pos Nat.two_pos
  refine ⟨of_decide_eq_true h1, fun f hf => ?_, fun f hf => ?_⟩
  all_goals
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp (h2 f hf)
    obtain ⟨h5, h6⟩ := (spend_ok _ _ _).mp h4
  · exact ⟨Nat.succ.inj h5, honest_ok h3⟩
  · exact Nat.lt_of_le_of_lt h6 (Nat.sub_lt pos Nat.one_pos)

/-- The tables of a round. -/
def InRound (n : Nat) (facts : List (Src × Row)) (t : Tab) : Prop := ∃ k, Reach n 2 (start n facts) k t

/-- **After the look, no table of the round has a longer number.** -/
theorem small_size {b n : Nat} {facts : List (Src × Row)} {t : Tab} (h : small b n facts = true) (r : InRound n facts t) : M57Bits.Tab.size t ≤ b * (n + 1) := by
  obtain ⟨h1, h2, h3⟩ := small_facts h
  obtain ⟨k, r⟩ := r
  have hw : max 2 1 < 2 ^ b := Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos h1)
  exact longest_le.mpr fun z hz => len_le.mpr (Nat.lt_of_lt_of_le (start_bits r h2 (Nat.le_refl _) hw h3 z hz)
    (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.min_le_right ..)))))

/-! ## The lengths that an operation needs -/

theorem ratio_size (t : Tab) (q : Nat) : (Op.ratio t q).need ≤ 2 * M57Bits.Tab.size t := by
  have entry : ∀ r ∈ t.eqns, ∀ z ∈ numbers r, len z ≤ M57Bits.Tab.size t := fun r hr z hz => le_longest (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r, hr, hz⟩))
  refine Nat.le_trans (M57Bits.times_mono ?_ ?_) (M96Gate.times_twice (Nat.le_refl _) (Nat.le_refl _))
  · refine longest_le.mpr fun z hz => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    exact entry r (List.mem_filter.mp hr).1 _ (.head _)
  · refine longest_le.mpr fun z hz => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    exact M96Gate.entry_size (List.mem_filter.mp hr).1 q

theorem size_mono {t u : Tab} (hd : u.den = t.den) (hs : ∀ r ∈ u.eqns, r ∈ t.eqns) : M57Bits.Tab.size u ≤ M57Bits.Tab.size t := by
  refine longest_le.mpr fun z hz => ?_
  cases hz with
  | head => rw [hd]; exact le_longest (.head _)
  | tail _ hz => obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz; exact le_longest (.tail _ (List.mem_flatMap.mpr ⟨r, hs r hr, hz⟩))

theorem size_append {t : Tab} {z : Eqn} {d : Nat} (h : M57Bits.Tab.size t ≤ d) (hz : longest (numbers z) ≤ d) : M57Bits.Tab.size { t with eqns := t.eqns ++ [z] } ≤ d := by
  refine longest_le.mpr fun x hx => ?_
  cases hx with
  | head => exact longest_le.mp h _ (.head _)
  | tail _ hx =>
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.mp hx
    rcases List.mem_append.mp hr with hr | hr
    · exact longest_le.mp h _ (.tail _ (List.mem_flatMap.mpr ⟨r, hr, hx⟩))
    · rw [List.mem_singleton.mp hr] at hx; exact longest_le.mp hz _ hx

theorem size_filter {t : Tab} {f : Eqn → Bool} {d : Nat} (h : M57Bits.Tab.size t ≤ d) : M57Bits.Tab.size { t with eqns := t.eqns.filter f } ≤ d :=
  Nat.le_trans (size_mono (t := t) (u := { t with eqns := t.eqns.filter f }) rfl fun _ h => (List.mem_filter.mp h).1) h

theorem row_size {t : Tab} {z : Eqn} {d : Nat} (h : M57Bits.Tab.size { t with eqns := t.eqns ++ [z] } ≤ d) : longest (numbers z) ≤ d :=
  longest_le.mpr fun _ hx => longest_le.mp h _ (.tail _ (List.mem_flatMap.mpr ⟨z, List.mem_append_right _ (.head _), hx⟩))

/-! ## Rounds without checks -/

/-- The sums that the second half asks for. -/
theorem direction_ok {n : Nat} {dirs : List Direction} (h : dirs = [] ∨ dirs = directions {} n) : ∀ d ∈ dirs, weight d ≤ 2 ∧ ∀ cj ∈ d, cj.2 < n := by
  rcases h with rfl | rfl
  · exact fun _ h => nomatch h
  · intro d hd
    unfold directions at hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      refine ⟨Nat.le_succ 1, fun cj h => ?_⟩
      rw [List.mem_singleton.mp h]; exact List.mem_range.mp hj
    · obtain ⟨i, hi, hd⟩ := List.mem_flatMap.mp hd
      obtain ⟨j, hj, hd⟩ := List.mem_flatMap.mp hd
      have hi := List.mem_range.mp hi
      have hj := Nat.lt_trans (List.mem_range.mp hj) hi
      have two : ∀ a b : Int, a.natAbs = 1 → b.natAbs = 1 → d = [(a, j), (b, i)] → weight d ≤ 2 ∧ ∀ cj ∈ d, cj.2 < n := by
        rintro a b ha hb rfl
        refine ⟨by show a.natAbs + (b.natAbs + 0) ≤ 2; omega, fun cj h => ?_⟩
        cases h with
        | head => exact hj
        | tail _ h => rw [List.mem_singleton.mp h]; exact hi
      unfold M41Pair.signs at hd
      cases hd with
      | head => exact two _ _ rfl rfl rfl
      | tail _ hd => cases hd with
        | head => exact two _ _ rfl rfl rfl
        | tail _ hd => cases hd with
          | head => exact two _ _ rfl rfl rfl
          | tail _ hd => exact two _ _ rfl rfl (List.mem_singleton.mp hd)

/-- **A guard that asks nothing of tables with at most `b * (n + 1)` bits can be left out after the look.** -/
theorem free_suits {b n : Nat} {facts : List (Src × Row)} {dirs : List Direction} (m : Meter ν) {g : Guard ν} (h : small b n facts = true)
    (hd : ∀ d ∈ dirs, weight d ≤ 2 ∧ ∀ cj ∈ d, cj.2 < n)
    (enter : ∀ {t : Tab} (s : ν), M57Bits.Tab.size t ≤ b * (n + 1) → g.enter t s = .ok ((), m.begin t s))
    (ratio : ∀ {t : Tab} (q : Nat) (s : ν), M57Bits.Tab.size t ≤ b * (n + 1) → g.ratio t q s = .ok (m.note (.ratio t q) s))
    (pivot : ∀ {t : Tab} {p : Eqn} {q : Nat} (s : ν), p ∈ t.eqns → p.entries.getD q 0 ≠ 0 → M57Bits.Tab.size t ≤ b * (n + 1) → M57Bits.Tab.size (t.pivot p q) ≤ b * (n + 1) →
      g.pivot t p q s = .ok (t.pivot p q, m.note (.pivot t p q) s))
    (row : ∀ z, longest (numbers z) ≤ b * (n + 1) → g.row z = none) : Suits False n dirs (start n facts) (free m) g := by
  have size {t : Tab} (r : InRound n facts t) := small_size h r
  refine ⟨InRound n facts, { ratio := ?_, pivot := ?_, sub := ?_, row := ?_ }, fun s => ?_⟩
  · intro t r q s; rw [ratio q s (size r)]; exact .ok trivial
  · intro t r p hp q nz s
    have r' : InRound n facts (t.pivot p q) := let ⟨k, r⟩ := r; ⟨k + 1, r.pivot hp nz⟩
    rw [pivot s hp nz (size r) (size r')]; exact .ok r'
  · rintro t ⟨k, r⟩; exact ⟨k, r.sub rfl rfl fun _ h => (List.mem_filter.mp h).1⟩
  · intro t r d hm
    have r' : InRound n facts { t with eqns := t.eqns ++ [objective n t d] } := by
      obtain ⟨k, r⟩ := r
      exact ⟨k, r.objective d (fun cj h => List.mem_map_of_mem (List.mem_range.mpr ((hd d hm).2 cj h))) (hd d hm).1⟩
    exact .inr ⟨(row _ (row_size (size r'))).symm, fun _ => r'⟩
  · rw [enter s (size ⟨0, .refl⟩)]; exact .ok ⟨0, .refl⟩

theorem same_suits {n : Nat} {dirs : List Direction} {first : Tab} (e : Prop) (g : Guard ν) : Suits e n dirs first g g := by
  refine ⟨fun _ => True, { ratio := ?_, pivot := ?_, sub := ?_, row := ?_ }, fun _ => .inr ⟨rfl, fun _ _ => trivial⟩⟩
  · exact fun _ _ _ => .inr ⟨rfl, fun _ _ => trivial⟩
  · exact fun _ _ _ _ _ _ => .inr ⟨rfl, fun _ _ => trivial⟩
  · exact fun _ => trivial
  · exact fun _ _ _ => .inr ⟨rfl, fun _ => trivial⟩

/-! ## The contract for all numbers -/

/-- The longest sums of facts, in bits, after which **every number that an operation makes** has at most `d` bits. -/
def room (d n : Nat) : Nat := (d - 1) / (2 * (n + 1))

theorem room_ok {d n : Nat} (h : 2 ≤ room d n) : 2 * (room d n * (n + 1)) + 1 ≤ d := by
  have h1 : room d n * (2 * (n + 1)) ≤ d - 1 := Nat.div_mul_le_self ..
  have h2 : 0 < d - 1 := Nat.pos_of_ne_zero fun h0 => by unfold room at h; rw [h0, Nat.zero_div] at h; omega
  rw [Nat.mul_left_comm] at h1; omega

/-- **No checks after a look, and step M92's checks in every other round.** -/
def mixed (m : Meter ν) (n : Nat) : Pick ν := fun facts => if small (room m.digits n) n facts then free m else metered m

theorem mixed_suits (m : Meter ν) {n : Nat} {dirs : List Direction} (hd : ∀ d ∈ dirs, weight d ≤ 2 ∧ ∀ cj ∈ d, cj.2 < n) (facts : List (Src × Row)) :
    Suits False n dirs (start n facts) (mixed m n facts) (metered m) := by
  unfold mixed
  split
  · next h =>
    have hr := room_ok (small_facts h).1
    refine free_suits m h hd (fun s ht => ?_) (fun {t} q s ht => ?_) (fun {t p q} s hp nz ht _ => ?_) fun z hz => ?_
    · exact ite_eq_left (Nat.le_trans ht (by omega))
    · exact ite_eq_left (Nat.le_trans (ratio_size t q) (by omega))
    · show m.pivot t p q s = _
      unfold M57Bits.Gauge.pivot M57Bits.Gauge.allow
      have := need_size (q := q) hp
      rw [ite_eq_right nz, ite_eq_left (by omega)]
    · exact ite_eq_left (Nat.le_trans hz (by omega))
  · exact same_suits ..

/-- **The mixed finder is step M92's**, for each request, limit and note: the same answers with the same evidence, the same stops, refusals and halts. -/
theorem mixed_find (n : Nat) (gs : List Con) (lim : Limits) (w : Notes ν μ) (s : ν) (e : μ) :
    find n gs lim w (mixed (w.meter lim.caps.inner) n) s e = M92Joint.find n gs lim w s e :=
  (find_congr fun _ hd facts => mixed_suits _ (direction_ok hd) facts).trans (always_find ..)

/-- Without notes. -/
def run (n : Nat) (gs : List Con) (lim : Limits) : Result n gs Unit Unit := find n gs lim .none (mixed (Notes.none.meter lim.caps.inner) n) () ()

theorem run_same (n : Nat) (gs : List Con) (lim : Limits) : run n gs lim = M92Joint.run n gs lim := mixed_find ..

/-- **So every number of each stage has step M92's bound**, also in the rounds without checks. The notes are of all operations that were done. -/
theorem mixed_covered {n : Nat} {gs : List Con} (lim : Limits) (hn : ∀ g ∈ gs, g.cs.length = n) :
    let r := find n gs lim M92Stages.every (mixed (M92Stages.every.meter lim.caps.inner) n) [] []
    M92Stages.Within n gs lim.caps.inner (M92Stages.tablesOf r) (M92Stages.eventsOf r) := by
  dsimp only
  rw [mixed_find]
  exact M92Stages.find_covered lim hn

/-! ## The contract for tables alone -/

/-- The longest sums of facts, in bits, after which **every table** has at most `d` bits. -/
def keep (d n : Nat) : Nat := d / (n + 1)

theorem keep_ok (d n : Nat) : keep d n * (n + 1) ≤ d := Nat.div_mul_le_self ..

/-- No checks after a look, and a check of each new table in every other round. -/
def half (m : Meter ν) (n : Nat) : Pick ν := fun facts => if small (keep m.digits n) n facts then free m else stored m

theorem half_suits (m : Meter ν) {n : Nat} {dirs : List Direction} (hd : ∀ d ∈ dirs, weight d ≤ 2 ∧ ∀ cj ∈ d, cj.2 < n) (facts : List (Src × Row)) :
    Suits False n dirs (start n facts) (half m n facts) (stored m) := by
  unfold half
  split
  · next h =>
    have hr := keep_ok m.digits n
    refine free_suits m h hd (fun s ht => ite_eq_left (Nat.le_trans ht hr)) (fun _ _ _ => rfl) (fun {t p q} s hp nz _ hu => ?_) fun z hz => ite_eq_left (Nat.le_trans hz hr)
    exact (ite_eq_right nz).trans (ite_eq_left (Nat.le_trans hu hr))
  · exact same_suits ..

/-- **Here too the look changes nothing but the work.** -/
theorem half_find (n : Nat) (gs : List Con) (lim : Limits) (w : Notes ν μ) (s : ν) (e : μ) :
    find n gs lim w (half (w.meter lim.caps.inner) n) s e = find n gs lim w (fun _ => stored (w.meter lim.caps.inner)) s e :=
  find_congr fun _ hd facts => half_suits _ (direction_ok hd) facts

/-- The same notes with another limit. -/
def wider (m : Meter ν) (d : Nat) : Meter ν := { m with digits := d }

theorem row_eq {d d' : Nat} {z : Eqn} (h : (if longest (numbers z) ≤ d then none else some (longest (numbers z))) = none) (le : d ≤ d') :
    longest (numbers z) ≤ d ∧ (if longest (numbers z) ≤ d' then none else some (longest (numbers z))) = none := by
  by_cases hz : longest (numbers z) ≤ d
  · exact ⟨hz, ite_eq_left (Nat.le_trans hz le)⟩
  · rw [ite_eq_right hz] at h; cases h

/-- **What the check of all numbers lets through, the check of the tables lets through.** -/
theorem metered_stored (m : Meter ν) (n : Nat) (dirs : List Direction) (first : Tab) : Suits True n dirs first (metered m) (stored m) := by
  refine ⟨(M57Bits.Tab.size · ≤ m.digits), { ratio := ?_, pivot := ?_, sub := ?_, row := ?_ }, fun s => ?_⟩
  · intro t _ q s
    show Rel _ _ (m.allow _ s) _
    unfold M57Bits.Gauge.allow
    split
    · exact .ok trivial
    · exact .inl ⟨trivial, _, rfl⟩
  · intro t ht p hp q nz s
    show Rel _ _ (m.pivot t p q s) (if _ then _ else _)
    unfold M57Bits.Gauge.pivot M57Bits.Gauge.allow
    rw [ite_eq_right nz, ite_eq_right nz]
    by_cases h : (Op.pivot t p q).need ≤ m.digits
    · have hu : M57Bits.Tab.size (t.pivot p q) ≤ m.digits := Nat.le_trans (M57Bits.pivot_size hp) (Nat.max_le.mpr ⟨ht, h⟩)
      rw [ite_eq_left h]; dsimp only; rw [ite_eq_left hu]; exact .ok hu
    · rw [ite_eq_right h]; exact .inl ⟨trivial, _, rfl⟩
  · exact fun ht => size_filter ht
  · exact fun ht d _ => .inr ⟨rfl, fun h => size_append ht (row_eq h (Nat.le_refl _)).1⟩
  · show Rel _ _ (m.enter first s) (m.enter first s)
    unfold Meter.enter
    split
    · next h => exact .ok h
    · exact .error

/-- **What the check of the tables lets through, the check of all numbers lets through with `2 * d + 1` bits.** -/
theorem stored_wider (m : Meter ν) (n : Nat) (dirs : List Direction) (first : Tab) : Suits True n dirs first (stored m) (metered (wider m (2 * m.digits + 1))) := by
  refine ⟨(M57Bits.Tab.size · ≤ m.digits), { ratio := ?_, pivot := ?_, sub := ?_, row := ?_ }, fun s => ?_⟩
  · intro t ht q s
    have h : (Op.ratio t q).need ≤ (wider m (2 * m.digits + 1)).digits := Nat.le_trans (ratio_size t q) (show 2 * M57Bits.Tab.size t ≤ 2 * m.digits + 1 by omega)
    show Rel _ _ (.ok _) (if _ then _ else _)
    rw [ite_eq_left h]; exact .ok trivial
  · intro t ht p hp q nz s
    have h : (Op.pivot t p q).need ≤ (wider m (2 * m.digits + 1)).digits := Nat.le_trans (need_size hp) (show 2 * M57Bits.Tab.size t + 1 ≤ 2 * m.digits + 1 by omega)
    show Rel _ _ (if _ then _ else _) ((wider m (2 * m.digits + 1)).pivot t p q s)
    unfold M57Bits.Gauge.pivot M57Bits.Gauge.allow
    rw [ite_eq_right nz, ite_eq_right nz, ite_eq_left h]
    dsimp only
    by_cases hu : M57Bits.Tab.size (t.pivot p q) ≤ m.digits
    · rw [ite_eq_left hu]; exact .ok hu
    · rw [ite_eq_right hu]; exact .inl ⟨trivial, _, rfl⟩
  · exact fun ht => size_filter ht
  · intro t ht d _
    by_cases h : (stored m).row (objective n t d) = none
    · obtain ⟨h1, h2⟩ := row_eq h (show m.digits ≤ 2 * m.digits + 1 by omega)
      exact .inr ⟨h.trans h2.symm, fun _ => size_append ht h1⟩
    · exact .inl ⟨trivial, h⟩
  · show Rel _ _ (m.enter first s) ((wider m (2 * m.digits + 1)).enter first s)
    unfold Meter.enter
    by_cases h : M57Bits.Tab.size first ≤ m.digits
    · rw [ite_eq_left h, ite_eq_left (show M57Bits.Tab.size first ≤ (wider m (2 * m.digits + 1)).digits from Nat.le_trans h (show m.digits ≤ 2 * m.digits + 1 by omega))]; exact .ok h
    · rw [ite_eq_right h]; exact .inl ⟨trivial, _, rfl⟩

/-- The limits with another one for the tables. -/
def widen (lim : Limits) (d : Nat) : Limits := { lim with caps := { lim.caps with table := d } }

/-- **An operation on a table of at most `d` bits makes no number of more than `2 * d + 1`.** This holds also for a step whose result is then refused. -/
theorem op_covered {t : Tab} {d : Nat} (h : M57Bits.Tab.size t ≤ d) :
    (∀ q, ∀ z ∈ (Event.op (.ratio t q)).numbers, len z ≤ 2 * d + 1) ∧ ∀ p ∈ t.eqns, ∀ q, ∀ z ∈ (Event.op (.pivot t p q)).numbers, len z ≤ 2 * d + 1 := by
  have h' : M57Bits.Tab.size t ≤ 2 * d + 1 := by omega
  exact ⟨fun q => M76Loop.ratio_covered h' (Nat.le_trans (ratio_size t q) (by omega)),
    fun p hp q => (M76Loop.pivot_covered hp h' (Nat.le_trans (need_size hp) (by omega))).1⟩

theorem stored_keeps (d n : Nat) : Keeps n (M76Loop.Covered (2 * d + 1)) (M57Bits.Tab.size · ≤ d) (stored (Meter.all d)) where
  enter t s hs := by
    rw [show (stored (Meter.all d)).enter t s = if M57Bits.Tab.size t ≤ (Meter.all d).digits then .ok ((), .start t :: s) else .error (.start (M57Bits.Tab.size t), s) from rfl]
    by_cases h : M57Bits.Tab.size t ≤ (Meter.all d).digits
    · rw [ite_eq_left h]; exact ⟨hs.cons (e := .start t) fun z hz => Nat.le_trans (longest_le.mp h z hz) (show d ≤ 2 * d + 1 by omega), h⟩
    · rw [ite_eq_right h]; exact hs
  ratio h q _ hs := hs.cons ((op_covered h).1 q)
  pivot {t} h {p} hp q s hs := by
    dsimp only [stored]
    by_cases nz : p.entries.getD q 0 = 0
    · rw [ite_eq_left nz]; exact hs
    · rw [ite_eq_right nz]
      have k := hs.cons ((op_covered h).2 p hp q)
      by_cases hu : M57Bits.Tab.size (t.pivot p q) ≤ (Meter.all d).digits
      · rw [ite_eq_left hu]; exact ⟨k, hu⟩
      · rw [ite_eq_right hu]; exact k
  sub ht := size_filter ht
  row ht d' h := size_append ht (row_eq h (Nat.le_refl _)).1

/-! ## The look alone -/

/-- The round isn't begun. **0 says that the look refused it**: no length was found. -/
def shut : Guard ν where
  enter _ s := .error (.start 0, s)
  ratio _ _ s := .error (.zero, s)
  pivot _ _ _ s := .error (.zero, s)
  row _ := some 0

/-- **No check at a pivot at all.** A round with a larger fact is refused. This weakens the finder, not the contract. -/
def alone (m : Meter ν) (n : Nat) : Pick ν := fun facts => if small (room m.digits n) n facts then free m else shut

theorem alone_suits (m : Meter ν) {n : Nat} {dirs : List Direction} (hd : ∀ d ∈ dirs, weight d ≤ 2 ∧ ∀ cj ∈ d, cj.2 < n) (facts : List (Src × Row)) :
    Suits True n dirs (start n facts) (alone m n facts) (metered m) := by
  have h := mixed_suits m hd facts
  unfold alone
  unfold mixed at h
  split
  · next k =>
    rw [ite_eq_left k] at h
    obtain ⟨P, b, h0⟩ := h.fits
    refine ⟨P, { ratio := fun h q s => ?_, pivot := fun h p hp q nz s => ?_, sub := b.sub, row := fun h d hd => ?_ }, fun s => ?_⟩
    · exact (b.ratio h q s).elim (fun h => h.1.elim) .inr
    · exact (b.pivot h hp nz s).elim (fun h => h.1.elim) .inr
    · exact (b.row h d hd).elim (fun h => h.1.elim) .inr
    · exact (h0 s).elim (fun h => h.1.elim) .inr
  · exact ⟨fun _ => False, { ratio := fun h => h.elim, pivot := fun h => h.elim, sub := fun h => h, row := fun h => h.elim }, fun _ => .inl ⟨trivial, _, rfl⟩⟩

/-! ## Whole runs -/

section Runs

variable {n : Nat} {gs : List Con} {lim : Limits} {w : Notes ν μ} {s : ν} {e : μ}

/-- Step M92's finder that no table stopped is also the finder with the contract for tables. -/
theorem metered_kept (h : (M92Joint.find n gs lim w s e).untabled = true) :
    find n gs lim w (fun _ => stored (w.meter lim.caps.inner)) s e = M92Joint.find n gs lim w s e := by
  rw [← always_find] at h ⊢
  exact (find_below (fun dirs _ facts => metered_stored _ n dirs (start n facts)) h).symm

/-- **The other way with `2 * d + 1` bits.** -/
theorem stored_kept (h : (find n gs lim w (fun _ => stored (w.meter lim.caps.inner)) s e).untabled = true) :
    find n gs lim w (fun _ => stored (w.meter lim.caps.inner)) s e = find n gs lim w (fun _ => metered (w.meter { lim.caps.inner with table := 2 * lim.caps.table + 1 })) s e :=
  find_below (fun dirs _ facts => stored_wider _ n dirs (start n facts)) h

theorem alone_find (h : (find n gs lim w (alone (w.meter lim.caps.inner) n) s e).untabled = true) :
    find n gs lim w (alone (w.meter lim.caps.inner) n) s e = M92Joint.find n gs lim w s e :=
  (find_below (fun _ hd facts => alone_suits _ (direction_ok hd) facts) h).trans (always_find ..)

/-- **Every number of the tables' contract has at most `2 * d + 1` bits**, in each run, however it ends. The first refused step is among the notes. -/
theorem stored_covered (lim : Limits) : M76Loop.Covered (2 * lim.caps.table + 1) (M92Stages.tablesOf (find n gs lim M92Stages.every (fun _ => stored (M92Stages.every.meter lim.caps.inner)) [] [])) := by
  have keeps : ∀ facts : List (Src × Row), ∃ P, Keeps n (M76Loop.Covered (2 * lim.caps.table + 1)) P (stored (M92Stages.every.meter lim.caps.inner)) := fun _ => ⟨_, stored_keeps lim.caps.table n⟩
  have h1 := rounds_notes (E := firstHalf n gs lim.facts lim.early) (gs := gs) (c := lim.caps.inner) (w := M92Stages.every) keeps lim.rounds lim.pivots lim.divisors none
    ⟨{ st := M46Allow.initial gs }, [], []⟩ (fun _ h => nomatch h)
  unfold find
  dsimp only
  split
  · exact h1
  · exact rounds_notes (E := secondHalf n gs lim.toLimits lim.early) (gs := gs) (c := lim.caps.inner) (w := M92Stages.every) keeps _ _ _ _ _ h1

end Runs

/-! ## What a reply says -/

section Request

variable {Γ : Ctx} {a : Ty} {ρ : Env Γ} {e : Tm Γ a} {v : Val a}

/-- The finder on the guards of a request, for any value. -/
def seek (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) := run (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 lim

/-- The finder on the rows of one requested value. -/
def seekValue (lim : Limits) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) := run (valueSystem ρ e v).1 (valueSystem ρ e v).2 lim

/-- **An exclusion is one of the original term.** -/
theorem seek_excl {lim : Limits} (h : (seek lim ρ e).found.excludes = true) : Cleap.Bridge.AbsRules.Excl ρ e :=
  M92Joint.seek_excl (lim := lim) (by unfold M92Joint.seek; rw [← run_same]; exact h)

theorem seekValue_excl {lim : Limits} (h : (seekValue lim ρ e v).found.excludes = true) (hv : Total v) : ¬ Derives ρ e v :=
  M92Joint.seekValue_excl (lim := lim) (by unfold M92Joint.seekValue; rw [← run_same]; exact h) hv

/-- **A point is a result**, in the grammar of step M26. -/
theorem seek_result {lim : Limits} (hg : Cleap.Bridge.M26Answer.Evaluable ρ e = true) (h : (seek lim ρ e).found.solves = true) : ∃ v, Total v ∧ Derives ρ e v :=
  M92Joint.seek_result (lim := lim) hg (by unfold M92Joint.seek; rw [← run_same]; exact h)

end Request

end Cleap.Bridge.M113Look
