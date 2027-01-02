import Cleap.Bridge.M230Deep
import Cleap.Bridge.M230First

/-!
# Cleap.Bridge.M230Rounds: any number of rounds with numbers that stop growing (step M230, an experiment)

doc/TASK-LEAN-AFTER-1702.md M230; doc/reports/REPORT-M230.md. Step M223 follows `#logic_neg_find`'s search through any number of rounds, and its estimate of the numbers is multiplied by `n + 1` in each. Here the estimate stays the same from the second round on, and the facts are counted once.

* `sizeTwo`: **the numbers of the facts after `i` rounds**. Every bound is at most the first round's (step M230's `ray_or_under`), and a cut makes no number larger.
* `factsTwo`: **the facts after `i` rounds**, with each cut once (`M230Deep.owed_cut`).
* `Steady`: what is asked of a request and the limits, for `l` levels of bounds. It can be checked before the search, and has no run in it. `Steady.of_levels`: it holds wherever step M223's `Levels` does.
* `Steady.accepted`: **then the command's search says no, and the check of its evidence on the guards as written accepts.**
* `no_late`, `ray_level`: **no bound comes first in a later round**, as long as the facts have a solution in fractions.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M230Rounds

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M30Bound (State start lowest implied tryPoint)
open Cleap.Bridge.M46Allow (largest)
open Cleap.Bridge.M83Sums (firstHalf)
open Cleap.Bridge.M92Joint (Limits Inner Notes Kept)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Tables
open Cleap.Bridge.M97Rounds (size_iff)
open Cleap.Bridge.M113Look (small small_size small_facts InRound)
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M204Bound
open Cleap.Bridge.M213Fact
open Cleap.Bridge.M213Replay (Narrow closes_lines fact add_eq)
open Cleap.Bridge.M213Second hiding bounds_go cuts_go last_round
open Cleap.Bridge.M223Facts
open Cleap.Bridge.M223Steps (way way_mono)
open Cleap.Bridge.M223Rounds
open Cleap.Bridge.M230Deep
open Cleap.Bridge.M230First

variable {ν μ : Type} {n b : Nat} {gs : List Con} {rows : List Row} {facts : List (Src × Row)} {st st₀ : State}

/-! ## The estimates, from the request alone -/

/-- **The size of the numbers after `i` rounds**, as an exponent of 2 for the sum of a fact's numbers. It is the same after each round but the first. -/
def sizeTwo (n b : Nat) : Nat → Nat
  | 0 => b
  | _ + 1 => b * (n + 1) + 1

/-- The longest number of a table in the round after `i` rounds, in bits. -/
def longTwo (n b i : Nat) : Nat := 2 * (sizeTwo n b i * (n + 1)) + 1

/-- All cuts that can come from the guards, whatever the number of rounds. -/
def deeps (gs : List Con) : Nat := ((rowsOf gs).map fun r => deep (largest r)).sum

/-- **The facts after `i` rounds**: the guards, a bound for each unknown and round, and the cuts, each once. -/
def factsTwo (n : Nat) (gs : List Con) (allow i : Nat) : Nat := gs.length + i * n + min (cutsBy gs allow i) (deeps gs)

/-- **The steps** from there on: to the first corner and for each bound, and to the contradiction in the last round. -/
def stepsTwo (n : Nat) (gs : List Con) (allow : Nat) : (i l : Nat) → Nat
  | i, 0 => way n (factsTwo n gs allow i)
  | i, l + 1 => (n + 1) * way n (factsTwo n gs allow i) + stepsTwo n gs allow (i + 1) l

/-- **The room for the rounds from there on**, apart from the steps. -/
def RoomTwo (n b : Nat) (gs : List Con) (lim : Limits) : (i l : Nat) → Prop
  | i, 0 => longTwo n b i ≤ lim.caps.table ∧ longTwo n b i ≤ lim.caps.final
  | i, l + 1 => (longTwo n b i ≤ lim.caps.table ∧ longTwo n b i ≤ lim.caps.final) ∧ longTwo n b i ≤ lim.caps.rounds ∧ factsTwo n gs lim.divisors i + n ≤ lim.facts ∧ RoomTwo n b gs lim (i + 1) l

instance decideRoomTwo {lim : Limits} : ∀ i l, Decidable (RoomTwo n b gs lim i l)
  | _, 0 => inferInstanceAs (Decidable (_ ∧ _))
  | i, l + 1 => have := decideRoomTwo (lim := lim) (i + 1) l; inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ RoomTwo n b gs lim (i + 1) l))

theorem RoomTwo.ends {lim : Limits} : ∀ {i l : Nat}, RoomTwo n b gs lim i l → longTwo n b i ≤ lim.caps.table ∧ longTwo n b i ≤ lim.caps.final
  | _, 0, h => h
  | _, _ + 1, h => h.1

/-- **What `l` levels of bounds ask of a request and the limits**, one field for each. `b` is chosen freely: the numbers of each guard have a sum below `2 ^ b`. -/
structure Steady (n : Nat) (gs : List Con) (lim : Limits) (b l : Nat) : Prop where
  two : 2 ≤ b
  /-- Each row has a coefficient for each unknown, and small numbers. -/
  rows : ∀ g ∈ gs, g.cs.length = n ∧ M95Reach.total (g.cs, g.k) < 2 ^ b
  /-- **Rounds**: one for each level, and one for the contradiction. -/
  rounds : l + 1 ≤ lim.rounds
  steps : stepsTwo n gs lim.divisors 0 l ≤ lim.pivots
  /-- **Size and facts**, round by round. -/
  room : RoomTwo n b gs lim 0 l

instance {lim : Limits} {l : Nat} : Decidable (Steady n gs lim b l) :=
  decidable_of_iff (2 ≤ b ∧ (∀ g ∈ gs, g.cs.length = n ∧ M95Reach.total (g.cs, g.k) < 2 ^ b) ∧ l + 1 ≤ lim.rounds ∧ stepsTwo n gs lim.divisors 0 l ≤ lim.pivots ∧ RoomTwo n b gs lim 0 l)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-! ## Never less than step M223 -/

theorem size_le (hn : 1 ≤ n) : ∀ i, sizeTwo n b i ≤ sizeBy n b i
  | 0 => Nat.le_refl _
  | i + 1 => by
    have : ∀ i, b ≤ sizeBy n b i := fun i => by
      induction i with
      | zero => exact Nat.le_refl _
      | succ i ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) (Nat.le_add_right _ n))
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (this i)) hn

theorem long_le (hn : 1 ≤ n) (i : Nat) : longTwo n b i ≤ longBy n b i := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (size_le hn i))) 1

theorem factsTwo_le (allow i : Nat) : factsTwo n gs allow i ≤ factsBy n gs allow i := Nat.add_le_add_left (Nat.min_le_left ..) _

theorem stepsTwo_le (allow : Nat) : ∀ l i, stepsTwo n gs allow i l ≤ stepsBy n gs allow i l
  | 0, i => way_mono (factsTwo_le allow i)
  | l + 1, i => Nat.add_le_add (Nat.mul_le_mul_left _ (way_mono (factsTwo_le allow i))) (stepsTwo_le allow l (i + 1))

theorem room_of {lim : Limits} (hn : 1 ≤ n) : ∀ l i, Room n b gs lim i l → RoomTwo n b gs lim i l
  | 0, i, ⟨h1, h2⟩ => ⟨Nat.le_trans (long_le hn i) h1, Nat.le_trans (long_le hn i) h2⟩
  | l + 1, i, ⟨⟨h1, h2⟩, h3, h4, h5⟩ => ⟨⟨Nat.le_trans (long_le hn i) h1, Nat.le_trans (long_le hn i) h2⟩, Nat.le_trans (long_le hn i) h3,
      Nat.le_trans (Nat.add_le_add_right (factsTwo_le _ i) n) h4, room_of hn l (i + 1) h5⟩

/-- **Wherever step M223's theorem applies, this one does.** -/
theorem Steady.of_levels {lim : Limits} {l : Nat} (hn : 1 ≤ n) (L : Levels n gs lim b l) : Steady n gs lim b l :=
  ⟨L.two, L.rows, L.rounds, Nat.le_trans (stepsTwo_le ..) L.steps, room_of hn _ _ L.room⟩

/-! ## What holds of the facts in every round -/

/-- The total of `j ≤ q`. -/
theorem cap_total (n j q : Nat) : M95Reach.total (cap n j q) ≤ q + 1 := by
  have key : ∀ n j : Nat, ((AbsCases.unit n j 1).map Int.natAbs).sum ≤ 1 := by
    intro n
    have zeros : ∀ n : Nat, ((List.replicate n (0 : Int)).map Int.natAbs).sum = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, List.map_cons, List.sum_cons, ih]; rfl
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro j
      cases j with
      | zero => show (1 : Int).natAbs + ((List.replicate n (0 : Int)).map Int.natAbs).sum ≤ 1; rw [zeros]; exact Nat.le_refl _
      | succ j => show (0 : Int).natAbs + ((AbsCases.unit n j 1).map Int.natAbs).sum ≤ 1; have := ih j; omega
  have := key n j
  show (-(q : Int)).natAbs + ((AbsCases.unit n j 1).map Int.natAbs).sum ≤ _
  omega

theorem cap_largest (n j q : Nat) : largest (cap n j q) ≤ 1 := largest_le fun c hc => by
  have : ∀ n j : Nat, ∀ c ∈ AbsCases.unit n j 1, c.natAbs ≤ 1 := by
    intro n
    induction n with
    | zero => exact fun _ _ h => nomatch h
    | succ n ih =>
      intro j c h
      cases j with
      | zero => cases h with
        | head => exact Nat.le_refl _
        | tail _ h => rw [List.eq_of_mem_replicate h]; exact Nat.zero_le _
      | succ j => cases h with
        | head => exact Nat.zero_le _
        | tail _ h => exact ih j c h
  exact this n j c hc

/-- A division makes the total of a row no larger. -/
theorem divide_total (d : Nat) (r : Row) : M95Reach.total (divide d r) ≤ M95Reach.total r := by
  have key : ∀ xs : List Int, ((xs.map (· / (d : Int))).map Int.natAbs).sum ≤ (xs.map Int.natAbs).sum := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact Nat.add_le_add (Int.natAbs_ediv_le_natAbs ..) ih
  exact Nat.add_le_add (divide_le d r 0) (key r.1)

/-- **What stays true of the facts while a request is searched.** `T` is the room for the total of a row and `C` the number of facts that there can be, now or later, without new bounds. -/
structure Calm (rows : List Row) (T C : Nat) (facts : List (Src × Row)) : Prop where
  low : ∀ f ∈ facts, M95Reach.total f.2 ≤ T
  paid : facts.length + owed (facts.map (·.2)) ≤ C
  follows : Follows rows facts
  has : ∀ r ∈ rows, r ∈ facts.map (·.2)

/-- What `State.add` does: nothing to the facts, or one fact that none of them implies. -/
theorem add_cases (limit : Nat) (st : State) (parts : List (Int × Src)) (d : Row → Nat) :
    (st.add n gs limit parts d).facts = st.facts ∨ ∃ ls x, fact n gs st.lines parts d = some (ls, x) ∧ (st.facts.map (·.2)).any (implied x.2) = false ∧ (st.add n gs limit parts d).facts = st.facts ++ [x] := by
  rw [add_eq]
  split
  · exact .inl rfl
  · next ls s r e =>
    split
    · exact .inl rfl
    · next no =>
      split
      · exact .inl rfl
      · exact .inr ⟨ls, (s, r), e, by rw [List.any_map]; exact Bool.eq_false_iff.mpr no, rfl⟩

theorem Calm.bound {T C : Nat} (c : Calm rows T C facts) {x : Src × Row} {j q : Nat} (e : x.2 = cap n j q) (hq : q + 1 ≤ T) (ray : ∀ Y : Nat → Int, (∀ k, 0 ≤ Y k) → (∀ r ∈ rows, side Y 0 r ≤ 0) → side Y 0 x.2 ≤ 0) :
    Calm rows T (C + 1) (facts ++ [x]) where
  low f hf := (List.mem_append.mp hf).elim (c.low f) fun h => by rw [List.mem_singleton.mp h, e]; exact Nat.le_trans (cap_total ..) hq
  paid := by
    rw [List.length_append, List.map_append]
    have := owed_light (facts.map (·.2)) (x := x.2) (e ▸ cap_largest n j q)
    have := c.paid
    show facts.length + 1 + owed (_ ++ [x.2]) ≤ _
    omega
  follows Y hY h f hf := (List.mem_append.mp hf).elim (c.follows Y hY h f) fun h' => by rw [List.mem_singleton.mp h']; exact ray Y hY h
  has r hr := by rw [List.map_append]; exact List.mem_append_left _ (c.has r hr)

theorem Calm.cut {T C : Nat} (c : Calm rows T C facts) {f x : Src × Row} (hf : f ∈ facts) {d : Nat} (h1 : 1 < d) (h2 : d ≤ largest f.2) (e : x.2 = divide d f.2)
    (new : (facts.map (·.2)).any (implied x.2) = false) : Calm rows T C (facts ++ [x]) where
  low g hg := (List.mem_append.mp hg).elim (c.low g) fun h => by rw [List.mem_singleton.mp h, e]; exact Nat.le_trans (divide_total ..) (c.low f hf)
  paid := by
    rw [List.length_append, List.map_append]
    have := owed_cut (List.mem_map_of_mem (f := (·.2)) hf) h1 h2 (e ▸ new)
    have := c.paid
    show facts.length + 1 + owed (_ ++ [x.2]) ≤ _
    rw [e]; omega
  follows Y hY h g hg := (List.mem_append.mp hg).elim (c.follows Y hY h g) fun h' => by rw [List.mem_singleton.mp h', e]; exact side_divide hY d (c.follows Y hY h f hf)
  has r hr := by rw [List.map_append]; exact List.mem_append_left _ (c.has r hr)

theorem Calm.under {T C : Nat} (c : Calm rows T C facts) {j q : Nat} (H : Under rows j q) : Under (facts.map (·.2)) j q := fun Y h hh hY hold => H Y h hh hY fun r hr => hold r (c.has r hr)

/-- **Each unknown has a ray of the guards, or a bound of theirs up to `M`.** -/
def Settled (n M : Nat) (rows : List Row) : Prop := ∀ j < n, Ray rows j ∨ ∃ q, q ≤ M ∧ Under rows j q

/-- **A direction can't make a bounded unknown grow**, as long as there is a solution in fractions. -/
theorem ray_free (free : ¬ Against rows) {j B : Nat} (ray : Ray rows j) : ¬ Under rows j B := fun H => free fun Y h hh hY hold => by
  obtain ⟨Z, z1, z2, z3⟩ := ray
  have add : ∀ (T : Int) (r : Row), side (fun k => Y k + T * Z k) h r = side Y h r + T * side Z 0 r := fun T r => by
    have key : ∀ (xs : List Int) (A B C : Nat → M87Exact.Vec), (∀ c, C c 0 = A c 0 + T * B c 0) → M87Exact.view C xs 0 = M87Exact.view A xs 0 + T * M87Exact.view B xs 0 := by
      intro xs
      induction xs with
      | nil => intro A B C _; show (0 : Int) = 0 + T * 0; omega
      | cons x xs ih =>
        intro A B C e
        show x * C 0 0 + M87Exact.view _ xs 0 = x * A 0 0 + M87Exact.view _ xs 0 + T * (x * B 0 0 + M87Exact.view _ xs 0)
        rw [ih _ _ _ fun c => e (c + 1), e 0, Int.mul_add, Int.mul_add, Int.mul_left_comm x T]; omega
    rw [side_far Z]
    show r.2 * h + _ = r.2 * h + _ + _
    rw [key r.1 (fun i => place Y h (i + 1)) (fun i => place Z 0 (i + 1)) _ fun _ => rfl]; omega
  have pos : (0 : Int) ≤ (B + 1 : Int) * h := Int.mul_nonneg (by omega) (Int.le_of_lt hh)
  have h1 := H (fun k => Y k + (B + 1 : Int) * h * Z k) h hh (fun k => Int.add_nonneg (hY k) (Int.mul_nonneg pos (z1 k))) fun r hr => by
    have h2 := Int.mul_nonneg pos (Int.neg_nonneg_of_nonpos (z3 r hr))
    rw [Int.mul_neg] at h2
    have h3 := hold _ hr
    rw [add]; omega
  have h2 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ Z j by omega) pos
  have := hY j
  omega

/-- **No bound comes first in a later round**: if the guards leave an unknown free, then so do all facts that the search makes of them, as long as these have a solution in fractions. -/
theorem no_late {T C : Nat} (c : Calm rows T C facts) (free : ¬ Against (facts.map (·.2))) {j : Nat} (ray : Ray rows j) (B : Nat) : ¬ Under (facts.map (·.2)) j B := by
  obtain ⟨Z, z1, z2, z3⟩ := ray
  exact ray_free free ⟨Z, z1, z2, fun r hr => by obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr; exact c.follows Z z1 z3 f hf⟩

/-- **Nor in a later level**: a level of bounds keeps every ray of the rows, as long as these have a solution in fractions. -/
theorem ray_level (free : ¬ Against rows) {caps : List (Nat × Nat)} (h : ∀ p ∈ caps, p.1 < n ∧ Under rows p.1 p.2) {j : Nat} (ray : Ray rows j) : Ray (rows ++ capRows n caps) j := by
  obtain ⟨Z, z1, z2, z3⟩ := ray
  refine ⟨Z, z1, z2, fun r hr => (List.mem_append.mp hr).elim (z3 r) fun hr => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  rw [side_cap (h p hp).1, Int.mul_zero, Int.sub_zero]
  -- A bounded unknown doesn't grow in this direction.
  exact Int.not_lt.mp fun grow => ray_free free ⟨Z, z1, grow, z3⟩ (h p hp).2

theorem Calm.mono {T C C' : Nat} (c : Calm rows T C facts) (h : C ≤ C') : Calm rows T C' facts := ⟨c.low, Nat.le_trans c.paid h, c.follows, c.has⟩

/-- **Small numbers for the next round**, from the totals. -/
theorem small_of {s : Nat} (hs : 2 ≤ s) (told : Told n gs st) (h : ∀ f ∈ st.facts, M95Reach.total f.2 < 2 ^ s) : small s n st.facts = true := by
  unfold small
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true hs, List.all_eq_true.mpr fun f hf => Bool.and_eq_true_iff.mpr ⟨?_, (M113Look.spend_ok ..).mpr ⟨congrArg (· + 1) (told.even.facts f hf), ?_⟩⟩⟩
  · unfold M113Look.honest
    split
    · next j e =>
      by_cases hj : n ≤ j
      · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true hj))
      · have := told.facts f hf
        rw [e, say_unknown (Nat.not_le.mp hj)] at this
        exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true (Except.ok.inj this).symm))
    · rfl
  · have := h f hf
    show M95Reach.total f.2 ≤ _
    omega

/-! ## Through a round -/

section Round

variable {limit : Nat} {early : M63Joined.Early} {c : Inner} {w : Notes ν μ} {T C M : Nat}

/-- **The bounds of a round keep the facts calm**, with one fact more for each. -/
theorem bounds_calm (no : ∀ y, tryPoint n gs y = none) (settled : Settled n M rows) (hM : M + 1 ≤ T) {C₀ : Nat} (c₀ : Calm rows T C₀ st₀.facts) (told₀ : Told n gs st₀) :
    ∀ (js : List Nat) {C fuel fuel' : Nat} {t : M30Bound.Tab} {a a' : Kept State ν μ}, (∀ j ∈ js, j < n) → Stand n gs st₀ t → Told n gs a.held.st → Longer st₀ a.held.st → Calm rows T C a.held.st.facts →
      M92Joint.bounds (firstHalf n gs limit early) n gs c w js fuel t a = (none, fuel', a') → Calm rows T (C + js.length) a'.held.st.facts
  | [], _, _, _, _, _, _, _, _, _, _, calm, e => by cases e; exact calm
  | j :: js, C, fuel, fuel', t, a, a', hj, S, told, long, calm, e => by
    have jn := hj j (.head _)
    have S' := S.bound j fuel
    have shape := ends_shape j fuel (Prod.eta (t.bound j fuel)).symm
    unfold M92Joint.bounds at e
    dsimp only at e
    split at e
    · cases e
    · cases e
    · next u left s' h =>
      rw [M92Joint.bound_ok (g := (w.meter c).toGauge) h] at S'
      obtain ⟨b, e1, e2⟩ := visit_none (w := w) no u { a with tables := s' }
      rw [e1] at e
      have := bounds_calm no settled hM c₀ told₀ js (fun j h => hj j (.tail _ h)) S' (e2 ▸ told) (e2 ▸ long) (e2 ▸ calm) e
      exact this.mono (by rw [List.length_cons]; omega)
    · next u q left s' h =>
      rw [M92Joint.bound_ok (g := (w.meter c).toGauge) h] at S' shape
      obtain ⟨S', hq, ho⟩ := S'
      have none_ : u.enters q (· < 0) = none := by
        have h := shape.1; unfold grows at h; rw [shape.2] at h; exact h
      generalize ea : Kept.add (firstHalf n gs limit early) n gs c w _ (.bound j) (lowest (u.parts q)) _ = a₁ at e
      have one : Told n gs a₁.held.st ∧ Longer st₀ a₁.held.st ∧ Calm rows T (C + 1) a₁.held.st.facts := by
        rw [← ea, kept_add]
        split
        · obtain ⟨t1, t2, t3⟩ := add_facts told limit (lowest (u.parts q)) fun row => (row.1.getD j 0).toNat
          refine ⟨t1, long.trans t2, ?_⟩
          show Calm rows T (C + 1) (a.held.st.add n gs limit (lowest (u.parts q)) fun row => (row.1.getD j 0).toNat).facts
          rcases add_cases (n := n) (gs := gs) limit a.held.st (lowest (u.parts q)) fun row => (row.1.getD j 0).toNat with e3 | ⟨ls, x, e3, -, e4⟩
          · rw [e3]; exact calm.mono (Nat.le_succ _)
          · obtain ⟨B, h1, h2⟩ := bound_exact told long S' jn hq ho none_ e3
            have ray : ∀ Y : Nat → Int, (∀ k, 0 ≤ Y k) → (∀ r ∈ rows, side Y 0 r ≤ 0) → side Y 0 x.2 ≤ 0 := fun Y hY hr => by
              rcases t3 x (by rw [e4]; exact List.mem_append_right _ (.head _)) with old | made
              · exact calm.follows Y hY hr x old
              · refine made_ray hY told (fun p hp r e => name_ray hY told₀ long (c₀.follows Y hY hr) ?_ e) made
                obtain ⟨p', hp', e'⟩ := lowest_names _ p hp
                exact e' ▸ S'.fine.columns _ (List.of_mem_zip (List.mem_filter.mp hp').1).2
            have small_ : B ≤ M := by
              rcases settled j jn with ⟨Y, hY, grow, hr⟩ | ⟨B', h3, H⟩
              · exact absurd (h1 ▸ ray Y hY hr) (cap_ray jn grow B)
              · exact Nat.le_trans (h2 B' (c₀.under H)) h3
            rw [e4]; exact calm.bound h1 (by omega) ray
        · exact ⟨told, long, calm.mono (Nat.le_succ _)⟩
      obtain ⟨told₁, long₁, calm₁⟩ := one
      obtain ⟨b, e1, e2⟩ := visit_none (w := w) no u a₁
      rw [e1] at e
      have := bounds_calm no settled hM c₀ told₀ js (fun j h => hj j (.tail _ h)) S' (e2 ▸ told₁) (e2 ▸ long₁) (e2 ▸ calm₁) e
      exact this.mono (by rw [List.length_cons]; omega)

/-- **The cuts of a round keep the facts calm**, and pay for themselves. -/
theorem cuts_calm {stop : Kept State ν μ → Bool} (a : Kept State ν μ) (allow : Nat) (g : Grew n gs c.rounds M st₀ a.held.st) (hM : ∀ f ∈ st₀.facts, M97Facts.Below M f.2) (calm : Calm rows T C a.held.st.facts) :
    Calm rows T C (M63Joined.walk stop (Kept.cut (firstHalf n gs limit early) n gs c w) st₀.facts allow a).1.held.st.facts := by
  obtain ⟨_, ⟨_, h⟩, _⟩ := walk_count (stop := stop) (f := Kept.cut (firstHalf n gs limit early) n gs c w) (R := fun _ x => Grew n gs c.rounds M st₀ x.held.st ∧ Calm rows T C x.held.st.facts) st₀.facts allow 0 a
    (fun f hf k d x h1 h2 ⟨a1, a2⟩ => by
      refine ⟨(a1.cut (limit := limit) (early := early) (w := w) hM hf h1 h2).1, ?_⟩
      unfold Kept.cut
      rw [kept_add]
      split
      · have old := a1.grown.keeps f hf
        rcases add_cases (n := n) (gs := gs) limit x.held.st (M46Allow.cut f.1 f.2 d).1 fun _ => (M46Allow.cut f.1 f.2 d).2 with e | ⟨ls, y, e, new, e'⟩
        · rw [e]; exact a2
        · obtain ⟨_, _, e2, -⟩ := M175Cut.cut_proposed (gs := gs) h1 (a1.grown.told.facts f old) (a1.grown.told.even.facts f old)
          rw [fact_propose] at e
          cases e.symm.trans e2
          rw [e']; exact a2.cut old h1 h2 rfl new
      · exact a2)
    ⟨g, calm⟩
  exact h

/-! ## The invariant -/

/-- **What holds after `i` rounds**, `k` of whose cuts were tried and `allow` are left. Step M223's `Reached`, with facts that are calm. -/
structure Reached (n b : Nat) (gs : List Con) (lim : Limits) (i k allow : Nat) (st : State) : Prop where
  told : Told n gs st
  narrow : Narrow lim.caps.rounds n gs st.lines
  small : small (sizeTwo n b i) n st.facts = true
  count : st.facts.length ≤ gs.length + i * n + k
  /-- The divisors that the next round tries. -/
  weight : weight st ≤ divisorsOf (rowsOf gs) + k * half (top gs)
  high : ∀ f ∈ st.facts, largest f.2 ≤ top gs
  cuts : k ≤ cutsBy gs lim.divisors i
  left : k + allow ≤ lim.divisors
  calm : Calm (rowsOf gs) (2 ^ (b * (n + 1))) (gs.length + i * n + deeps gs) st.facts

theorem Reached.facts_le {lim : Limits} {i k allow : Nat} {st : State} (R : Reached n b gs lim i k allow st) : st.facts.length ≤ factsTwo n gs lim.divisors i := by
  have h1 := R.count; have h2 := R.cuts; have h3 := R.calm.paid
  have : st.facts.length - (gs.length + i * n) ≤ min (cutsBy gs lim.divisors i) (deeps gs) := Nat.le_min.mpr ⟨by omega, by omega⟩
  show _ ≤ gs.length + i * n + _
  omega

theorem Reached.zero {lim : Limits} (hb : 2 ≤ b) (rows : ∀ g ∈ gs, g.cs.length = n ∧ M95Reach.total (g.cs, g.k) < 2 ^ b) : Reached n b gs lim 0 0 lim.divisors (M46Allow.initial gs) := by
  have h := M223Rounds.Reached.zero (n := n) (gs := gs) (lim := lim) hb rows
  refine ⟨h.told, h.narrow, h.small, h.count, h.weight, h.high, h.cuts, h.left, fun f hf => ?_, ?_, fun Y _ hr f hf => ?_, fun r hr => by rw [M196Round.initial_rows]; exact hr⟩
  · have hf : f.2 ∈ rowsOf gs := M196Round.initial_rows gs ▸ List.mem_map_of_mem hf
    obtain ⟨g, hg, e⟩ := List.mem_map.mp hf
    rw [← e]
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le (rows g hg).2 (Nat.pow_le_pow_right Nat.two_pos (Nat.le_mul_of_pos_right b (Nat.succ_pos n))))
  · rw [M196Round.initial_rows, M196Round.initial_length, Nat.zero_mul]
    exact Nat.add_le_add_left (owed_le _) _
  · exact hr _ (M196Round.initial_rows gs ▸ List.mem_map_of_mem hf)

variable {lim : Limits} {i k allow : Nat}

/-- **One round keeps it.** From a corner, the round goes through its bounds and cuts, and its new state has a fact for each bound. It is the last one only if nothing is new. -/
theorem round_go {a : Kept State ν μ} (hb : 2 ≤ b) (R : Reached n b gs lim i k allow a.held.st) (settled : Settled n (2 ^ (b * (n + 1)) - 1) (rowsOf gs)) (no : ∀ y, tryPoint n gs y = none)
    (free : ¬ Against (a.held.st.facts.map (·.2))) (hT : longTwo n b i ≤ lim.caps.table) (hR : longTwo n b i ≤ lim.caps.rounds) (hF : factsTwo n gs lim.divisors i + n ≤ lim.facts) {fuel : Nat}
    (steps : (n + 1) * way n (factsTwo n gs lim.divisors i) ≤ fuel) (m : Nat) (left : Option M63Joined.Left) :
    ∃ (x : Kept State ν μ) (fuel' k' allow' : Nat) (left' : Option M63Joined.Left) (fin : M92Joint.End n gs State ν μ), Reached n b gs lim (i + 1) k' allow' x.held.st ∧
      fuel ≤ fuel' + (n + 1) * way n (factsTwo n gs lim.divisors i) ∧ (∃ xs, x.held.st.facts = a.held.st.facts ++ xs) ∧
      (∀ j < n, ∀ B, Under (a.held.st.facts.map (·.2)) j B → Capped n j B x.held.st) ∧
      M92Joint.rounds (firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w (m + 1) fuel allow left a =
        if x.held.st.facts.length = a.held.st.facts.length then fin else M92Joint.rounds (firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w m fuel' allow' left' x := by
  have hs := (small_facts R.small).1
  have less := way_mono (n := n) R.facts_le
  have split_ : (n + 1) * way n (factsTwo n gs lim.divisors i) = way n (factsTwo n gs lim.divisors i) + n * way n (factsTwo n gs lim.divisors i) := by rw [Nat.succ_mul, Nat.add_comm]
  have all := Nat.mul_le_mul_left n less
  have pos := Nat.two_pow_pos (b * (n + 1))
  -- To the corner.
  rcases M223Steps.settle_decides R.told (Nat.le_refl (way n a.held.st.facts.length)) with ⟨_, _, _, -, against⟩ | ⟨u, j₀, h₀, -⟩
  · exact absurd against free
  obtain ⟨extra, hx⟩ : ∃ extra, fuel = way n a.held.st.facts.length + extra := ⟨fuel - way n a.held.st.facts.length, by omega⟩
  have h₁ := M70Probe.settle_more extra h₀ nofun
  rw [← hx] at h₁
  have S : Stand n gs a.held.st u := .settle R.told h₁
  obtain ⟨s', e₁⟩ := M196Round.solve_free (g := w.meter lim.caps.inner) R.small hT fuel a.tables
  obtain ⟨a₁, e₂, e₂'⟩ := visit_none (w := w) no u { a with tables := s' }
  have e₂' : a₁.held = a.held := e₂'
  have room : a₁.held.st.facts.length + (List.range n).length ≤ lim.facts := by rw [e₂', List.length_range]; have := R.facts_le; omega
  -- The bounds.
  obtain ⟨fuel₂, a₂, e₃, f₃, g₂, len₂, -, capped⟩ := M213Second.bounds_go (limit := lim.facts) (early := lim.early) (c := lim.caps.inner) (w := w) R.told R.small hT hR no (List.range n) (j₀ + extra) a₁
    (fun _ h => List.mem_range.mp h) S (inRound_settle h₁) (by rw [e₂']; exact ⟨.refl R.told, R.narrow, [], (List.append_nil _).symm⟩) room
    (by rw [List.length_range]; show n * way n a.held.st.facts.length ≤ _; omega)
  obtain ⟨xs, more, light⟩ := bounds_light no (List.range n) (fun _ h => List.mem_range.mp h) S (by rw [e₂']; exact R.told) (by rw [e₂']; exact .refl _) e₃
  have calm₂ := bounds_calm no settled (by omega) R.calm R.told (List.range n) (fun _ h => List.mem_range.mp h) S (by rw [e₂']; exact R.told) (by rw [e₂']; exact .refl _) (by rw [e₂']; exact R.calm) e₃
  have f₃ : j₀ + extra ≤ fuel₂ + n * way n a.held.st.facts.length := by rw [List.length_range] at f₃; exact f₃
  rw [List.length_range, e₂'] at len₂
  rw [e₂'] at more
  rw [List.length_range] at calm₂
  have below : ∀ f ∈ a.held.st.facts, M97Facts.Below (2 ^ (sizeTwo n b i * (n + 1)) - 1) f.2 :=
    (M97Rounds.start_below (by have := Nat.pow_le_pow_right Nat.two_pos (show 1 ≤ sizeTwo n b i * (n + 1) from Nat.mul_pos (by omega) (Nat.succ_pos n)); omega)).mp
      (size_iff.mp (small_size R.small ⟨0, .refl⟩))
  have high₂ : ∀ f ∈ a₂.held.st.facts, largest f.2 ≤ top gs := fun f hf => by
    rw [more] at hf
    exact (List.mem_append.mp hf).elim (R.high f) fun hf => Nat.le_trans (light f hf) (top_pos gs)
  have weight₂ := weight_add (g := 0) more fun x hx => Nat.sub_le_sub_right (light x hx) 1
  -- The cuts.
  obtain ⟨c, c1, c2, g₃, len₃, keep₃, w₃, high₃⟩ := M223Facts.cuts_go (limit := lim.facts) (early := lim.early) (c := lim.caps.inner) (w := w)
    (stop := fun a => (firstHalf n gs lim.facts lim.early).idle a.held.st) (top_pos gs) a₂ allow g₂ below high₂
  have calm₃ := cuts_calm (limit := lim.facts) (early := lim.early) (c := lim.caps.inner) (w := w) (stop := fun a => (firstHalf n gs lim.facts lim.early).idle a.held.st) a₂ allow g₂ below calm₂
  generalize hr : M92Joint.rounds (firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w m = rest
  unfold M92Joint.rounds
  rw [hr]
  rw [show (w.meter lim.caps.inner).solve fuel (start n ((firstHalf n gs lim.facts lim.early).facts a.held.st)) a.tables = _ from e₁, h₁]
  dsimp only
  rw [e₂]
  dsimp only
  rw [e₃]
  dsimp only
  rw [show (firstHalf n gs lim.facts lim.early).dirs = [] from rfl]
  unfold M92Joint.sums
  dsimp only
  rw [show (firstHalf n gs lim.facts lim.early).facts a.held.st = a.held.st.facts from rfl]
  generalize M63Joined.walk _ (Kept.cut (firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w) a.held.st.facts allow a₂ = x at c1 g₃ len₃ keep₃ w₃ high₃ calm₃ ⊢
  refine ⟨x.1, fuel₂, k + c, x.2.1, left <|> x.2.2,
    ⟨.met (((firstHalf n gs lim.facts lim.early).quiet x.1.held.st).elim .archive fun s => .reply (.stopped s)), m + 1, fuel₂, x.2.1, left <|> x.2.2, a, x.1⟩,
    ⟨g₃.grown.told, g₃.narrow, ?_, ?_, ?_, high₃, ?_, ?_, calm₃.mono (by rw [Nat.succ_mul]; omega)⟩, by omega, g₃.more, fun j hj B H => ?_, ?_⟩
  · refine small_of (by have : b ≤ b * (n + 1) := Nat.le_mul_of_pos_right b (Nat.succ_pos n); show 2 ≤ b * (n + 1) + 1; omega) g₃.grown.told fun f hf => ?_
    have := calm₃.low f hf
    show _ < 2 ^ (b * (n + 1) + 1)
    rw [Nat.pow_succ]; omega
  · have := R.count; rw [Nat.succ_mul]; omega
  · have := R.weight; rw [Nat.add_mul]; omega
  · have h1 := R.cuts
    have h2 := R.weight
    have h3 := Nat.mul_le_mul_right (half (top gs)) h1
    have h4 := R.left
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  · have := R.left; omega
  · obtain ⟨f, hf, i⟩ := capped j (List.mem_range.mpr hj) B H
    exact ⟨f, keep₃ f hf, i⟩
  · by_cases same : x.1.held.st.facts.length = a.held.st.facts.length
    · rw [ite_eq_left same]
      exact ite_eq_left (c := (firstHalf n gs lim.facts lim.early).same x.1.held.st a.held.st = true) (decide_eq_true same)
    · rw [ite_eq_right same]
      exact ite_eq_right (c := (firstHalf n gs lim.facts lim.early).same x.1.held.st a.held.st = true) fun h => same (of_decide_eq_true h)

/-- **A round whose facts no fractions satisfy ends with evidence.** -/
theorem last_round {a : Kept State ν μ} (R : Reached n b gs lim i k allow a.held.st) (against : Against (a.held.st.facts.map (·.2))) (hT : longTwo n b i ≤ lim.caps.table) (hF : longTwo n b i ≤ lim.caps.final)
    {fuel : Nat} (steps : way n (factsTwo n gs lim.divisors i) ≤ fuel) (m : Nat) (left : Option M63Joined.Left) :
    ∃ D h, (M92Joint.rounds (firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w (m + 1) fuel allow left a).told (firstHalf n gs lim.facts lim.early) lim.caps =
      .closed (.said (.replied (.excluded (n := n) (gs := gs) D h))) := by
  obtain ⟨s', e⟩ := M196Round.solve_free (g := w.meter lim.caps.inner) R.small hT fuel a.tables
  rcases M223Steps.settle_decides R.told (Nat.le_trans (way_mono R.facts_le) steps) with ⟨u, r, j, h, -⟩ | ⟨u, j, h, no⟩
  · obtain ⟨row, sum, never⟩ := M187Enough.clash_sum R.told h
    obtain ⟨⟨r', hr, wide⟩, f⟩ : (InRound n a.held.st.facts u ∧ r ∈ u.eqns ∧ u.columns.length = n) ∧ M187Enough.Fine (M187Enough.all n a.held.st) u := by
      obtain ⟨⟨h1, h2, h3⟩, hr, -, -⟩ := M162Clash.settle_clash (P := fun t => InRound n a.held.st.facts t ∧ M187Enough.Fine (M187Enough.all n a.held.st) t ∧ t.columns.length = n)
        (fun t p q ⟨⟨k, h1⟩, h2, h3⟩ hp nz => ⟨⟨k + 1, h1.pivot hp nz⟩, fine_pivot h2 hp nz, List.length_set.trans h3⟩) fuel
        ⟨⟨0, .refl⟩, M187Enough.start_fine R.told, by show ((List.range n).map Src.unknown).length = n; rw [List.length_map, List.length_range]⟩ h
      exact ⟨⟨h1, hr, h3⟩, h2⟩
    have need := (need_parts R.told R.small (.refl _) f wide r' hr).2
    obtain ⟨D, h', done⟩ := closes_lines (c := lim.caps.rounds) (f := lim.caps.final) R.narrow sum never (Nat.le_trans need hF)
    refine ⟨D, h', ?_⟩
    unfold M92Joint.rounds
    rw [show (w.meter lim.caps.inner).solve fuel (start n ((firstHalf n gs lim.facts lim.early).facts a.held.st)) a.tables = _ from e, h]
    exact congrArg M92Joint.Told.closed done
  · exact absurd against no

/-- **From the state after `i` rounds the search finds what the levels have**, by induction on the levels that are left. -/
theorem levels_go (hb : 2 ≤ b) (settled : Settled n (2 ^ (b * (n + 1)) - 1) (rowsOf gs)) : ∀ (levels : List (List (Nat × Nat))) {i k allow fuel m : Nat} {rows : List Row} {a : Kept State ν μ}
    (left : Option M63Joined.Left), Reached n b gs lim i k allow a.held.st →
    (∀ y, tryPoint n gs y = none) → Chain n rows levels → Covers a.held.st.facts rows → RoomTwo n b gs lim i levels.length → stepsTwo n gs lim.divisors i levels.length ≤ fuel → levels.length + 1 ≤ m →
    ∃ D h, (M92Joint.rounds (firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w m fuel allow left a).told (firstHalf n gs lim.facts lim.early) lim.caps =
      .closed (.said (.replied (.excluded (n := n) (gs := gs) D h)))
  | [], i, k, allow, fuel, m, _, a, left, R, _, c, C, room, steps, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact last_round R (C.against c) room.1 room.2 steps m left
  | caps :: levels, i, k, allow, fuel, m, _, a, left, R, no, c, C, room, steps, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨⟨hT, hL⟩, hR, hF, room⟩ := room
    have steps : (n + 1) * way n (factsTwo n gs lim.divisors i) + stepsTwo n gs lim.divisors (i + 1) levels.length ≤ fuel := steps
    have one : way n (factsTwo n gs lim.divisors i) ≤ (n + 1) * way n (factsTwo n gs lim.divisors i) := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [List.length_cons] at hm
    -- It may end at once, whatever the levels say.
    rcases M223Steps.settle_decides R.told (Nat.le_refl (way n a.held.st.facts.length)) with ⟨_, _, _, -, against⟩ | ⟨_, _, -, free⟩
    · exact last_round R against hT hL (by omega) m left
    obtain ⟨x, fuel', k', allow', left', fin, R', f', ⟨xs, more⟩, capped, e⟩ := round_go (w := w) (fuel := fuel) hb R settled no free hT hR hF (by omega) m left
    have wide := R'.told.even.facts
    have C' : Covers x.held.st.facts _ := (show Covers x.held.st.facts _ from fun r hr => let ⟨f, hf, h⟩ := C r hr; ⟨f, by rw [more]; exact List.mem_append_left _ hf, h⟩).level wide
      fun p hp => capped p.1 (c.1 p hp).1 p.2 (C.under (c.1 p hp).2)
    rw [e]
    by_cases same : x.held.st.facts.length = a.held.st.facts.length
    · -- Nothing is new: then these facts have all levels, and the round would have ended at its start.
      have : xs = [] := List.length_eq_zero_iff.mp (by rw [more, List.length_append] at same; omega)
      rw [this, List.append_nil] at more
      exact absurd (Chain.closed (R.told.even.facts) (fun j hj B H => by obtain ⟨f, hf, i⟩ := capped j hj B H; exact ⟨f, more ▸ hf, i⟩) (caps :: levels) c C) free
    · rw [ite_eq_right same]
      exact levels_go hb settled levels left' R' no c.2 C' room (by omega) (by omega)

end Round

/-! ## The command -/

/-- **The first half of the search says no.** -/
theorem Steady.first {lim : Limits} {levels : List (List (Nat × Nat))} (L : Steady n gs lim b levels.length) (c : Chain n (rowsOf gs) levels) (w : Notes ν μ) (s : ν) (e : μ) :
    ∃ D h, (M92Joint.firstPart n gs lim w s e).told = .closed (.said (.replied (.excluded D h))) := by
  have R : Reached n b gs lim 0 0 lim.divisors (M46Allow.initial gs) := .zero L.two L.rows
  have covers : Covers (M46Allow.initial gs).facts (rowsOf gs) := fun r hr => by
    rw [← M196Round.initial_rows gs] at hr; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr; exact ⟨f, hf, rfl, M80Search.implied_self _⟩
  have rounds := L.rounds
  rcases M223Steps.settle_decides R.told (Nat.le_refl (way n (M46Allow.initial gs).facts.length)) with ⟨_, _, _, -, against⟩ | ⟨_, _, -, free⟩
  · -- The guards themselves have no solution in fractions.
    obtain ⟨m, hm⟩ : ∃ m, lim.rounds = m + 1 := ⟨lim.rounds - 1, by omega⟩
    have steps : way n (factsTwo n gs lim.divisors 0) ≤ lim.pivots := Nat.le_trans (by
      cases levels with
      | nil => exact Nat.le_refl _
      | cons _ l => exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)) (Nat.le_add_right _ (stepsTwo n gs lim.divisors 1 l.length))) L.steps
    have := last_round (w := w) (a := ⟨{ st := M46Allow.initial gs }, s, e⟩) R against L.room.ends.1 L.room.ends.2 steps m none
    unfold M92Joint.firstPart
    rw [hm]; exact this
  · have settled : Settled n (2 ^ (b * (n + 1)) - 1) (rowsOf gs) := fun j hj => by
      have := ray_or_under R.told R.small free hj
      rwa [M196Round.initial_rows] at this
    exact levels_go (a := ⟨{ st := M46Allow.initial gs }, s, e⟩) L.two settled levels none R (c.none fun g hg => (L.rows g hg).1) c covers L.room L.steps L.rounds

/-- **`#logic_neg_find`'s search says no**, and its evidence is accepted, wherever the divided guards have a contradiction after some levels of bounds and there is room for as many rounds and one. -/
theorem Steady.accepted {lim : Limits} {levels : List (List (Nat × Nat))} (L : Steady n (gs.map M174Divide.tight) lim b levels.length) (c : Chain n (rowsOf (gs.map M174Divide.tight)) levels) :
    ∃ D, (M182Retry.look n gs lim ()).1 = .no D ∧ M23Round.check n gs D = none := accepted_of_first (L.first c Notes.none () ())

end Cleap.Bridge.M230Rounds
