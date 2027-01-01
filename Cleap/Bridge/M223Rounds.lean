import Cleap.Bridge.M223Facts
import Cleap.Bridge.M223Steps

/-!
# Cleap.Bridge.M223Rounds: what any number of rounds with the bounds of the unknowns guarantees (step M223, an experiment)

doc/TASK-LEAN-AFTER-1635.md M223; doc/reports/REPORT-M223.md. Step M213 follows `#logic_neg_find`'s search into its second round. Here the same is said of the round after `i` rounds, for each `i`.

* `Chain`: **a contradiction after some levels of bounds.** A level has the largest values of some unknowns, rounded down, in what the levels before it leave. An unknown without a bound is simply not in it.
* `Reached i`: what holds after `i` rounds. `round_go`: **one more round keeps it**, gives each unknown with a bound its fact, and takes at most `(n + 1) · way` steps.
* `Chain.closed`: if a round adds nothing, the facts have all levels already.
* `Levels`: what is asked of a request and the limits, for `l` levels. It can be checked before the search, and has no run in it.
* `Levels.accepted`: **then the command's search says no, and the check of its evidence on the guards as written accepts.**
* `no_third`: with the command's limits, two or more unknowns and three or more levels, `Levels` never holds: the numbers of the third level may be too long for the sums of a round.

**Nothing here is trusted**, and no rule, limit or command reads this module.
-/

namespace Cleap.Bridge.M223Rounds

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round hiding find
open Cleap.Bridge.M25Box (rowsOf)
open Cleap.Bridge.M30Bound (State start lowest implied tryPoint)
open Cleap.Bridge.M46Allow (largest)
open Cleap.Bridge.M76Loop (Meter)
open Cleap.Bridge.M83Sums (firstHalf)
open Cleap.Bridge.M92Joint (Limits Caps Inner Notes Kept)
open Cleap.Bridge.M97Facts
open Cleap.Bridge.M97Rounds (size_iff)
open Cleap.Bridge.M113Look (small small_size small_facts InRound)
open Cleap.Bridge.M162Corner
open Cleap.Bridge.M204Bound
open Cleap.Bridge.M213Fact
open Cleap.Bridge.M213Replay (Narrow closes_lines)
open Cleap.Bridge.M213Second hiding bounds_go cuts_go last_round
open Cleap.Bridge.M223Facts
open Cleap.Bridge.M223Steps (way way_mono)

variable {ν μ : Type} {n b : Nat} {gs : List Con} {rows : List Row} {facts : List (Src × Row)}

/-! ## Levels of bounds -/

/-- **A contradiction after levels of bounds.** Each level is read from the rows and the levels before it. Step M213's `Rounded` is the case of one level. -/
def Chain (n : Nat) : List Row → List (List (Nat × Nat)) → Prop
  | rows, [] => Against rows
  | rows, caps :: levels => (∀ p ∈ caps, p.1 < n ∧ Under rows p.1 p.2) ∧ Chain n (rows ++ capRows n caps) levels

theorem chain_one {caps : List (Nat × Nat)} : Chain n rows [caps] ↔ Rounded n rows caps := ⟨fun ⟨h, a⟩ => ⟨h, a⟩, fun ⟨h, a⟩ => ⟨h, a⟩⟩

/-- Each row is implied by a fact. -/
def Covers (facts : List (Src × Row)) (rows : List Row) : Prop := ∀ r ∈ rows, ∃ f ∈ facts, r.1.length = f.2.1.length ∧ implied r f.2 = true

theorem Covers.holds (C : Covers facts rows) {Y : Nat → Int} {h : Int} (hh : 0 < h) (hY : ∀ k, 0 ≤ Y k) (hold : ∀ r ∈ facts.map (·.2), side Y h r ≤ 0) : ∀ r ∈ rows, side Y h r ≤ 0 := fun r hr => by
  obtain ⟨f, hf, e, i⟩ := C r hr
  exact Int.le_trans (M162Clash.side_mono hh hY e i) (hold _ (List.mem_map_of_mem hf))

/-- A bound of the rows is one of the facts. -/
theorem Covers.under (C : Covers facts rows) {j B : Nat} (H : Under rows j B) : Under (facts.map (·.2)) j B := fun Y h hh hY hold => H Y h hh hY (C.holds hh hY hold)

theorem Covers.against (C : Covers facts rows) (a : Against rows) : Against (facts.map (·.2)) := fun Y h hh hY hold => a Y h hh hY (C.holds hh hY hold)

theorem Covers.level (C : Covers facts rows) (wide : ∀ f ∈ facts, f.2.1.length = n) {caps : List (Nat × Nat)} (h : ∀ p ∈ caps, ∃ f ∈ facts, implied (cap n p.1 p.2) f.2 = true) :
    Covers facts (rows ++ capRows n caps) := fun r hr => by
  rcases List.mem_append.mp hr with hr | hr
  · exact C r hr
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨f, hf, i⟩ := h p hp
    exact ⟨f, hf, (cap_length ..).trans (wide f hf).symm, i⟩

/-- **Facts that have all their own bounds have every level**, so that no round is needed any more. -/
theorem Chain.closed (wide : ∀ f ∈ facts, f.2.1.length = n) (own : ∀ j < n, ∀ B, Under (facts.map (·.2)) j B → ∃ f ∈ facts, implied (cap n j B) f.2 = true) :
    ∀ (levels : List (List (Nat × Nat))) {rows : List Row}, Chain n rows levels → Covers facts rows → Against (facts.map (·.2))
  | [], _, c, C => C.against c
  | _ :: levels, _, ⟨h, c⟩, C => Chain.closed wide own levels c (C.level wide fun p hp => own p.1 (h p hp).1 p.2 (C.under (h p hp).2))

/-- **No whole numbers satisfy the rows.** -/
theorem Chain.whole : ∀ (levels : List (List (Nat × Nat))) {rows : List Row}, Chain n rows levels → ∀ Y : Nat → Int, (∀ j, 0 ≤ Y j) → ¬ ∀ r ∈ rows, side Y 1 r ≤ 0
  | [], _, c, Y, hY => c Y 1 (by decide) hY
  | _ :: levels, _, ⟨h, c⟩, Y, hY => fun hold => Chain.whole levels c Y hY fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact hold r hr
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      have := (h p hp).2 Y 1 (by decide) hY hold
      rw [side_cap (h p hp).1]; omega

/-- So no point is ever found. -/
theorem Chain.none {levels : List (List (Nat × Nat))} (c : Chain n (rowsOf gs) levels) (wide : ∀ g ∈ gs, g.cs.length = n) (y : List Nat) : tryPoint n gs y = none := by
  unfold tryPoint
  refine dite_eq_right fun ⟨hy, all⟩ => ?_
  let Y : Nat → Int := fun j => (y.getD j 0 : Nat)
  refine Chain.whole levels c Y (fun j => Int.natCast_nonneg _) fun r hr => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
  have e := side_dot 1 y Y c.cs 0 ((wide c hc).trans hy.symm) fun j _ => Int.one_mul _
  have h := of_decide_eq_true (List.all_eq_true.mp all c hc)
  show c.k * 1 + M87Exact.view (fun i _ => Y (i + 0)) c.cs 0 ≤ 0
  rw [e, List.drop_zero]; omega

/-- Whether step M187's search shows each bound and the contradiction at the end. It needs no run of the command. -/
def Chain.check (n pivots : Nat) : List Row → List (List (Nat × Nat)) → Bool
  | rows, [] => (M173Refute.oneSum pivots n rows).isSome
  | rows, caps :: levels => caps.all (fun p => decide (p.1 < n) && (M173Refute.oneSum pivots n (rows ++ [(AbsCases.unit n p.1 (-1), (p.2 : Int) + 1)])).isSome) &&
      Chain.check n pivots (rows ++ capRows n caps) levels

theorem unit_length (n j : Nat) (x : Int) : (AbsCases.unit n j x).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => cases j with
    | zero => exact congrArg (· + 1) List.length_replicate
    | succ j => exact congrArg (· + 1) (ih j)

/-- **The check is sound**, whatever its limit is. -/
theorem Chain.of_check {pivots : Nat} : ∀ (levels : List (List (Nat × Nat))) {rows : List Row}, (∀ r ∈ rows, r.1.length = n) → Chain.check n pivots rows levels = true → Chain n rows levels
  | [], _, wide, h => M187Enough.oneSum_against wide h
  | caps :: levels, rows, wide, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨fun p hp => ?_, Chain.of_check levels (fun r hr => ?_) h2⟩
    · obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h1 p hp)
      refine ⟨of_decide_eq_true h3, (under_iff (of_decide_eq_true h3)).mpr (M187Enough.oneSum_against (fun r hr => ?_) h4)⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact wide r hr
      · rw [List.mem_singleton.mp hr]; exact unit_length ..
    · rcases List.mem_append.mp hr with hr | hr
      · exact wide r hr
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr; exact cap_length ..

/-! ## The numbers of each round, from the request alone -/

/-- The largest coefficient of the guards, and 1 at least. -/
def top : List Con → Nat
  | [] => 1
  | g :: gs => max (largest (g.cs, g.k)) (top gs)

theorem top_pos : ∀ gs : List Con, 1 ≤ top gs
  | [] => Nat.le_refl 1
  | _ :: gs => Nat.le_trans (top_pos gs) (Nat.le_max_right ..)

theorem le_top : ∀ {gs : List Con}, ∀ r ∈ rowsOf gs, largest r ≤ top gs
  | g :: gs, r, h => by
    cases h with
    | head => exact Nat.le_max_left ..
    | tail _ h => exact Nat.le_trans (le_top r h) (Nat.le_max_right ..)

/-- **The cuts of the first `i` rounds**, all together. A round tries the divisors of the guards, and up to `half` for each cut before it. The allowance is for all rounds. -/
def cutsBy (gs : List Con) (allow : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => min allow (cutsBy gs allow i + (divisorsOf (rowsOf gs) + cutsBy gs allow i * half (top gs)))

/-- **The facts after `i` rounds**: the guards, a bound for each unknown and round, and the cuts. -/
def factsBy (n : Nat) (gs : List Con) (allow i : Nat) : Nat := gs.length + i * n + cutsBy gs allow i

/-- **The size of the numbers after `i` rounds**, as an exponent of 2 for the sum of a fact's numbers. -/
def sizeBy (n b : Nat) : Nat → Nat
  | 0 => b
  | i + 1 => sizeBy n b i * (n + 1) + n

/-- The longest number of a table in the round after `i` rounds, in bits. -/
def longBy (n b i : Nat) : Nat := 2 * (sizeBy n b i * (n + 1)) + 1

/-- **The steps** from there on: to the first corner and for each bound, and to the contradiction in the last round. -/
def stepsBy (n : Nat) (gs : List Con) (allow : Nat) : (i l : Nat) → Nat
  | i, 0 => way n (factsBy n gs allow i)
  | i, l + 1 => (n + 1) * way n (factsBy n gs allow i) + stepsBy n gs allow (i + 1) l

/-- **The room for the rounds from there on**, apart from the steps. -/
def Room (n b : Nat) (gs : List Con) (lim : Limits) : (i l : Nat) → Prop
  | i, 0 => longBy n b i ≤ lim.caps.table ∧ longBy n b i ≤ lim.caps.final
  | i, l + 1 => (longBy n b i ≤ lim.caps.table ∧ longBy n b i ≤ lim.caps.final) ∧ longBy n b i ≤ lim.caps.rounds ∧ factsBy n gs lim.divisors i + n ≤ lim.facts ∧ Room n b gs lim (i + 1) l

instance decideRoom {lim : Limits} : ∀ i l, Decidable (Room n b gs lim i l)
  | _, 0 => inferInstanceAs (Decidable (_ ∧ _))
  | i, l + 1 => have := decideRoom (lim := lim) (i + 1) l; inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ Room n b gs lim (i + 1) l))

theorem Room.ends {lim : Limits} : ∀ {i l : Nat}, Room n b gs lim i l → longBy n b i ≤ lim.caps.table ∧ longBy n b i ≤ lim.caps.final
  | _, 0, h => h
  | _, _ + 1, h => h.1

/-- **What `l` levels of bounds ask of a request and the limits**, one field for each. `b` is chosen freely: the numbers of each guard have a sum below `2 ^ b`. -/
structure Levels (n : Nat) (gs : List Con) (lim : Limits) (b l : Nat) : Prop where
  two : 2 ≤ b
  /-- Each row has a coefficient for each unknown, and small numbers. -/
  rows : ∀ g ∈ gs, g.cs.length = n ∧ M95Reach.total (g.cs, g.k) < 2 ^ b
  /-- **Rounds**: one for each level, and one for the contradiction. -/
  rounds : l + 1 ≤ lim.rounds
  steps : stepsBy n gs lim.divisors 0 l ≤ lim.pivots
  /-- **Size and facts**, round by round. -/
  room : Room n b gs lim 0 l

instance {lim : Limits} {l : Nat} : Decidable (Levels n gs lim b l) :=
  decidable_of_iff (2 ≤ b ∧ (∀ g ∈ gs, g.cs.length = n ∧ M95Reach.total (g.cs, g.k) < 2 ^ b) ∧ l + 1 ≤ lim.rounds ∧ stepsBy n gs lim.divisors 0 l ≤ lim.pivots ∧ Room n b gs lim 0 l)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

/-! ## The invariant -/

/-- **What holds after `i` rounds**, `k` of whose cuts were made and `allow` are left. -/
structure Reached (n b : Nat) (gs : List Con) (lim : Limits) (i k allow : Nat) (st : State) : Prop where
  told : Told n gs st
  /-- Each line is right, and no sum was longer than a round allows. -/
  narrow : Narrow lim.caps.rounds n gs st.lines
  small : small (sizeBy n b i) n st.facts = true
  count : st.facts.length ≤ gs.length + i * n + k
  /-- The divisors that the next round tries. -/
  weight : weight st ≤ divisorsOf (rowsOf gs) + k * half (top gs)
  high : ∀ f ∈ st.facts, largest f.2 ≤ top gs
  cuts : k ≤ cutsBy gs lim.divisors i
  left : k + allow ≤ lim.divisors

theorem Reached.facts_le {lim : Limits} {i k allow : Nat} {st : State} (R : Reached n b gs lim i k allow st) : st.facts.length ≤ factsBy n gs lim.divisors i := Nat.le_trans R.count (Nat.add_le_add_left R.cuts _)

theorem Reached.zero {lim : Limits} (hb : 2 ≤ b) (rows : ∀ g ∈ gs, g.cs.length = n ∧ M95Reach.total (g.cs, g.k) < 2 ^ b) : Reached n b gs lim 0 0 lim.divisors (M46Allow.initial gs) where
  told := M97Rounds.initial_told fun g hg => (rows g hg).1
  narrow := .nil
  small := M196Round.small_rows.mpr ⟨hb, rows⟩
  count := by rw [M196Round.initial_length, Nat.zero_mul]; exact Nat.le_refl _
  weight := by unfold M223Facts.weight; rw [M196Round.initial_rows, Nat.zero_mul]; exact Nat.le_refl _
  high f hf := le_top f.2 (M196Round.initial_rows gs ▸ List.mem_map_of_mem hf)
  cuts := Nat.le_refl _
  left := Nat.le_of_eq (Nat.zero_add _)

section Round

variable {limit : Nat} {early : M63Joined.Early} {lim : Limits} {w : Notes ν μ} {i k allow : Nat}

/-- **One round keeps it.** From a corner, the round goes through its bounds and cuts, and its new state has a fact for each bound. It is the last one only if nothing is new. -/
theorem round_go {a : Kept State ν μ} (R : Reached n b gs lim i k allow a.held.st) (no : ∀ y, tryPoint n gs y = none) (free : ¬ Against (a.held.st.facts.map (·.2)))
    (hT : longBy n b i ≤ lim.caps.table) (hR : longBy n b i ≤ lim.caps.rounds) (hF : factsBy n gs lim.divisors i + n ≤ lim.facts) {fuel : Nat} (steps : (n + 1) * way n (factsBy n gs lim.divisors i) ≤ fuel)
    (m : Nat) (left : Option M63Joined.Left) :
    ∃ (x : Kept State ν μ) (fuel' k' allow' : Nat) (left' : Option M63Joined.Left) (fin : M92Joint.End n gs State ν μ), Reached n b gs lim (i + 1) k' allow' x.held.st ∧
      fuel ≤ fuel' + (n + 1) * way n (factsBy n gs lim.divisors i) ∧ (∃ xs, x.held.st.facts = a.held.st.facts ++ xs) ∧
      (∀ j < n, ∀ B, Under (a.held.st.facts.map (·.2)) j B → Capped n j B x.held.st) ∧
      M92Joint.rounds (firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w (m + 1) fuel allow left a =
        if x.held.st.facts.length = a.held.st.facts.length then fin else M92Joint.rounds (firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w m fuel' allow' left' x := by
  have hb := (small_facts R.small).1
  have less := way_mono (n := n) R.facts_le
  have split_ : (n + 1) * way n (factsBy n gs lim.divisors i) = way n (factsBy n gs lim.divisors i) + n * way n (factsBy n gs lim.divisors i) := by rw [Nat.succ_mul, Nat.add_comm]
  have all := Nat.mul_le_mul_left n less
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
  have f₃ : j₀ + extra ≤ fuel₂ + n * way n a.held.st.facts.length := by rw [List.length_range] at f₃; exact f₃
  rw [List.length_range, e₂'] at len₂
  rw [e₂'] at more
  have below : ∀ f ∈ a.held.st.facts, M97Facts.Below (2 ^ (sizeBy n b i * (n + 1)) - 1) f.2 :=
    (M97Rounds.start_below (by have := Nat.pow_le_pow_right Nat.two_pos (show 1 ≤ sizeBy n b i * (n + 1) from Nat.mul_pos (by omega) (Nat.succ_pos n)); omega)).mp
      (size_iff.mp (small_size R.small ⟨0, .refl⟩))
  have high₂ : ∀ f ∈ a₂.held.st.facts, largest f.2 ≤ top gs := fun f hf => by
    rw [more] at hf
    exact (List.mem_append.mp hf).elim (R.high f) fun hf => Nat.le_trans (light f hf) (top_pos gs)
  have weight₂ := weight_add (g := 0) more fun x hx => Nat.sub_le_sub_right (light x hx) 1
  -- The cuts.
  obtain ⟨c, c1, c2, g₃, len₃, keep₃, w₃, high₃⟩ := M223Facts.cuts_go (limit := lim.facts) (early := lim.early) (c := lim.caps.inner) (w := w)
    (stop := fun a => (firstHalf n gs lim.facts lim.early).idle a.held.st) (top_pos gs) a₂ allow g₂ below high₂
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
  generalize M63Joined.walk _ (Kept.cut (firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w) a.held.st.facts allow a₂ = x at c1 g₃ len₃ keep₃ w₃ high₃ ⊢
  refine ⟨x.1, fuel₂, k + c, x.2.1, left <|> x.2.2,
    ⟨.met (((firstHalf n gs lim.facts lim.early).quiet x.1.held.st).elim .archive fun s => .reply (.stopped s)), m + 1, fuel₂, x.2.1, left <|> x.2.2, a, x.1⟩, ⟨g₃.grown.told, g₃.narrow, ?_, ?_, ?_, high₃, ?_, ?_⟩, by omega, g₃.more, fun j hj B H => ?_, ?_⟩
  · exact next_small hb g₃.grown.told fun f hf => (g₃.grown.facts f hf).elim (below f) id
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

/-- **A round whose facts no fractions satisfy ends with evidence.** `M213Second.last_round` with the smaller number of steps. -/
theorem last_round {a : Kept State ν μ} (R : Reached n b gs lim i k allow a.held.st) (against : Against (a.held.st.facts.map (·.2))) (hT : longBy n b i ≤ lim.caps.table) (hF : longBy n b i ≤ lim.caps.final)
    {fuel : Nat} (steps : way n (factsBy n gs lim.divisors i) ≤ fuel) (m : Nat) (left : Option M63Joined.Left) :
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
theorem levels_go : ∀ (levels : List (List (Nat × Nat))) {i k allow fuel m : Nat} {rows : List Row} {a : Kept State ν μ} (left : Option M63Joined.Left), Reached n b gs lim i k allow a.held.st →
    (∀ y, tryPoint n gs y = none) → Chain n rows levels → Covers a.held.st.facts rows → Room n b gs lim i levels.length → stepsBy n gs lim.divisors i levels.length ≤ fuel → levels.length + 1 ≤ m →
    ∃ D h, (M92Joint.rounds (firstHalf n gs lim.facts lim.early) n gs lim.caps.inner w m fuel allow left a).told (firstHalf n gs lim.facts lim.early) lim.caps =
      .closed (.said (.replied (.excluded (n := n) (gs := gs) D h)))
  | [], i, k, allow, fuel, m, _, a, left, R, _, c, C, room, steps, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact last_round R (C.against c) room.1 room.2 steps m left
  | caps :: levels, i, k, allow, fuel, m, _, a, left, R, no, c, C, room, steps, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨⟨hT, hL⟩, hR, hF, room⟩ := room
    have steps : (n + 1) * way n (factsBy n gs lim.divisors i) + stepsBy n gs lim.divisors (i + 1) levels.length ≤ fuel := steps
    have one : way n (factsBy n gs lim.divisors i) ≤ (n + 1) * way n (factsBy n gs lim.divisors i) := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [List.length_cons] at hm
    -- It may end at once, whatever the levels say.
    rcases M223Steps.settle_decides R.told (Nat.le_refl (way n a.held.st.facts.length)) with ⟨_, _, _, -, against⟩ | ⟨_, _, -, free⟩
    · exact last_round R against hT hL (by omega) m left
    obtain ⟨x, fuel', k', allow', left', fin, R', f', ⟨xs, more⟩, capped, e⟩ := round_go (w := w) (fuel := fuel) R no free hT hR hF (by omega) m left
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
      exact levels_go levels left' R' no c.2 C' room (by omega) (by omega)

end Round

/-! ## The command -/

/-- **The first half of the search says no.** -/
theorem Levels.first {lim : Limits} {levels : List (List (Nat × Nat))} (L : Levels n gs lim b levels.length) (c : Chain n (rowsOf gs) levels) (w : Notes ν μ) (s : ν) (e : μ) :
    ∃ D h, (M92Joint.firstPart n gs lim w s e).told = .closed (.said (.replied (.excluded D h))) :=
  levels_go (a := ⟨{ st := M46Allow.initial gs }, s, e⟩) levels none (.zero L.two L.rows) (c.none fun g hg => (L.rows g hg).1) c
    (fun r hr => by rw [← M196Round.initial_rows gs] at hr; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr; exact ⟨f, hf, rfl, M80Search.implied_self _⟩) L.room L.steps L.rounds

/-- **If the first half says no for the divided guards, the command does, and the check on the guards as written accepts** (steps M182 and M205). -/
theorem accepted_of_first {lim : Limits} (h : ∃ D h, (M92Joint.firstPart n (gs.map M174Divide.tight) lim Notes.none () ()).told = .closed (.said (.replied (.excluded D h)))) :
    ∃ D, (M182Retry.look n gs lim ()).1 = .no D ∧ M23Round.check n gs D = none := by
  have look : ∃ D, (M174Divide.look n gs lim ()).1 = .no D := by
    obtain ⟨D, h, e⟩ := h
    have : (M144Stops.look n (gs.map M174Divide.tight) lim ()).1 = .no (M108Support.trim D) := by
      show M144Stops.foundOf (M113Look.run n (gs.map M174Divide.tight) lim) = _
      rw [M113Look.run_same]
      unfold M92Joint.run M92Joint.find
      dsimp only
      rw [ite_eq_left (by rw [e]; rfl)]
      unfold M144Stops.foundOf M92Joint.one
      dsimp only
      rw [e]
      rfl
    unfold M174Divide.look
    generalize M144Stops.look n (gs.map M174Divide.tight) lim () = r at this ⊢
    obtain ⟨f, bs⟩ := r
    cases (this : f = .no _)
    exact ⟨_, rfl⟩
  obtain ⟨D, e⟩ := look
  have e : (M182Retry.look n gs lim ()).1 = .no D := by rw [M182Retry.look_keeps (fun why h => by rw [e] at h; cases h)]; exact e
  have := M205Lift.command_accepted n gs lim
  rw [e] at this
  exact ⟨D, e, this⟩

/-- **`#logic_neg_find`'s search says no**, and its evidence is accepted, wherever the divided guards have a contradiction after some levels of bounds and there is room for as many rounds and one. -/
theorem Levels.accepted {lim : Limits} {levels : List (List (Nat × Nat))} (L : Levels n (gs.map M174Divide.tight) lim b levels.length) (c : Chain n (rowsOf (gs.map M174Divide.tight)) levels) :
    ∃ D, (M182Retry.look n gs lim ()).1 = .no D ∧ M23Round.check n gs D = none := accepted_of_first (L.first c Notes.none () ())

/-! ## Where the command's limits end it -/

theorem sizeBy_mono (hb : 2 ≤ b) (hn : 2 ≤ n) : ∀ i, sizeBy 2 2 i ≤ sizeBy n b i
  | 0 => hb
  | i + 1 => Nat.add_le_add (Nat.mul_le_mul (sizeBy_mono hb hn i) (Nat.succ_le_succ hn)) hn

/-- **A third level is beyond the command's limits**, for any request with two or more unknowns: its bound for the numbers in the sums of that round is at least 157 bits, and a round may have `128`. -/
theorem no_third {lim : Limits} (h : lim.caps.rounds ≤ 128) (hn : 2 ≤ n) {l : Nat} (hl : 3 ≤ l) : ¬ Levels n gs lim b l := fun L => by
  obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 + 1 + 1 := ⟨l - 3, by omega⟩
  have this : 2 * (sizeBy n b 2 * (n + 1)) + 1 ≤ lim.caps.rounds := L.room.2.2.2.2.2.2.2.1
  have m : 26 * 3 ≤ sizeBy n b 2 * (n + 1) := Nat.mul_le_mul (sizeBy_mono L.two hn 2) (Nat.succ_le_succ hn)
  omega

end Cleap.Bridge.M223Rounds
