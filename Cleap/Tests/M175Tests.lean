import Cleap.Bridge.M175Order
import Cleap.Tests.M162Tests

/-!
# Cleap.Tests.M175Tests: clients of step M175's condition, and what it doesn't cover (step M175)

doc/TASK-LEAN-AFTER-1314.md M175; doc/reports/REPORT-M175.md. The limits are those of `#logic_neg_find`: 60 facts, 8 rounds, 1,000 divisions.
-/

open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Src Row)
open Cleap.Bridge.M30Bound (implied)
open Cleap.Bridge.M92Joint
open Cleap.Bridge.M145Equal (wider)
open Cleap.Bridge.M162Corner (Against)
open Cleap.Bridge.M175Order
open Cleap.Bridge.M175Round

namespace Cleap.Tests.M175Tests

open Cleap.Tests.M155Lost (usual answers two crowd crowd_now crowd_lost)
open Cleap.Tests.M162Tests (heart)

/-! ## Two states, and what the condition says of the first round of a half -/

abbrev State₁ := Kept M30Bound.State Unit Unit
abbrev State₂ := Kept M51Retire.State Unit Unit

def start₁ (gs : List Con) : State₁ := ⟨{ st := M46Allow.initial gs }, (), ()⟩
def start₂ (gs : List Con) : State₂ := ⟨{ st := M51Retire.initial gs }, (), ()⟩

/-- The first round of the first half, up to its divisions. -/
def arrive₁ (n : Nat) (gs : List Con) (lim : Limits) : Except (End n gs M30Bound.State Unit Unit) (Nat × State₁) :=
  arrive (M83Sums.firstHalf n gs lim.facts lim.early) n gs lim.caps.inner .none 7 lim.pivots lim.divisors none (start₁ gs)

/-- The first budget that isn't enough there for the division `p`, if the facts are divided in the order `ord`. -/
def lack₁ (n : Nat) (gs : List Con) (lim : Limits) (ord : Order) (p : Nat × Nat) : Option (Option Lack) := match arrive₁ n gs lim with
  | .ok (_, b) => some (lack lim.caps.rounds lim.divisors (lim.facts - b.held.st.facts.length) b.held.st.facts (ord (guards gs)) p)
  | .error _ => none

def easyFirst : Order := firstOf (easy 128 1000)

/-! ## Two guards: the condition from the guards alone

`2a + 1 ≤ 2b` and `2b ≤ 2a + 1`. The division of the first one by 2 gives `a + 1 ≤ b`. -/

theorem heart_against : Shows heart (guards heart) [(0, 2)] := by
  intro Y h hh hY hf
  have h1 := hf ([-2, 2], -1) (by decide)
  have h2 := hf ([1, -1], 1) (by decide)
  simp only [M162Corner.side, M162Corner.place, M87Exact.view] at h1 h2
  omega

/-- **A client of `firstBy_ends`**: nothing is run but the test of the two budgets. -/
theorem heart_ends {ν μ : Type} (w : Notes ν μ) (s : ν) (e : μ) :
    (∃ x, arrive (M83Sums.firstHalf 2 heart 60 usual.early) 2 heart usual.caps.inner w 7 2000 1000 none ⟨{ st := M46Allow.initial heart }, s, e⟩ = .error x) ∨
      Way.shown (firstPart 2 heart usual w s e).ending.way := by
  rw [← firstBy_id]
  exact firstBy_ends (lim := usual) (k := 6) (ds := [(0, 2)]) (fun _ _ h => h) (by decide) rfl (by decide +kernel) heart_against

/-- Each budget is needed: with one trial or place less the test fails, and says for want of what. -/
example : lack 128 1 58 (guards heart) (guards heart) (0, 2) = none ∧ lack 128 0 58 (guards heart) (guards heart) (0, 2) = some .trials ∧
    lack 128 1 0 (guards heart) (guards heart) (0, 2) = some .places ∧ lack 1 1 58 (guards heart) (guards heart) (0, 2) = some .bits ∧
    lack 128 1 58 (guards heart) (guards heart) (0, 3) = some .nothing := by decide +kernel

/-! ## The 58 guards

There the condition from the guards alone keeps too many places: 58 guards and a bound for each of four unknowns. With the facts of the round itself it holds, if long sums are refused. -/

example : lack 128 1000 (60 - 58 - 4) (guards crowd) (guards crowd) (0, 2) = some .places := by decide +kernel

/-- **With 128 bits the division is reserved. With 1,024 the two long bounds take both places**, and no trial is missing. -/
theorem crowd_condition : lack₁ 4 crowd usual id (0, 2) = some none ∧ lack₁ 4 crowd (wider usual 1024 1024) id (0, 2) = some (some .places) := by decide +kernel

theorem crowd_against : Shows crowd (guards crowd) [(0, 2)] := by
  intro Y h hh hY hf
  have h1 := hf ([0, 0, -2, 2], -1) (List.mem_append_left _ (List.mem_of_elem_eq_true (by decide +kernel)))
  have h2 := hf ([0, 0, 1, -1], 1) (List.mem_append_right _ (by decide +kernel))
  simp only [M162Corner.side, M162Corner.place, M87Exact.view] at h1 h2
  omega

/-- **A client of `next_ends`** for any request: what `lack₁` finds reserved ends the half, if it contradicts the guards. -/
theorem ends_of {n : Nat} {gs : List Con} {lim : Limits} (hn : ∀ c ∈ gs, c.cs.length = n) (hk : lim.rounds = 8) {p : Nat × Nat} (h : lack₁ n gs lim id p = some none) (ag : Shows gs (guards gs) [p]) :
    Way.shown (firstPart n gs lim .none () ()).ending.way := by
  rw [← firstBy_id]
  unfold firstBy
  rw [hk]
  unfold lack₁ at h
  cases e : arrive₁ n gs lim with
  | error => rw [e] at h; cases h
  | ok x =>
    obtain ⟨f, b⟩ := x
    rw [e] at h
    exact next_ends (M175Cut.first_shelf (n := n) (gs := gs) lim.facts lim.early) (fun _ _ h => h) (a := start₁ gs) ⟨M97Rounds.initial_told hn, M162Found.initial_cover gs⟩ e (ds := [p])
      (fun q hq => by cases hq with | head => exact lack_none.mp (Option.some.inj h) | tail _ hq => cases hq) ag

theorem crowd_wide : ∀ c ∈ crowd, c.cs.length = 4 := by decide

theorem crowd_ends : Way.shown (firstPart 4 crowd usual .none () ()).ending.way := by
  have h := crowd_condition.1
  have ag := crowd_against
  have hn := crowd_wide
  -- The guards are kept closed.
  generalize crowd = gs at h ag hn ⊢
  exact ends_of hn rfl h ag

/-- Another order can't help here: the places are gone before the divisions begin. -/
example : lack₁ 4 crowd (wider usual 1024 1024) easyFirst (0, 2) = some (some .places) := by decide +kernel

/-! ## A long guard before two short ones: here the order decides

`1 ≤ 9 · (a - 3b) ≤ 2` can't hold, and a division by 9 shows it. The long guard before the two uses up all trials with 128 bits, and all places with 1,024. -/

def behind : List Con := [⟨1, [-(2 * 10 ^ 11 + 9), -(10 ^ 12 + 15)], 10 ^ 12⟩, ⟨2, [9, -27], -2⟩, ⟨3, [-9, 27], 1⟩]

/-- Is there an answer? With 128 and with 1,024 bits, in the usual order and with easy facts first. -/
def asked (n : Nat) (gs : List Con) : List Bool := [answers n gs usual, answers n gs (wider usual 1024 1024), (runBy easyFirst n gs usual).found.answers,
  (runBy easyFirst n gs (wider usual 1024 1024)).found.answers]

/-- info: [false, false, true, true] -/
#guard_msgs in #eval asked 2 behind

/-- In the usual order the trials are short, with either limit. With easy facts first guard 2 stands at place 0, and the division by 9 is reserved. -/
theorem behind_condition : lack₁ 2 behind usual id (1, 9) = some (some .trials) ∧ lack₁ 2 behind (wider usual 1024 1024) id (1, 9) = some (some .trials) ∧
    lack₁ 2 behind usual easyFirst (0, 9) = some none ∧ lack₁ 2 behind (wider usual 1024 1024) easyFirst (0, 9) = some none := by decide +kernel

theorem behind_against : Shows behind (easyFirst (guards behind)) [(0, 9)] := by
  intro Y h hh hY hf
  have h1 := hf ([-9, 27], 1) (List.mem_append_left _ (by decide +kernel))
  have h2 := hf ([1, -3], 0) (List.mem_append_right _ (by decide +kernel))
  simp only [M162Corner.side, M162Corner.place, M87Exact.view] at h1 h2
  omega

/-- **So with easy facts first the half ends by the second round, for each limit of the sums from 128 bits on.** No search is run for this. -/
theorem behind_ends {ν μ : Type} (w : Notes ν μ) (s : ν) (e : μ) (bits : Nat) (hb : 128 ≤ bits) :
    (∃ x, arrive (M83Sums.firstHalf 2 behind 60 usual.early) 2 behind (wider usual bits 1024).caps.inner w 7 2000 1000 none ⟨{ st := M46Allow.initial behind }, s, e⟩ = .error x) ∨
      Way.shown (firstBy easyFirst 2 behind (wider usual bits 1024) w s e).ending.way := by
  have h : reserved 128 1000 55 (guards behind) (easyFirst (guards behind)) (0, 9) = true := by decide +kernel
  exact firstBy_ends (lim := wider usual bits 1024) (k := 6) (ds := [(0, 9)]) (firstOf_mem _) (by decide) rfl (fun p hp => by
    cases hp with
    | head => exact reserved_more hb nofun h
    | tail _ hp => cases hp) behind_against

/-! ## This order loses a point

`588…·b ≤ 531…·a`, `2b ≥ 4c + 1` and `a + 4c ≤ 4b`. The first guard says nothing, but it has 1,173 divisions, so it isn't easy. `shrink` made this from `front:295`. So the order is no improvement for every request. -/

def point : List Con := [⟨1, [0, 0, -1174], 0⟩, ⟨2, [-531074859040121375171209284091138930274, 588201099361252056488142851366751782621, 0], 0⟩, ⟨3, [0, -2, 4], 1⟩, ⟨4, [1, -4, 4], 0⟩]

/-- info: [true, true, false, true] -/
#guard_msgs in #eval asked 3 point

/-- **After the command's own search nothing is lost.** -/
theorem point_kept (h : (M113Look.run 3 point usual).found.answers = true) : (after 3 point usual easyFirst 1024).result = M113Look.run 3 point usual := after_keeps h

/-! ## A point: `back:293` of step M155

Its answer is a point, and no division makes it. With 128 bits the first half uses up all trials on the long guard, each refused, and the second half finds the point without one. With 1,024 bits the first half fills its places after 70
trials and leaves 930. The second half fills its own places with them. **Every fact that the short search has at its answer is there in the long search too, or follows from a fact there** (the last test), and still
the corners of the long search aren't whole. So nothing was displaced, and no reservation brings the point back. -/

def back : List Con := [⟨1, [8, 1, -6, 6, 4], -2⟩, ⟨2, [-8, 0, -7, 0, -8], -1⟩, ⟨3, [7, -5, -1, 0, 0], -9⟩,
  ⟨4, [0, -766943535286587664867225934981028104736, 1190772135291125482727421365972681148110, -1041102833915984420225897036417503206680, 880442610907960262474607668225012457885],
    -19337460671240698662125625027364226247⟩,
  ⟨5, [-618036721454, -398533951685, 0, -1095457039987, -145970322416], 920631036176⟩]

/-- info: [true, false, true, false] -/
#guard_msgs in #eval asked 5 back

/-- The second half's rounds: the divisions that are allowed still, and the facts at the start. -/
def later (n : Nat) (gs : List Con) (lim : Limits) : List (Nat × List (Src × Row)) :=
  let a := firstPart n gs lim .none () ()
  let E := M83Sums.secondHalf n gs lim.toLimits lim.early
  (course E n gs lim.caps.inner .none lim.rounds a.ending.pivots a.ending.divisors (start₂ gs)).map fun (allow, a, _) => (allow, E.facts a.held.st)

/-- The facts with which the second half answers. -/
def atAnswer (n : Nat) (gs : List Con) (lim : Limits) : List (Src × Row) :=
  (laterPart n gs lim .none (firstPart n gs lim .none () ())).ending.enter.held.st.facts.map M51Retire.Fact.pair

/-- info: ([(0, 5)], [(930, 5), (0, 60), (0, 60)]) -/
#guard_msgs in #eval ((later 5 back usual).map fun (k, fs) => (k, fs.length), (later 5 back (wider usual 1024 1024)).map fun (k, fs) => (k, fs.length))

/-- info: true -/
#guard_msgs in #eval (atAnswer 5 back usual).all fun f => ((later 5 back (wider usual 1024 1024))[1]?.elim [] (·.2)).any (implied f.2 ·.2)

/-! ## Eviction

`b ≤ 2a` and `7 ≤ 3a + 4b` with room for six facts. The division of the first one by 2 is reserved, and it gets its place. With eviction on, a later division of the same round takes it. So `evict = false` can't be left out of
`M175Cut.later_shelf`. -/

def evicted : List Con := [⟨1, [-2, 1], 0⟩, ⟨2, [-3, -4], 7⟩]

def room (evict : Bool) : Limits := { facts := 6, evict, caps := { table := 1024 } }

/-- Whether the division `p` is reserved in the first round of the second half, and whether it is among the facts when the round ends, or a fact that implies it. -/
def fate (n : Nat) (gs : List Con) (lim : Limits) (p : Nat × Nat) : Option (Bool × Bool) :=
  let E := M83Sums.secondHalf n gs lim.toLimits lim.early
  match arrive E n gs lim.caps.inner .none 7 lim.pivots lim.divisors none (start₂ gs) with
  | .error _ => none
  | .ok (_, b) =>
    let x := M63Joined.walk (fun a => E.idle a.held.st) (Kept.cut E n gs lim.caps.inner .none) (guards gs) lim.divisors b
    some (reserved lim.caps.rounds lim.divisors (M175Cut.left lim.toLimits b.held.st) (E.facts b.held.st) (guards gs) p, (E.facts x.1.held.st).any (implied (divided (guards gs) p) ·.2))

theorem eviction : fate 2 evicted (room true) (0, 2) = some (true, false) ∧ fate 2 evicted (room false) (0, 2) = some (true, true) := by decide +kernel

/-! ## What the proofs rest on -/

/-- info: 'Cleap.Bridge.M175Order.firstBy_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms firstBy_ends
/-- info: 'Cleap.Bridge.M175Order.laterBy_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms laterBy_ends
/-- info: 'Cleap.Bridge.M175Order.first_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms first_kept
/-- info: 'Cleap.Tests.M175Tests.crowd_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms crowd_ends
/-- info: 'Cleap.Tests.M175Tests.behind_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms behind_ends
/-- info: 'Cleap.Tests.M175Tests.eviction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eviction

end Cleap.Tests.M175Tests
