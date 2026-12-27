import Cleap.Bridge.M130Seed
import Cleap.Bridge.M89Stop
import Cleap.Bridge.M42Tests

/-!
# Cleap.Tests.M130Tests: the smallest searches that one more true fact changes (step M130)

doc/TASK-LEAN-AFTER-1017.md M130; doc/reports/REPORT-M130.md. A row `(cs, k)` says `cs · x + k ≤ 0`, here for the unknowns `a` and `b`. `scripts/m130/Search.lean` found the systems, and says in
which sense they are the smallest. The kernel runs the search here.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M21Client (Guards query)
open Cleap.Bridge.M23Round (Row Line Rule Src Derivation Refused Why check firstWrong)
open Cleap.Bridge.M30Bound (Stop push)
open Cleap.Bridge.M51Retire
open Cleap.Bridge.M130Seed
open Cleap.Bridge

namespace Cleap.Tests.M130Tests

def con (r : Row) : Con := ⟨0, r.1, r.2⟩

/-- What a test reads off a reply. -/
inductive Shown where
  | excluded (lines : Nat)
  | point (y : List Nat)
  | stopped (why : Stop)
  | archive
  deriving DecidableEq, Repr

def shown {n : Nat} {gs : List Con} : Found n gs → Shown
  | .replied (.excluded D _) => .excluded D.lines.length
  | .replied (.point y ..) => .point y
  | .replied (.stopped w) => .stopped w
  | .archive => .archive

/-- An example: the guards, the fact that is to be the seed, and the lines behind it. -/
structure Case where
  unknowns : Nat
  guards : List Row
  lines : List Line
  seed : Row

def Case.make (c : Case) : Except Unfit (Seed c.unknowns (c.guards.map con)) := Seed.make _ _ c.lines (.line (c.lines.length - 1))

def Case.run (c : Case) (lim : Limits) (st : State) : Done c.unknowns (c.guards.map con) := rounds lim _ _ lim.rounds lim.pivots st

/-- The seeded search. Without a seed there is nothing, so a wrong one can't pass for a stop. -/
def Case.with_ (c : Case) (lim : Limits) : Option Shown := match c.make with
  | .ok s => if s.row = c.seed then some (shown (c.run lim (seeded s)).found) else none
  | .error _ => none

def Case.without (c : Case) (lim : Limits) : Shown := shown (c.run lim (initial (c.guards.map con))).found

/-- The four runs of `scripts/m130/PROTOCOL.md`: `fresh`, `seeded`, `narrower` and `wider`. -/
def Case.four (c : Case) (lim : Limits) : Shown × Option Shown × Shown × Option Shown :=
  (c.without lim, c.with_ lim, c.without { lim with facts := lim.facts - 1 }, c.with_ { lim with facts := lim.facts + 1 })

/-- What became of the answer. -/
def Case.change (c : Case) (lim : Limits) : Option Change := match c.make with
  | .ok s => some (compare (c.run lim (initial (c.guards.map con))).found (c.run lim (seeded s)).found)
  | .error _ => none

/-- No fact is retired. -/
def keep (facts : Nat) : Limits := { facts, dominance := false, evict := false }

/-! ## A slot less -/

/-- `3a ≥ 1`, and the seed `2a ≥ 1`. -/
def one : Case := ⟨1, [([-3], 1)], [⟨.sum [(1, .row 0), (1, .unknown 0)], ([-4], 1)⟩, ⟨.div 2 (.line 0), ([-2], 1)⟩], ([-2], 1)⟩

/-- **One guard and one unknown are enough.** With one slot the fresh search finds `a = 1`. The seed `2a ≥ 1` is true, new and stronger than the guard. But it takes the slot, and `a ≥ 1` finds no
place. With one slot more the answer is back. -/
theorem slot_lost :
    one.four (keep 2) = (.point [1], some (.stopped .facts), .stopped .facts, some (.point [1])) ∧ one.change (keep 2) = some .lost := by decide +kernel

/-- `2a = 1`, and the seed `0 ≤ 0`. -/
def half : Case := ⟨1, [([-2], 1), ([2], -1)], [⟨.sum [(1, .row 0), (1, .row 1)], ([0], 0)⟩], ([0], 0)⟩

/-- **The smallest "no solution" that is lost.** The seed says nothing at all. No guard implies it by step M51's comparison, so it isn't seen as superfluous. -/
theorem no_solution_lost :
    half.four (keep 3) = (.excluded 2, some (.stopped .facts), .stopped .facts, some (.excluded 2)) ∧ half.change (keep 3) = some .lost := by decide +kernel

/-- `one_round` for the seed in the last slot: 7 of the 8 rounds are left, and no line came. -/
theorem last_slot : (match half.make with | .ok s => some (((half.run (keep 3) (seeded s)).rounds, (half.run (keep 3) (seeded s)).last.lines.length)) | .error _ => none) =
    some (8, 1) := by decide +kernel

/-! ## Another eviction -/

/-- `b ≤ 2a` and `2b ≥ 1`, and the seed `b ≥ 1`. -/
def chase : Case := ⟨2, [([-2, 1], 0), ([0, -2], 1)], [⟨.div 2 (.row 1), ([0, -1], 1)⟩], ([0, -1], 1)⟩

/-- **With both ways to retire a slot less is enough as well.** The seed is the very fact that rounding gives. Without it the search has `a ≥ 1` and `b ≥ 1` together and answers. With it the facts
push each other out until the rounds are used up. -/
theorem chase_lost :
    chase.four { facts := 3 } = (.point [1, 1], some (.stopped .rounds), .stopped .rounds, some (.point [1, 1])) ∧ chase.change { facts := 3 } = some .lost := by decide +kernel

/-- `3b ≤ 1` and `3a ≥ b + 1`, and the seed `4b ≤ 3a`. -/
def turn : Case := ⟨2, [([0, 3], -1), ([-3, 1], 1)], [⟨.sum [(1, .row 0), (1, .row 1)], ([-3, 4], 0)⟩], ([-3, 4], 0)⟩

/-- **Here it is the other eviction, not the slot.** One slot less does no harm, and the seed with one slot more doesn't either. Only the seed in the last slot loses the answer:
a fact was evicted, and the next round finds nothing new. -/
theorem turn_lost :
    turn.four { facts := 3 } = (.point [1, 0], some (.stopped .facts), .point [1, 0], some (.point [1, 0])) ∧ turn.change { facts := 3 } = some .lost := by decide +kernel

/-- `2b ≥ 1` and `2a = 1`, and the seed `b ≥ 1`. -/
def beside : Case := ⟨2, [([0, -2], 1), ([-2, 0], 1), ([2, 0], -1)], [⟨.div 2 (.row 0), ([0, -1], 1)⟩], ([0, -1], 1)⟩

/-- **The same for "no solution"**, with a seed about an unknown that has nothing to do with it. -/
theorem beside_lost :
    beside.four { facts := 4 } = (.excluded 2, some (.stopped .facts), .excluded 2, some (.excluded 2)) ∧ beside.change { facts := 4 } = some .lost := by decide +kernel

/-! ## An answer gained, and other evidence -/

/-- `2a ≥ 1` and `4a ≤ 2`, and the seed `a ≥ 1`. -/
def help : Case := ⟨1, [([-2], 1), ([4], -2)], [⟨.div 2 (.row 0), ([-1], 1)⟩], ([-1], 1)⟩

/-- **A seed can bring an answer**, where the fresh search stops at its limit. -/
theorem gained :
    help.four { facts := 3 } = (.stopped .facts, some (.excluded 2), .stopped .rounds, some (.excluded 2)) ∧ help.change { facts := 3 } = some .gained := by decide +kernel

/-- `a ≤ 1`, `2b ≤ a` and `3b ≥ 1`, and the seed `2b ≥ 1`. -/
def longer : Case := ⟨2, [([1, 0], -1), ([-1, 2], 0), ([0, -3], 1)], [⟨.sum [(1, .row 2), (1, .unknown 1)], ([0, -4], 1)⟩, ⟨.div 2 (.line 0), ([0, -2], 1)⟩], ([0, -2], 1)⟩

/-- **Changed evidence is no loss.** With 5 facts the seeded search has "no solution" as well, by another derivation, which uses the seed and is longer. With 4 it is lost. -/
theorem evidence :
    (longer.without { facts := 5 }, longer.with_ { facts := 5 }, longer.change { facts := 5 }) = (.excluded 4, some (.excluded 7), some .evidence) ∧
    longer.change { facts := 4 } = some .lost := by decide +kernel

/-- **With step M51's advice nothing is lost here**: 60 facts and both ways to retire. -/
theorem roomy : [one, half, chase, turn, beside, help].map (fun c => c.change {}) =
    [some .same, some .same, some .same, some .same, some .same, some .same] := by decide +kernel

/-! ## What is no seed -/

/-- Why it is refused. -/
def refusal {n : Nat} {gs : List Con} : Except Unfit (Seed n gs) → Option Unfit
  | .ok _ => none
  | .error e => some e

/-- **A row that doesn't follow, a missing line and a guard are refused.** `a ≥ 2` doesn't follow from `3a ≥ 1`. -/
theorem no_seed :
    refusal (Seed.make 1 [con ([-3], 1)] [⟨.div 3 (.row 0), ([-1], 2)⟩] (.line 0)) = some (.refused (.line 0 (.differs ([-1], 1)))) ∧
    refusal (Seed.make 1 [con ([-3], 1)] [⟨.div 2 (.row 0), ([-1], 1)⟩] (.line 0)) = some (.refused (.line 0 (.remainder 0 (-3)))) ∧
    refusal (Seed.make 1 [con ([-3], 1)] [] (.line 0)) = some (.last (.notEarlier 0)) ∧
    refusal (Seed.make 1 [con ([-3], 1)] [] (.row 0)) = some .guard ∧
    refusal (Seed.make 1 [con ([-3], 1)] [] (.unknown 0)) = none := by decide +kernel

/-- **What a wrong seed would do**: with `a ≥ 2` put in as a fact beside `3a ≥ 1` and `a ≤ 1`, the search doesn't answer wrongly, because the check refuses the derivation. It loses `a = 1`. -/
theorem wrong_seed :
    shown (rounds {} 1 [con ([-3], 1), con ([1], -1)] 8 2000
      { lines := [⟨.div 3 (.row 0), ([-1], 2)⟩], facts := (initial [con ([-3], 1), con ([1], -1)]).facts ++ [⟨.line 0, ([-1], 2), 0⟩], peak := 3 }).found =
      .stopped (.refused (some (.line 0 (.differs ([-1], 1))))) := by decide +kernel

/-! ## A client on the original term -/

/-- The guards `2a ≥ 1` and `4a ≤ 2`. -/
def request : Guards := [([-2], 1), ([4], -2)]

/-- **The term has no value**, by the seeded search with three facts, where the fresh one stops. -/
theorem client : AbsRules.Excl .nil (query 1 request) := M89Stop.excl_of_rows fun z _ hz => by
  have h : (help.change { facts := 3 }) = some .gained := gained.2
  unfold Case.change at h
  cases hs : help.make with
  | error _ => rw [hs] at h; cases h
  | ok s =>
    have hf : shown (help.run { facts := 3 } (seeded s)).found = .excluded 2 := by
      have h := gained.1
      unfold Case.four Case.with_ at h
      rw [hs] at h
      have h := (Prod.mk.inj (Prod.mk.inj h).2).1
      dsimp only at h
      split at h
      · exact Option.some.inj h
      · cases h
    generalize (help.run { facts := 3 } (seeded s)).found = f at hf
    cases f with
    | archive => cases hf
    | replied r => cases r with
      | point _ _ _ => cases hf
      | stopped _ => cases hf
      | excluded D ok =>
        refine absurd (fun c hc => ?_) (M23Round.check_sound (y := z) ok)
        rw [show M25Box.rowsOf (system (numIx .nil) 0 (query 1 request)).2 = request by decide +kernel] at hz
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (show c ∈ request.map con from hc)
        exact decide_eq_true (hz r hr)

end Cleap.Tests.M130Tests

/-- info: 'Cleap.Bridge.M130Seed.seeded_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M130Seed.seeded_good

/-- info: 'Cleap.Bridge.M130Seed.seeded_replays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M130Seed.seeded_replays

/-- info: 'Cleap.Bridge.M130Seed.seeded_grows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M130Seed.seeded_grows

/-- info: 'Cleap.Bridge.M130Seed.seeded_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M130Seed.seeded_iff

/-- info: 'Cleap.Bridge.M130Seed.compare' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M130Seed.compare

/-- info: 'Cleap.Bridge.M130Seed.compare_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M130Seed.compare_iff

/-- info: 'Cleap.Bridge.M130Seed.slots_seeded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cleap.Bridge.M130Seed.slots_seeded

/-- info: 'Cleap.Bridge.M130Seed.add_full' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Cleap.Bridge.M130Seed.add_full

/-- info: 'Cleap.Bridge.M130Seed.one_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M130Seed.one_round

/-- info: 'Cleap.Bridge.M130Seed.seed_in_last_slot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Bridge.M130Seed.seed_in_last_slot

/-- info: 'Cleap.Tests.M130Tests.turn_lost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Tests.M130Tests.turn_lost

/-- info: 'Cleap.Tests.M130Tests.client' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Cleap.Tests.M130Tests.client
