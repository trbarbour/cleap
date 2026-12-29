import Cleap.Bridge.REP168Inputs
import Cleap.Tests.REP157Client

/-!
# Cleap.Tests.REP168Client: counts for recursive texts, for the numbers 0 to 3 (step REP168)

doc/TASK-LEAN-AFTER-1379.md, "REP168"; `Cleap/Bridge/REP168Inputs.lean`; doc/reports/REPORT-REP168.md. The texts are those that
step REP157 wrote by hand.

1. The counts of the texts, against plain functions of the draws.
2. Runs at increasing fuel and budget, and what the client says.
3. **An unknown number**, over all assignments with a number from the list: values, failures and cuts at each fuel.
4. The controls: an open answer, a cut taken for a failure, a number outside the list, an unknown number in a world.
-/

namespace Cleap.Tests.REP168Client

open Cleap.REP157 Cleap.REP168
open Cleap.Tests.REP157Client (walkT bothT onceT gatedT one both_follows gated_follows)
open Cleap.Tests.REP157Queries
open KicsLean (Supply Sem)

/-- **The small domain.** -/
abbrev domain : List Nat := [0, 1, 2, 3]

/-- The calls. The label 0 of the first two is the number, when it is unknown. `walk` gets a draw of the caller. -/
def gate : Ask 1 := ⟨gatedT, 1, fun _ => .inl true⟩
def step : Ask 1 := ⟨walkT, 2, fun _ => .inr 1⟩
def two : Ask 1 := ⟨bothT, 0, fun _ => .inl true⟩
def shared : Ask 1 := ⟨onceT, 0, fun _ => .inl true⟩

/-! ## The counts -/

/-- All lists of `n` bits. -/
def bits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bits n).flatMap fun l => [false :: l, true :: l]

/-- How often a plain function of `n` draws gives `true`, `false` and nothing. -/
def plain (n : Nat) (f : List Bool → Option Bool) : Nat × Nat × Nat :=
  let l := (bits n).map f
  (l.count (some true), l.count (some false), l.count none)

/-- `gated d true`: all of its `d` draws must be `true`. -/
def gateF (l : List Bool) : Option Bool := if l.all id then some true else none

/-- `walk d b`, with the draws `x` and `y` of each step in the list. -/
def stepF : Nat → Bool → List Bool → Option Bool
  | 0, b, _ => some b
  | d + 1, b, x :: y :: l => let c := if (if x then y else b) then b else y; if c then stepF d x l else some x
  | _ + 1, _, _ => none

/-- `both d`: each of its `2 ^ d` draws but the last one must be `true`, and the last is the answer. -/
def twoF : List Bool → Option Bool
  | [] => none
  | [b] => some b
  | b :: l => if b then twoF l else none

/-- The counts of the text, with its failures. -/
def counts (a : Ask 1) (d : Nat) : Nat × Nat × Nat := (a.ways d true, a.ways d false, (a.dead d).mass)

/-- **The counts are those of plain functions**, for each number of the list. The numbers of draws are 0 to 3, 1 to 7, and 1, 2, 4
and once more 1. -/
theorem text_counts :
    domain.map (counts gate) = [(1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 0, 7)] ∧
    domain.map (counts gate) = domain.map (fun d => plain d gateF) ∧
    [0, 1, 2].map (counts step) = [(1, 1, 0), (4, 4, 0), (20, 12, 0)] ∧
    [0, 1, 2].map (counts step) = [0, 1, 2].map (fun d => plain (2 * d + 1) fun | b :: l => stepF d b l | [] => none) ∧
    [0, 1, 2].map (counts two) = [(1, 1, 0), (1, 1, 2), (1, 1, 14)] ∧
    [0, 1, 2].map (counts two) = [0, 1, 2].map (fun d => plain (2 ^ d) twoF) ∧
    domain.map (counts shared) = [(1, 1, 0), (1, 0, 1), (1, 0, 1), (1, 0, 1)] := by decide +kernel

/-! ## Runs -/

/-- The bounds for `true` and for `false`. -/
def shown (a : Ask 1) (d n budget : Nat) : (Nat × Nat) × (Nat × Nat) :=
  let i := a.inputInterval d n budget
  ((i.low true, i.high true), (i.low false, i.high false))

/-- The same with the failures of the text. -/
def shownFull (a : Ask 1) (d n budget : Nat) : (Nat × Nat) × (Nat × Nat) :=
  let i := a.failInterval d n budget
  ((i.low true, i.high true), (i.low false, i.high false))

/-- **Fuel and budget.** At fuel 0 nothing is ever counted, whatever the budget. From fuel 1 on more fuel changes nothing, and only
the budget narrows the interval. With budget 0 it is everything. -/
theorem step_runs :
    [0, 3, 5, 7, 9, 200].map (shown step 1 0) = List.replicate 6 ((0, 8), (0, 8)) ∧
    [0, 3, 5, 7, 9, 200].map (shown step 1 1) =
      [((0, 8), (0, 8)), ((0, 8), (0, 8)), ((0, 6), (2, 8)), ((2, 6), (2, 6)), ((2, 4), (4, 6)), ((4, 4), (4, 4))] ∧
    [0, 3, 5, 7, 9, 200].map (shown step 1 2) = [0, 3, 5, 7, 9, 200].map (shown step 1 1) := by decide +kernel

/-- **Genuine failures.** `gate` at 2 fails for 3 of 4 assignments. A run that knows nothing of them leaves 3 open for `true`, at any
budget. With the failures of the text the result is exact. -/
theorem gate_runs :
    [0, 3, 5, 200].map (shown gate 2 1) = [((0, 4), (0, 4)), ((0, 4), (0, 4)), ((1, 4), (0, 3)), ((1, 4), (0, 3))] ∧
    [0, 3, 5, 200].map (shownFull gate 2 1) = [((0, 1), (0, 1)), ((0, 1), (0, 1)), ((1, 1), (0, 0)), ((1, 1), (0, 0))] ∧
    shownFull gate 2 0 200 = ((0, 1), (0, 1)) := by decide +kernel

/-- **Which failures a run shows**: none at fuel 0, where all is cut, and at fuel 1 all that the text has. -/
theorem gate_dead : [0, 1, 2].map (fun n => (REP107.Dead.fails (W := gate.world 2) (P := gate.known 2) n).mass) = [0, 3, 3] ∧
    (gate.dead 2).mass = 3 := by decide +kernel

/-- **The whole list.** The intervals of the four numbers add up, at each budget. -/
theorem gate_total : gate.total domain true = 4 ∧ [0, 3, 5, 200].map (fun b =>
    ((domain.map fun d => (gate.failInterval d 1 b).low true).sum, (domain.map fun d => (gate.failInterval d 1 b).high true).sum)) =
      [(0, 4), (2, 4), (3, 4), (4, 4)] := by decide +kernel

theorem gate_between (n budget : Nat) :
    (domain.map fun d => (gate.inputInterval d n budget).low true).sum ≤ gate.total domain true ∧
      gate.total domain true ≤ (domain.map fun d => (gate.inputInterval d n budget).high true).sum :=
  gate.total_between (fun d => gate.inputInterval d n budget) true domain

/-- **A generated query is such a program**: REP157's `bothOne`, at every fuel and place. So the premises hold for it. -/
theorem bothOne_ask (n : Nat) (s : Supply) : (bothOne.L n s).toRef = two.ask (num 1) n s := by
  show (bothOne.M1.L n (fun _ => .false) (fun _ => .true) (both.L n (Supply.site 0 s) (.succ .zero) .true)).toRef = _
  rw [REP76.isTest bothOne.M1.G]
  exact congrArg (REP31.test .true .false n) (both_follows n (Supply.site 0 s) (.succ .zero) (one .true))

/-! ## An unknown number -/

/-- The number `d` at the caller's label 0, with the bits of an assignment. -/
def assigned (a : Ask 1) (d : Nat) (x : REP107.Point (a.world d)) : KicsLean.Valuation :=
  REP37.val fun p => if p = [0] then number d else REP51.assign x p
where
  number : Nat → KicsLean.GTerm
    | 0 => .app 0 []
    | d + 1 => .app 1 [number d]

/-- What a program says for the number `d` and all assignments: `true`, `false`, failures and cuts. -/
def tally (a : Ask 1) (q : KicsLean.Program Bit) (n d : Nat) : Nat × Nat × Nat × Nat :=
  let l := (REP41.all (REP51.record (a.world d))).map fun x => KicsLean.Bool.L.sem (assigned a d x) (q n Supply.root)
  (l.count (.value true), l.count (.value false), l.count .fail, l.count .cut)

/-- The four tallies of the list, added up. -/
def tallies (a : Ask 1) (q : KicsLean.Program Bit) (ds : List Nat) (n : Nat) : Nat × Nat × Nat × Nat :=
  ds.foldl (fun r d => let t := tally a q n d; (r.1 + t.1, r.2.1 + t.2.1, r.2.2.1 + t.2.2.1, r.2.2.2 + t.2.2.2)) (0, 0, 0, 0)

abbrev unknown : Num := .hole (.prog [0])

/-- **All assignments of the list, with the number unknown to the program**, at the fuels 0 to 5. There are 1 + 2 + 4 + 8 for `gate`,
and 2 + 8 + 32 for `step`. The cuts get fewer, and at fuel 4 (or 3) there are none, and the counts are those of the
text. A value or a failure never
changes. -/
theorem unknown_tallies :
    [0, 1, 2, 3, 4, 5].map (tallies gate (gate.ask unknown) domain) =
      [(0, 0, 0, 15), (1, 0, 0, 14), (2, 0, 7, 6), (3, 0, 10, 2), (4, 0, 11, 0), (4, 0, 11, 0)] ∧
    [0, 1, 2, 3, 4].map (tallies step (step.ask unknown) [0, 1, 2]) =
      [(0, 0, 0, 42), (1, 1, 0, 40), (17, 9, 0, 16), (25, 17, 0, 0), (25, 17, 0, 0)] := by decide +kernel

/-- **The generated query says the same.** -/
theorem generated_tallies : [0, 1, 2, 3, 4, 5].map (tallies gate (fun n s => (anyGated.L n s).toRef) domain) =
    [0, 1, 2, 3, 4, 5].map (tallies gate (gate.ask unknown) domain) := by decide +kernel

/-- **For every number, not only for those of the list**: fuel `d + 2` is enough. -/
theorem gate_unknown {σ : KicsLean.Valuation} (hσ : KicsLean.Coherent σ) {d : Nat}
    (hd : KicsLean.N.L.decode (σ (.prog [0])) = some d) {n : Nat} (hn : d + 2 ≤ n) :
    KicsLean.Bool.L.sem σ (gate.ask unknown n Supply.root) = KicsLean.Bool.L.sem σ (gate.ask (num d) 1 Supply.root) :=
  gate.unknown_same hσ hd hn (Nat.le_refl 1)

/-! ## The controls -/

/-- `both` at 0 without the match on its answer, which is an unknown bit. -/
def openAnswer : KicsLean.Refining Bit := ⟨fun n s => bothT.run n (num 0) (Supply.site 0 s) (one .true), fun _ h =>
  run_mono h _ _ _ _ _ fun _ => KicsLean.Bool.L.Approx.refl _⟩

/-- **The premise that fails without the match**: the runtime counts both assignments as `false`, and one of them is `true`. -/
theorem open_refused : ¬ REP96.Setting (two.world 0) REP31.bit openAnswer (two.ways 0) := fun h =>
  absurd (REP114.lower_count h 1 200 false) (by decide +kernel)

/-- **A cut isn't a failure.** At fuel 0 the assignment is cut that gives `true`. -/
theorem cut_refused : ¬ ∀ x, REP107.meaning (gate.known 1) 0 x = .cut → REP107.Never (gate.world 1) (gate.known 1) x := fun h => by
  have : (REP41.all (REP51.record (gate.world 1))).any (fun x =>
      decide (REP107.meaning (gate.known 1) 0 x = .cut ∧ gate.at' 1 x = some true)) = true := by decide +kernel
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp this
  obtain ⟨hc, ht⟩ := of_decide_eq_true hx
  exact nomatch ht.symm.trans ((gate.fails_iff 1 x).mp (h x hc))

/-- **The list is part of the claim.** One more number has one more solution. -/
theorem outside : gate.total domain true = 4 ∧ gate.total [0, 1, 2, 3, 4] true = 5 := by decide +kernel

/-- **An unknown number fits no list of finite types.** -/
example (W : REP51.World) : ¬ ∀ n, REP59.Typed W (downAsk.ask unknown n Supply.root) := no_world W

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP168.Ask.setting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.setting
/-- info: 'Cleap.REP168.Ask.cut_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.cut_free
/-- info: 'Cleap.REP168.Ask.unknown_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.unknown_same
/-- info: 'Cleap.REP168.Ask.total_between' does not depend on any axioms -/
#guard_msgs in #print axioms Ask.total_between
/-- info: 'Cleap.REP168.no_world' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_world
/-- info: 'Cleap.Tests.REP168Client.text_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms text_counts
/-- info: 'Cleap.Tests.REP168Client.unknown_tallies' depends on axioms: [propext] -/
#guard_msgs in #print axioms unknown_tallies
/-- info: 'Cleap.Tests.REP168Client.open_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms open_refused

end Cleap.Tests.REP168Client
