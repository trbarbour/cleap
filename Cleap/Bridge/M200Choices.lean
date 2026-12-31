import Cleap.Bridge.M180Nearest
import Cleap.Bridge.M183Named

/-!
# Cleap.Bridge.M200Choices: a second change under a first one, over all alternatives of a query with choices (step M200, an experiment)

doc/TASK-LEAN-AFTER-1508.md M200; doc/reports/REPORT-M200.md. The user names one change, input `j` to `b`, and asks how input `i` has to change then. Step M183 answers that for a query without choices, and step M180 answers for a query with choices where nothing else changes. Here the two are one:
step M180's answer about the request in which input `j` is `b`.

* `chosen?`, `chosen_ok`: the answer and its meaning, `Given.Over`. It speaks of the query's own term, and says which alternative has the number.
* `reentered`: **the request written again** with `b` in it gives the same answer from the same evidence.
* `exact_every`: **"exactly" is about every alternative**: none has a nearer number.
* `pair_comm`, `reversed`: a pair of numbers has a result whichever of the two is changed first. So asked the other way round, from the number that came out, the first input never has to change further than it did.
* `now?`: the first change alone may be enough, by an alternative that is named.

**No order between pairs of changes is defined, and the two are never added up**: they may be hours and money. A larger first change can need a larger second one (`worse` in `Cleap.Tests.M200Tests`). No rule, table or command uses this.
-/

namespace Cleap.Bridge.M200Choices

open Cleap.Source (Ctx Ty Tm Env Total Derives)
open Cleap.Bridge.M98Source (Side)
open Cleap.Bridge.M50Numbers (Nums Reads)
open Cleap.Bridge.M148Short (inputs)
open Cleap.Bridge.M157Reached (put)
open Cleap.Bridge.M163Plan (eval)
open Cleap.Bridge.M167Repair (Far Works Found isNumber)
open Cleap.Bridge.M172Fixed (Given)
open Cleap.Bridge.M178Ways (ways)
open Cleap.Bridge.M180Nearest
open Cleap.Bridge.NegFind.Change (putN reads_put)

inductive Withheld where
  /-- The same input twice, or the first isn't a number. -/
  | first
  | second (w : Refusal)
  deriving DecidableEq, Repr

variable {Γ : Ctx} {ρ : Env Γ} {ns : Nums Γ} {e : Tm Γ .nat} {i : Nat} {side : Side} {fs : List (Option Found)} {plan : Option Plan} {a : Nearest} {g : Given}

/-- **What the answer says**: step M180's statement about input `i`, where input `j` is `b` and all others are as today. -/
def Given.Over (g : Given) (ρ : Env Γ) (e : Tm Γ .nat) (i : Nat) (side : Side) (a : Nearest) : Prop := i ≠ g.j ∧ isNumber Γ g.j = true ∧ a.Means (put ρ g.j g.b) e i side

/-- **The answer**, from one exclusion for each alternative, or none for an open one, and a plan. -/
def chosen? (ns : Nums Γ) (e : Tm Γ .nat) (g : Given) (i : Nat) (side : Side) (fs : List (Option Found)) (plan : Option Plan) : Except Withheld Nearest :=
  if i ≠ g.j ∧ isNumber Γ g.j = true then (nearest? (putN ns g.j g.b) e i side fs plan).mapError .second else .error .first

theorem chosen_split (ha : chosen? ns e g i side fs plan = .ok a) : i ≠ g.j ∧ isNumber Γ g.j = true ∧ nearest? (putN ns g.j g.b) e i side fs plan = .ok a := by
  unfold chosen? at ha
  split at ha
  · rename_i hg
    cases hr : nearest? (putN ns g.j g.b) e i side fs plan with
    | error => rw [hr] at ha; cases ha
    | ok => rw [hr] at ha; cases ha; exact ⟨hg.1, hg.2, rfl⟩
  · cases ha

/-- **What it says holds**, about the query's own term and today's inputs with input `j` at `b`. -/
theorem chosen_ok (h : Reads ρ ns) (ha : chosen? ns e g i side fs plan = .ok a) : Given.Over g ρ e i side a :=
  let ⟨h1, h2, hr⟩ := chosen_split ha
  ⟨h1, h2, nearest_ok (reads_put h g.j g.b) hr⟩

/-- The same from the reading of the request that the plain reply has too. -/
theorem chosen_reading {input : NegTable.Inp Γ} (h : NegFind.Reading input (.any : M33First.Ask .nat) ns none) (ha : chosen? ns e g i side fs plan = .ok a) : Given.Over g (NegTable.Inp.env input) e i side a :=
  chosen_ok h.inputs ha

/-- **Written again**: for any request whose inputs read as today's with `b` for input `j`, the same evidence gives step M180's answer, and that is the same answer. -/
theorem reentered {ρ' : Env Γ} (h : Reads ρ' (putN ns g.j g.b)) (ha : chosen? ns e g i side fs plan = .ok a) : nearest? (putN ns g.j g.b) e i side fs plan = .ok a ∧ a.Means ρ' e i side :=
  let ⟨_, _, hr⟩ := chosen_split ha
  ⟨hr, nearest_ok h hr⟩

/-- **"Exactly" is about every alternative.** The one that is named has a result at `n`, and none has one nearer. -/
theorem exact_every {n w : Nat} (h : Given.Over g ρ e i side (.exactly n w)) : ByWay (put ρ g.j g.b) e i side w n ∧ ∀ b ∈ ways e, ∀ m, Works (put ρ g.j g.b) b i side m → Far side n m :=
  ⟨h.2.2.2, fun b hb m hm => h.2.2.1.2.2 m (works_iff.mpr ⟨b, hb, hm⟩)⟩

/-- For a query without choices it is step M183's statement. -/
theorem without_choice {n w : Nat} (h : Given.Over g ρ e i side (.exactly n w)) : g.Means ρ e i side (.exactly n) := ⟨h.1, h.2.1, h.2.2.1⟩

/-! ## The two changes in either order -/

theorem put_comm : ∀ {Γ : Ctx} (ρ : Env Γ) {i j : Nat} (m b : Nat), i ≠ j → put (put ρ j b) i m = put (put ρ i m) j b
  | [], .nil, _, _, _, _, _ => rfl
  | _ :: _, .cons _ _, 0, 0, _, _, h => absurd rfl h
  | a :: _, .cons _ _, 0, _ + 1, _, _, _ => by cases a <;> rfl
  | a :: _, .cons _ _, _ + 1, 0, _, _, _ => by cases a <;> rfl
  | a :: _, .cons v ρ, i + 1, j + 1, m, b, h => by cases a <;> exact congrArg _ (put_comm ρ m b fun e => h (congrArg _ e))

/-- **Whether a pair of numbers has a result doesn't depend on which input was changed first.** -/
theorem pair_comm (h : i ≠ g.j) (m : Nat) : g.At ρ e i m ↔ Given.At ⟨i, m⟩ ρ e g.j g.b := by
  unfold Given.At
  rw [put_comm ρ m g.b h]

theorem input_other {j : Nat} (b : Nat) (h : i ≠ j) : (inputs (put ρ j b)).getD i 0 = (inputs ρ).getD i 0 := M157Reached.inputs_put ρ j b i h

/-- **Asked the other way round**: `n` came out for input `i` with input `j` at `b`. With input `i` at `n`, the nearest number of input `j` in the direction of `b` is `b` or nearer. -/
theorem reversed {n w k v : Nat} {side' : Side} (h : Given.Over g ρ e i side (.exactly n w)) (hb : Far side' ((inputs ρ).getD g.j 0) g.b) (h' : Given.Over ⟨i, n⟩ ρ e g.j side' (.exactly k v)) : Far side' k g.b := by
  refine h'.2.2.1.2.2 g.b ⟨?_, (pair_comm h.1 n).mp h.2.2.1.2.1.2⟩
  show Far side' ((inputs (put ρ i n)).getD g.j 0) g.b
  rw [input_other n (Ne.symm h.1)]
  exact hb

/-! ## The first change alone -/

/-- Whether alternative `w` has a result by the private numbers `us` after the first change, with input `i` at `m`. -/
def now? (ns : Nums Γ) (e : Tm Γ .nat) (g : Given) (i m w : Nat) (us : List Nat) : Bool := match (ways e)[w]? with
  | some b => M183Named.shows ns b g i m us
  | none => false

theorem now_ok {input : NegTable.Inp Γ} {m w : Nat} {us : List Nat} (h : NegFind.Reading input (.any : M33First.Ask .nat) ns none) (hs : now? ns e g i m w us = true) :
    ∃ b, (ways e)[w]? = some b ∧ g.At (NegTable.Inp.env input) b i m := by
  unfold now? at hs
  split at hs
  · rename_i b hb
    exact ⟨b, hb, M183Named.shows_ok h hs⟩
  · cases hs

/-- So the whole query has one. -/
theorem now_any {w m : Nat} (h : ∃ b, (ways e)[w]? = some b ∧ g.At ρ b i m) : g.At ρ e i m :=
  let ⟨_, hb, h⟩ := h
  M178Ways.yes_iff.mpr ⟨_, List.mem_of_getElem? hb, h⟩

end Cleap.Bridge.M200Choices
