import Cleap.Bridge.REP87Programs
import Cleap.Tests.REP80Decide

/-!
# Cleap.Tests.REP87Mutual: nine tests where the first field settles the second one (step REP87)

Brief REP87 of the work packages after #928 (#976); results in doc/reports/REPORT-REP87.md. Step REP80 left one case
open: `x₂` waits at the start, but never after a run of `x₁` (`Remaining`).

* **`mutual_decide`**: nine tests decide if each field settles the other one, whatever the pieces are.
* **`places_decide`**: nine tests decide, in every environment, if the pieces have no place of the environment.
* `settled_decide`: all cases that are proved, together. **`Shared`** is what is left, and `shared_iff` says so.
* Examples: one coin twice, two functions of one draw, hidden choices with fixed values, tosses around each read.
-/

namespace Cleap.Tests.REP87Mutual

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv.Nine (Leaves₂ Mutual₂ Apart₂ OwnPlaces Dem word mutual_env apart_env one_env)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₁ x₂ toss thenDo waits oneCoin c)
open Cleap.Tests.REP70Two (coins c₀ c₁ c₂)
open Cleap.Tests.REP70Reruns
open Cleap.Tests.REP80Decide

/-! ## Nine tests decide -/

section Decide

variable {d d' : Tm [] Bits} {e e' : Piece}

/-- **Nine tests decide every client of either kind if each field settles the other one.** -/
theorem mutual_decide (m : Mutual₂ d) (h : ∀ w ∈ nine, Same d d' e e' w) : Same₂ d d' e e' :=
  have ⟨hy, hby⟩ := mutual_env m (in_one h)
  decide_of h hy hby

/-- What is proved: step REP80's case, and the two of this step. -/
def Settled (d : Tm [] Bits) (e e' : Piece) : Prop := Leaves₂ d ∨ Mutual₂ d ∨ Apart₂ d e e'

theorem settled_one (s : Settled d e e')
    (h : ∀ ds ∈ FieldsEnv.Nine.nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) :
    Same d d e e' [r] ∧ Same d d e e' [b, r] :=
  s.elim (one_env · h) fun s => s.elim (mutual_env · h) (apart_env · h)

theorem settled_decide (s : Settled d e e') (h : ∀ w ∈ nine, Same d d' e e' w) : Same₂ d d' e e' :=
  have ⟨hy, hby⟩ := settled_one s (in_one h)
  decide_of h hy hby

/-- **Nine tests decide, in every environment, if the two pieces have no place of the first environment.** -/
theorem places_decide (o : OwnPlaces d e e') (h : ∀ w ∈ nine, Same d d' e e' w) : Same₂ d d' e e' :=
  settled_decide (o.cases.imp id .inr) h

/-- Agreement in the nine is then agreement in all 34. -/
theorem places_all (o : OwnPlaces d e e') : (∀ w ∈ nine, Same d d' e e' w) ↔ ∀ w ∈ candidates, Same d d' e e' w :=
  ⟨fun h => all_decide.mpr (places_decide o h),
    fun h w hw => h w ((by decide +kernel : ∀ w ∈ nine, w ∈ candidates) w hw)⟩

end Decide

/-! ## What is left -/

/-- **The lemma that is still open.** `x₂` waits at the start and never after a run of `x₁`, some run of `x₂` leaves a
choice in `x₁`, and the choice that `x₂` begins with is at a place that a piece has as well. -/
def Shared : Prop := ∀ (d : Tm [] Bits) (e e' : Piece), ¬ Settled d e e' →
  (∀ ds ∈ FieldsEnv.Nine.nine, .res ∈ ds → Same d d e e' (word [false, true] ds)) →
  Same d d e e' [r] ∧ Same d d e e' [b, r]

/-- **Nine tests decide, without a condition, exactly if this lemma holds.** -/
theorem shared_iff : Shared ↔
    ∀ (d d' : Tm [] Bits) (e e' : Piece), (∀ w ∈ nine, Same d d' e e' w) → Same₂ d d' e e' := by
  refine Iff.trans ⟨fun sh d e e' _ h => ?_, fun rem d e e' n h => rem d e e' (fun l => n (.inl l)) h⟩ remaining_iff
  have hd : Decidable (Same d d e e' [r] ∧ Same d d e e' [b, r]) :=
    decidable_of_iff (same d d e e' [r] = true ∧ same d d e e' [b, r] = true) (and_congr same_iff same_iff)
  exact Decidable.byContradiction fun n => n (sh d e e' (fun s => n (settled_one s h)) h)

/-! ## Fields that settle each other -/

/-- Both fields show one coin: two aliases. -/
abbrev alias : Tm [] Bits := oneCoin c c
/-- Two different functions of one shared draw. -/
abbrev opposite : Tm [] Bits := oneCoin c (.ite c (.lit true) (.lit false))
/-- Two functions of two shared draws, which read them in different orders. -/
abbrev crossed : Tm [] Bits := coins (.ite c₀ c₁ (.ite c₁ (.lit true) (.lit false))) (thenDo c₁ c₀)
/-- One shared draw, and no field shows it. -/
abbrev hidden : Tm [] Bits := oneCoin (waits c) (waits c)

theorem mutual_alias : Mutual₂ alias where
  wait | false => ⟨_, rfl⟩ | true => ⟨_, rfl⟩
  settle
    | false, false :: _, _, _, h => by cases h; exact nofun
    | false, true :: _, _, _, h => by cases h; exact nofun
    | true, false :: _, _, _, h => by cases h; exact nofun
    | true, true :: _, _, _, h => by cases h; exact nofun

theorem mutual_opposite : Mutual₂ opposite where
  wait | false => ⟨_, rfl⟩ | true => ⟨_, rfl⟩
  settle
    | false, false :: _, _, _, h => by cases h; exact nofun
    | false, true :: _, _, _, h => by cases h; exact nofun
    | true, false :: _, _, _, h => by cases h; exact nofun
    | true, true :: _, _, _, h => by cases h; exact nofun

theorem mutual_hidden : Mutual₂ hidden where
  wait | false => ⟨_, rfl⟩ | true => ⟨_, rfl⟩
  settle
    | false, false :: _, _, _, h => by cases h; exact nofun
    | false, true :: _, _, _, h => by cases h; exact nofun
    | true, false :: _, _, _, h => by cases h; exact nofun
    | true, true :: _, _, _, h => by cases h; exact nofun

theorem mutual_crossed : Mutual₂ crossed where
  wait | false => ⟨_, rfl⟩ | true => ⟨_, rfl⟩
  settle
    | false, false :: false :: _, _, _, h => by cases h; exact nofun
    | false, false :: true :: _, _, _, h => by cases h; exact nofun
    | false, true :: false :: _, _, _, h => by cases h; exact nofun
    | false, true :: true :: _, _, _, h => by cases h; exact nofun
    | true, false :: false :: _, _, _, h => by cases h; exact nofun
    | true, false :: true :: _, _, _, h => by cases h; exact nofun
    | true, true :: false :: _, _, _, h => by cases h; exact nofun
    | true, true :: true :: _, _, _, h => by cases h; exact nofun

/-- The nine tests, computed. -/
def passes (d : Tm [] Bits) (e e' : Piece) : Bool := nine.all (same d d e e')

theorem mutual_same {d : Tm [] Bits} {e e' : Piece} (m : Mutual₂ d) (h : passes d e e' = true) : Same₂ d d e e' :=
  mutual_decide m fun w hw => same_iff.mp (List.all_eq_true.mp h w hw)

/-- Not. -/
abbrev flip (e : Piece) : Piece := .ite e (.lit true) (.lit false)
/-- A coin of the piece before a read and one after it. -/
abbrev around (e : Piece) : Piece := .ite toss (thenDo e (.ite toss e (.lit true))) (flip e)

/-- **Aliases**: either name does, also with private coins around each read, and with reads of both names. -/
theorem alias_one : Same₂ alias alias x₁ x₂ := mutual_same mutual_alias (by decide +kernel)
theorem alias_around : Same₂ alias alias (around x₁) (around x₂) := mutual_same mutual_alias (by decide +kernel)
theorem alias_mixed : Same₂ alias alias (.ite toss x₁ (thenDo x₂ x₁)) (.ite toss (thenDo x₁ x₂) x₂) :=
  mutual_same mutual_alias (by decide +kernel)

/-- **Different functions of one draw**: the one is the other one's opposite. -/
theorem opposite_around : Same₂ opposite opposite (around x₂) (around (flip x₁)) :=
  mutual_same mutual_opposite (by decide +kernel)
theorem crossed_twice : Same₂ crossed crossed (.ite toss (thenDo x₁ x₂) x₁) (.ite toss (thenDo x₁ (thenDo x₂ x₂)) x₁) :=
  mutual_same mutual_crossed (by decide +kernel)

/-- **Hidden choices**: the fields always show `true`, but reading one still makes a client wait. -/
theorem hidden_one : Same₂ hidden hidden (around x₁) (around x₂) := mutual_same mutual_hidden (by decide +kernel)

/-- **A client that imports the theorem**: it runs the piece three times and reads a field in between. -/
def thrice : Tm [.code .bit, .shared Bits] (.pair .bit .bit) :=
  .pair (.ite (.call .here) (.fst (.var (.there .here))) (.call .here))
    (thenDo (.snd (.var (.there .here))) (.call .here))

theorem thrice_same : Agree (.letS alias (.letN (around x₁) thrice)) (.letS alias (.letN (around x₂) thrice)) :=
  alias_around.2 thrice

/-! ## Pieces with places of their own -/

/-- A coin at the place `7`, which no environment here has. -/
abbrev own : Piece := .choice 7 (.lit false) (.lit true)

/-- `x₁` settles `x₂`, but not the other way round: `x₁` shows a draw of its own. -/
abbrev oneWay : Tm [] Bits :=
  .letS toss (.letS toss (.pair (thenDo (.var (.there .here)) (.var .here)) (waits (.var (.there .here)))))

/-- Neither step REP80's case nor the mutual one. -/
theorem oneWay_new : ¬ Leaves₂ oneWay ∧ ¬ Mutual₂ oneWay := by
  constructor
  · rintro (h | ⟨ks, v, D, i, h, hi⟩)
    · exact h _ rfl
    · match ks, h with
      | [false], h => cases h
      | [true], h => cases h
      | false :: false :: ks, h => cases h; cases hi
      | false :: true :: ks, h => cases h; cases hi
      | true :: false :: ks, h => cases h; cases hi
      | true :: true :: ks, h => cases h; cases hi
  · exact fun m => m.settle true [true] _ _ rfl _ rfl

theorem at_one {d : Tm [] Bits} {e e' : Piece} (hd : ∀ p, Tm.Avoids p d = false → p = 1) (h : Tm.Avoids 1 e = true)
    (h' : Tm.Avoids 1 e' = true) : OwnPlaces d e e' := fun p hp => by
  cases hd p hp
  exact ⟨h, h'⟩

theorem oneWay_place (p : Nat) (h : Tm.Avoids p oneWay = false) : p = 1 := by
  by_cases e : 1 = p
  · exact e.symm
  · have n : decide (1 ≠ p) = true := decide_eq_true e
    simp [Tm.Avoids, n] at h

/-- Two pieces that read the fields in different ways, with a coin of their own. -/
theorem oneWay_same : Same₂ oneWay oneWay (.ite own (thenDo x₁ x₂) x₂) (.ite own (thenDo x₁ (.lit true)) x₂) :=
  places_decide (at_one oneWay_place rfl rfl) fun w hw =>
    same_iff.mp ((by decide +kernel : ∀ w ∈ nine, same oneWay oneWay (.ite own (thenDo x₁ x₂) x₂)
      (.ite own (thenDo x₁ (.lit true)) x₂) w = true) w hw)

/-! ## Controls -/

/-- The tests of the nine that tell two pieces apart. -/
def apartIn (d : Tm [] Bits) (e e' : Piece) : List Word := nine.filter fun w => !same d d e e' w

/-- **The second run is needed**: only `yy` sees whether the piece itself reads a field. -/
theorem only_twice : apartIn alias (.lit false) (thenDo x₁ (.lit false)) = [[r, s]] ∧
    apartIn hidden (.lit false) (thenDo x₂ (.lit false)) = [[r, s]] := by decide +kernel

/-- **A field that settles nothing**: with two coins, the two names are not the same. -/
theorem not_alias : apartIn apart x₁ x₂ ≠ [] := by decide +kernel

/-- **A place that is shared.** The coin of the piece is at the place of the draw in `x₂`. Then a toss can pass for the
beginning of `x₂`, and only `yy` tells these two apart. With a coin at a place of its own, `y12` does so as well. -/
theorem collision : apartIn oneWay (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))) = [[r, s]] ∧
    apartIn oneWay (thenDo own (.lit false)) (thenDo x₂ (thenDo own (.lit false))) = [[r, a, b], [r, s]] := by
  decide +kernel

/-- So the pieces of `collision` are outside of what is proved, though the nine tests are right about them. -/
theorem collision_left : ¬ Settled oneWay (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))) := by
  rintro (h | h | ⟨i, p, h, hp, a, _⟩)
  · exact oneWay_new.1 h
  · exact oneWay_new.2 h
  · cases h
    cases hp
    exact nomatch a

/-- info: 'Cleap.Tests.REP87Mutual.mutual_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mutual_decide
/-- info: 'Cleap.Tests.REP87Mutual.places_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms places_decide
/-- info: 'Cleap.Tests.REP87Mutual.shared_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shared_iff

end Cleap.Tests.REP87Mutual
