import Cleap.Bridge.REP99Labels
import Cleap.Tests.REP18Open

/-!
# Cleap.Tests.REP99Pieces: pieces and environments, with labels of their own or not (step REP99)

doc/TASK-LEAN-AFTER-976.md (#1017); results in doc/reports/REPORT-REP99.md. This module uses
`Cleap.Bridge.REP99Labels` as another study would. The environment takes labels below 10, a piece those from 10 on.

* **`supplied`** (an importing client): whoever writes the environment and the piece, the two ranges are enough, also
  after programs are put in for names, and a run tells whose choice it shows.
* The cases of the brief: `private_toss`, `alias`, `repeated_run`, `same_number`.
* What is no discipline: `distinct_each` (different labels within each piece), `copies` (they don't stay different),
  `code_outside` (code that the environment supplies), and `never_run` (the text can say too much).
* Labels as they are, or renamed: `moved_alone`, `moved_both`, `not_back`. `every_client`: two pieces that have the
  label of the environment, decided for all clients by one test.
-/

namespace Cleap.Tests.REP99Pieces

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Supplied
open Cleap.Tests.TraceCount (Bit)
open Cleap.Tests.REP5Independent (not_agree)
open Cleap.Tests.REP18Open (Piece x toss inEnv alone)

abbrev low (i : Nat) : Bool := decide (i < 10)
abbrev high (i : Nat) : Bool := !low i

/-! ## The discipline -/

/-- **Two ranges.** `d` and `e` are supplied separately, and each is checked alone. The piece has no label of the
environment, before and after programs of its range are put in for its names. In every run with a client `t` that makes
no choice, a label below 10 is one of `d`, and any other is one of `e`. -/
theorem supplied {c a b : Ty} {d : Tm [] c} {e : Tm [.shared c] a} (hd : Within low d = true)
    (he : Within high e = true) (t : Tm [.code a, .shared c] b) (ht : labels t = []) :
    (∀ k, Tm.Avoids k d = false → Tm.Avoids k e = true) ∧
    (∀ {Δ : Ctx} (σ : Filling [.shared c] Δ), (∀ c x, Within high (σ c x) = true) →
      ∀ k, Tm.Avoids k d = false → Tm.Avoids k (fill σ e) = true) ∧
    ∀ ks v log rest, outcome (run (.letS d (.letN e t)) ks) = .ok v log rest →
      ∀ ev ∈ log, if ev.site < 10 then ev.site ∈ labels d else ev.site ∈ labels e := by
  have apart : ∀ i, low i = true → high i = false := fun i h => by unfold high; rw [h]; rfl
  refine ⟨within_avoids apart hd he, fun σ hσ => within_avoids apart hd (fill_within he hσ),
    fun ks v log rest h ev hm => ?_⟩
  have s := seen_in_text (.letS d (.letN e t)) ks
  rw [h] at s
  have s : ev.site ∈ labels d ++ (labels e ++ labels t) := s ev hm
  rw [ht, List.append_nil, List.mem_append] at s
  split
  · rename_i lt
    refine s.resolve_right fun h => ?_
    have := within_iff.mp he _ h
    rw [high, low, decide_eq_true lt] at this
    exact nomatch this
  · rename_i ge
    exact s.resolve_left fun h => ge (of_decide_eq_true (within_iff.mp hd _ h))

/-! ## The cases of the brief -/

/-- A coin of the piece's own. -/
abbrev coin {Γ : Ctx} : Tm Γ Bit := .choice 11 (.lit false) (.lit true)

/-- **A private toss**: with a label of its own range it is told from the environment's. With the environment's label it
isn't, and the check refuses it. -/
theorem private_toss : Within low (toss (Γ := [])) = true ∧ Within high (coin (Γ := [.shared Bit])) = true ∧
    Within high (toss (Γ := [.shared Bit])) = false ∧ Tm.Avoids 1 (toss (Γ := [.shared Bit])) = false ∧
    outcome (run (inEnv toss coin (.pair (.var (.there .here)) (.var .here))) [true, false]) =
      .ok (true, false) [⟨1, true⟩, ⟨11, false⟩] [] := by decide

/-- **An alias** of the environment has no label, and is in every region. Its run shows the environment's label, since
it is the environment's choice. -/
theorem alias : labels x = [] ∧ (∀ S, Within S x = true) ∧ outcome (run (.letS toss x) []) = .need 1 :=
  ⟨rfl, fun _ => rfl, by decide⟩

/-- **A piece that runs twice** shows its label twice. It is in the text once, and in one region. -/
theorem repeated_run : let p : Tm [] (.pair Bit Bit) := .letN coin (.pair (.call .here) (.call .here))
    labels p = [11] ∧ Within high p = true ∧
      outcome (run p [true, false]) = .ok (true, false) [⟨11, true⟩, ⟨11, false⟩] [] := by decide

/-- **Two choices with one number** in a piece do no harm to the environment. -/
theorem same_number : let e : Piece := .ite coin x coin
    labels e = [11, 11] ∧ ¬ (labels e).Nodup ∧ Within high e = true := by decide

/-! ## What is no discipline -/

/-- **Different labels within each piece** say nothing about two pieces. Both have only one choice here, and it is the
same number. Then a run can't tell the piece's coin from the environment's (step REP18). -/
theorem distinct_each : (labels (toss (Γ := []))).Nodup ∧ (labels (toss (Γ := [.shared Bit]))).Nodup ∧
    Tm.Avoids 1 (toss (Γ := [])) = false ∧ Tm.Avoids 1 (toss (Γ := [.shared Bit])) = false ∧
    Agree (.letS toss x) (.letS toss toss) := ⟨by decide, by decide, by decide, by decide, alone⟩

/-- A coin for the one name. -/
abbrev coins (b : Bind) (h : b.ty = Bit) : Filling [b] [] := fun
  | _, .here => h ▸ coin

/-- **Nor do they stay different.** A copy at each use has the label twice, and the region is the same. For a shared
name the result isn't the program with the name either: one coin becomes two. -/
theorem copies : let t : Tm [.shared Bit] (.pair Bit Bit) := .pair (.var .here) (.var .here)
    (labels (.letS coin t)).Nodup ∧ labels (fill (coins (.shared Bit) rfl) t) = [11, 11] ∧
      Within high (fill (coins (.shared Bit) rfl) t) = true ∧
      ¬ Agree (.letS coin t) (fill (coins (.shared Bit) rfl) t) :=
  ⟨by decide, by decide, by decide, not_agree [false] (by decide)⟩

/-- **Code from outside.** The text of the piece has no label, and its run shows label 1. So for a name of code the
check has to include the code. -/
theorem code_outside : let e : Tm [.code Bit] Bit := .call .here
    Tm.Avoids 1 e = true ∧ outcome (run (.letN toss e) []) = .need 1 ∧
      Tm.Avoids 1 (.letN toss e : Tm [] Bit) = false := by decide

/-- **The text can say too much**: a coin that nobody runs is in it, and no run shows it. -/
theorem never_run : let e : Tm [] Bit := .letN toss (.lit false)
    Tm.Avoids 1 e = false ∧ Agree e (.lit false) := ⟨by decide, agree_of_bound 0 (by decide)⟩

/-! ## Labels as they are, or renamed -/

/-- **One side moved** is a different observation: a client sees labels. -/
theorem moved_alone : ¬ Agree (.letS toss toss) (.letS toss (apart 10 toss)) := not_agree [] (by decide)

/-- **Both sides renamed alike** is the same observation, if no two labels become one (step REP20). -/
theorem moved_both {a : Ty} (e e' : Tm [] a) : Agree (apart 10 e) (apart 10 e') ↔ Agree e e' :=
  See.relabel_agree fun h => Nat.add_right_cancel h

/-- **Moving the pieces only** can tell more than the labels as they are. `x` and a coin with its label agree, and after
the move they don't. So `of_apart` has no converse, for one client. -/
theorem not_back : Agree (inEnv toss x askY) (inEnv toss toss askY) ∧
    ¬ Agree (inEnv toss (apart 10 x) askY) (inEnv toss (apart 10 toss) askY) :=
  ⟨agree_of_bound 1 (by decide), not_agree [] (by decide)⟩

/-- Two pieces with the label 1, which can be the environment's: a coin, and the same after a coin that is thrown away
if `x` is asked for first. -/
abbrev early : Piece := .ite x toss toss
abbrev late : Piece := .ite x (.ite toss (.lit false) (.lit true)) toss

/-- **All environments and clients, by one test**, though the pieces may have the environment's label. -/
theorem every_client (d : Tm [] Bit) {b : Ty} (t : Tm [.code Bit, .shared Bit] b) :
    Agree (.letS d (.letN early t)) (.letS d (.letN late t)) :=
  ((one_test_next early late).mp (agree_of_bound 2 (by decide))).2 d t

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP99Pieces.supplied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms supplied
/-- info: 'Cleap.Trace.Obs.Supplied.regions_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms regions_iff
/-- info: 'Cleap.Trace.Obs.Supplied.seen_in_text' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seen_in_text
/-- info: 'Cleap.Trace.Obs.Supplied.one_test_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_test_next
/-- info: 'Cleap.Trace.Obs.Supplied.of_apart_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms of_apart_code

end Cleap.Tests.REP99Pieces
