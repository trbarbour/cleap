import Cleap.Tests.REP70Two

/-!
# Cleap.Tests.REP70Reruns: runs of the piece in place of other tests (step REP70)

doc/TASK-LEAN-AFTER-811.md; results in doc/reports/REPORT-REP70.md. A client may run the piece twice. The candidates
are the 34 orders of some of `x₁`, `x₂` and at most two runs, each field at most once.

* **`least_nine`**: also with these tests no fewer than nine decide.
* `environments_stay`: `x₁` alone and `x₂` alone are needed, however many runs there are among these tests.

Ten are enough (`least_ten` in `Cleap/Tests/REP70Two.lean`). Whether nine are is open. `nine` is a set that hits all the
groups known here, and `scripts/rep70/two.py` finds no two small programs that it misses.
-/

namespace Cleap.Tests.REP70Reruns

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.Uses
open Cleap.Trace.Obs.FieldsEnv (Shape allRuns allRuns_honest demands_run)
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP27Env (Piece x₁ x₂ toss thenDo waits oneCoin c)
open Cleap.Tests.REP70Two

/-- The environment, and two runs of the piece. -/
abbrev Runs : Ty := .pair Bits (.pair Bit Bit)
def runs (d : Tm [] Bits) (e : Piece) : Tm [] Runs :=
  .letS d (.letN e (.pair (.var (.there .here)) (.pair (.call .here) (.call .here))))

abbrev a : Leaf Runs := .fst f₁
abbrev b : Leaf Runs := .fst f₂
abbrev r : Leaf Runs := .snd (.fst .bit)
abbrev s : Leaf Runs := .snd (.snd .bit)

/-- What a test asks for, in this order. The first run is `r`, and the second one `s`. -/
abbrev Word : Type := List (Leaf Runs)

def candidates : List Word := (seqs [a, b, r, s] 4).filter fun w =>
  !w.isEmpty && (!decide (s ∈ w) || decide (r ∈ w.takeWhile fun l => !decide (l = s)))

example : candidates.length = 34 ∧ (candidates.filter fun w => !decide (s ∈ w)).length = 15 := by decide +kernel

/-- The two programs agree in this test. -/
def Same (d d' : Tm [] Bits) (e e' : Piece) (w : Word) : Prop := ∀ ks,
  LikeLog (placeOf (runs d e)) (placeOf (runs d' e')) (demands w (copy (runs d e) 0 []) [] ks)
    (demands w (copy (runs d' e') 0 []) [] ks)

/-- It's the agreement of two clients that run the piece at each use. -/
theorem same_client {d d' : Tm [] Bits} {e e' : Piece} {l : Leaf Runs} {ls : Word} :
    Agree (.letS (runs d e) (tup l ls)) (.letS (runs d' e') (tup l ls)) ↔ Same d d' e e' (l :: ls) :=
  PairEnv.test_iff_demands

/-- The check, by comparing two finite trees. -/
def same (d d' : Tm [] Bits) (e e' : Piece) (w : Word) : Bool :=
  Shape.like (placeOf (runs d e)) (placeOf (runs d' e')) (fun _ _ => true)
    (allRuns w (copy (runs d e) 0 []) []) (allRuns w (copy (runs d' e') 0 []) [])

theorem same_iff {d d' : Tm [] Bits} {e e' : Piece} {w : Word} : same d d' e e' w = true ↔ Same d d' e e' w := by
  refine (Shape.like_iff (P := placeOf (runs d e)) (P' := placeOf (runs d' e')) (allRuns_honest w _ [])
    (allRuns_honest w _ []) rfl).trans (forall_congr' fun ks => ?_)
  rw [demands_run, demands_run]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => rfl⟩⟩

/-- **A set decides**: programs that agree in its tests agree in all 34. -/
def Decides (S : List Word) : Prop := ∀ (d d' : Tm [] Bits) (e e' : Piece),
  (∀ w ∈ S, Same d d' e e' w) → ∀ w ∈ candidates, Same d d' e e' w

/-- Only the tests of `g` tell the two programs apart. -/
def onlyBy (g : List Word) (d d' : Tm [] Bits) (e e' : Piece) : Bool :=
  candidates.all fun w => same d d' e e' w == !decide (w ∈ g)

/-- **So a set that decides has a test of `g`.** -/
theorem one_of {g : List Word} {d d' : Tm [] Bits} {e e' : Piece} (h : onlyBy g d d' e e' = true)
    (hg : candidates.any fun w => decide (w ∈ g)) {S : List Word} (hS : ∀ w ∈ S, w ∈ candidates) (hd : Decides S) :
    ∃ w ∈ S, w ∈ g := by
  have h : ∀ w ∈ candidates, (Same d d' e e' w ↔ w ∉ g) := fun w hw => by
    rw [← same_iff, eq_of_beq (List.all_eq_true.mp h w hw), Bool.not_eq_true', decide_eq_false_iff_not]
  refine Decidable.byContradiction fun hn => ?_
  obtain ⟨w, hw, hwg⟩ := List.any_eq_true.mp hg
  exact (h w hw).mp (hd d d' e e' (fun v hv => (h v (hS v hv)).mpr fun hm => hn ⟨v, hv, hm⟩) w hw)
    (of_decide_eq_true hwg)

/-! ## The groups -/

/-- Members of lists that have nothing in common, one of each. -/
theorem picks {S : List Word} : ∀ {gs : List (List Word)}, gs.Pairwise (fun g g' => ∀ w ∈ g, w ∉ g') →
    (∀ g ∈ gs, ∃ w ∈ S, w ∈ g) →
    ∃ ws : List Word, ws.Nodup ∧ ws.length = gs.length ∧ (∀ w ∈ ws, w ∈ S) ∧ ∀ w ∈ ws, ∃ g ∈ gs, w ∈ g
  | [], _, _ => ⟨[], .nil, rfl, fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | g :: gs, hp, h => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hp
    obtain ⟨ws, n, l, i, o⟩ := picks h₂ fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨w, hw, hg⟩ := h g List.mem_cons_self
    refine ⟨w :: ws, List.nodup_cons.mpr ⟨fun hm => ?_, n⟩, congrArg (· + 1) l, List.forall_mem_cons.mpr ⟨hw, i⟩,
      List.forall_mem_cons.mpr ⟨⟨g, List.mem_cons_self, hg⟩, fun v hv => ?_⟩⟩
    · obtain ⟨g', hg', hm'⟩ := o w hm
      exact h₁ g' hg' w hg hm'
    · obtain ⟨g', hg', hm'⟩ := o v hv
      exact ⟨g', List.mem_cons_of_mem _ hg', hm'⟩

def joined_ab : List Word := [[a, b], [a, b, r], [a, b, r, s]]
def joined_ba : List Word := [[b, a], [b, a, r], [b, a, r, s]]
def result : List Word := [[r], [r, s]]
def around_ab : List Word := [[a, r, b], [a, r, b, s], [a, r, s, b]]
def around_ba : List Word := [[b, r, a], [b, r, a, s], [b, r, s, a]]
def then_a : List Word := [[r, a], [r, a, s], [r, s, a], [r, a, b], [r, b, a], [r, a, b, s], [r, b, a, s], [r, a, s, b],
  [r, b, s, a], [r, s, a, b], [r, s, b, a]]
def then_b : List Word := [[r, b], [r, b, s], [r, s, b], [r, a, b], [r, b, a], [r, a, b, s], [r, b, a, s], [r, a, s, b],
  [r, b, s, a], [r, s, a, b], [r, s, b, a]]
/-- One field, on either side of one run or two. -/
def one_field : List Word :=
  [[a, r], [b, r], [r, a], [r, b], [a, r, s], [b, r, s], [r, a, s], [r, b, s], [r, s, a], [r, s, b]]

section Groups

variable {S : List Word} (hS : ∀ w ∈ S, w ∈ candidates) (hd : Decides S)

include hS hd

theorem in_a : ∃ w ∈ S, w ∈ [[a]] := one_of (d := .letS toss (.pair (.lit true) (waits c)))
  (d' := .letS toss (.pair (waits c) (waits c))) (e := waits x₂) (e' := waits x₂)
  (by decide +kernel) (by decide +kernel) hS hd
theorem in_b : ∃ w ∈ S, w ∈ [[b]] := one_of (d := .letS toss (.pair (waits c) (.lit true)))
  (d' := .letS toss (.pair (waits c) (waits c))) (e := waits x₁) (e' := waits x₁)
  (by decide +kernel) (by decide +kernel) hS hd

theorem in_joined_ba : ∃ w ∈ S, w ∈ joined_ba := one_of (d := coins showsSecond (waits c₀))
  (d' := coins showsThird (waits c₀)) (e := thenDo x₂ (thenDo toss x₁)) (e' := thenDo x₂ (thenDo x₁ (thenDo toss x₁)))
  (by decide +kernel) (by decide +kernel) hS hd
theorem in_joined_ab : ∃ w ∈ S, w ∈ joined_ab := one_of (d := coins (waits c₀) showsSecond)
  (d' := coins (waits c₀) showsThird) (e := thenDo x₁ (thenDo toss x₂)) (e' := thenDo x₁ (thenDo x₂ (thenDo toss x₂)))
  (by decide +kernel) (by decide +kernel) hS hd

theorem in_result : ∃ w ∈ S, w ∈ result := one_of (d := oneCoin c c) (d' := oneCoin c c)
  (e := thenDo x₁ (.lit false)) (e' := .lit false) (by decide +kernel) (by decide +kernel) hS hd

theorem in_around_ab : ∃ w ∈ S, w ∈ around_ab := one_of (d := .pair (waits toss) toss) (d' := .pair (waits toss) toss)
  (e := thenDo x₁ (thenDo x₂ (thenDo toss (.lit false)))) (e' := thenDo toss (thenDo x₂ (thenDo x₁ (.lit false))))
  (by decide +kernel) (by decide +kernel) hS hd
theorem in_around_ba : ∃ w ∈ S, w ∈ around_ba := one_of (d := .pair toss (waits toss)) (d' := .pair toss (waits toss))
  (e := thenDo x₂ (thenDo x₁ (thenDo toss (.lit false)))) (e' := thenDo toss (thenDo x₁ (thenDo x₂ (.lit false))))
  (by decide +kernel) (by decide +kernel) hS hd

theorem in_then_b : ∃ w ∈ S, w ∈ then_b := one_of (d := oneCoin (waits c) c) (d' := oneCoin (waits c) c)
  (e := thenDo x₁ (thenDo toss (.lit false))) (e' := thenDo toss (thenDo x₁ (.lit false)))
  (by decide +kernel) (by decide +kernel) hS hd
theorem in_then_a : ∃ w ∈ S, w ∈ then_a := one_of (d := oneCoin c (waits c)) (d' := oneCoin c (waits c))
  (e := thenDo x₂ (thenDo toss (.lit false))) (e' := thenDo toss (thenDo x₂ (.lit false)))
  (by decide +kernel) (by decide +kernel) hS hd

/-- One piece asks for `x₁` and the other for `x₂`. Each waits for a coin of its own, and shows nothing. -/
theorem in_one_field : ∃ w ∈ S, w ∈ one_field := one_of (d := .pair (waits toss) (waits toss))
  (d' := .pair (waits toss) (waits toss)) (e := waits x₁) (e' := waits x₂)
  (by decide +kernel) (by decide +kernel) hS hd

/-- **The fields alone can't be left out**, whatever runs of the piece are asked for. -/
theorem environments_stay : [a] ∈ S ∧ [b] ∈ S := by
  obtain ⟨_, h₁, e₁⟩ := in_a hS hd
  obtain ⟨_, h₂, e₂⟩ := in_b hS hd
  exact ⟨List.mem_singleton.mp e₁ ▸ h₁, List.mem_singleton.mp e₂ ▸ h₂⟩

/-- **No fewer than nine tests decide**, of all 34. Seven groups have nothing in common. The other three have no test in
all of them, so they need two more. -/
theorem least_nine : 9 ≤ S.length := by
  have go : ∀ g g' : List Word, (∃ w ∈ S, w ∈ g) → (∃ w ∈ S, w ∈ g') →
      List.Pairwise (fun g g' => ∀ w ∈ g, w ∉ g')
        [g, g', [[a]], [[b]], joined_ab, joined_ba, result, around_ab, around_ba] → 9 ≤ S.length := by
    intro g g' h h' hp
    obtain ⟨ws, n, l, i, _⟩ := picks hp fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h
      · exact h'
      · exact in_a hS hd
      · exact in_b hS hd
      · exact in_joined_ab hS hd
      · exact in_joined_ba hS hd
      · exact in_result hS hd
      · exact in_around_ab hS hd
      · exact in_around_ba hS hd
    exact Nat.le_trans (Nat.le_of_eq l.symm) (length_le_of_nodup n i)
  -- A test with one field is in one of the last two groups at most, and the other group needs one more.
  obtain ⟨w, hw, hm⟩ := in_one_field hS hd
  by_cases hb : w ∈ then_b
  · exact go (one_field.filter fun w => decide (w ∈ then_b)) then_a
      ⟨w, hw, List.mem_filter.mpr ⟨hm, decide_eq_true hb⟩⟩ (in_then_a hS hd) (by decide +kernel)
  · exact go (one_field.filter fun w => !decide (w ∈ then_b)) then_b
      ⟨w, hw, List.mem_filter.mpr ⟨hm, by rw [decide_eq_false hb]; rfl⟩⟩ (in_then_b hS hd) (by decide +kernel)

end Groups

/-- Nine tests that hit every group known here. Whether they decide is open. -/
def nine : List Word := [[a], [b], [a, b], [b, a, r], [a, r], [a, r, b], [b, r, a], [r, a, b], [r, s]]

example : nine.length = 9 ∧ (∀ w ∈ nine, w ∈ candidates) ∧ ∀ g ∈ [[[a]], [[b]], joined_ab, joined_ba, result, around_ab,
    around_ba, then_a, then_b, one_field], ∃ w ∈ nine, w ∈ g := by decide +kernel

/-- info: 'Cleap.Tests.REP70Reruns.least_nine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least_nine

end Cleap.Tests.REP70Reruns
