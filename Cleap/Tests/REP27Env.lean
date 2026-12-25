import Cleap.Bridge.REP27Pair
import Cleap.Tests.REP5Independent

/-!
# Cleap.Tests.REP27Env: controls for an environment that is a pair of bits (step REP27)

doc/TASK-LEAN-AFTER-562.md; results in doc/reports/REPORT-REP27.md. `pair_env_iff` (`Cleap/Bridge/REP27Pair.lean`)
decides every client that shares the result of a piece in one fixed environment, a pair of bits, with eight tests.
Here: none of the eight can be left out (`none_redundant`), asking for each bit alone isn't enough (`not_separately`),
and for an environment of three bits one bit after the result isn't enough (`three_fields`).

Every claim about particular programs is checked by the kernel: runs on finitely many lists of alternatives, at the
end of which every run has ended (`agree_of_bound`).
-/

namespace Cleap.Tests.REP27Env

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.PairEnv
open Cleap.Tests.TraceCount (Bit Bits)
open Cleap.Tests.REP5Independent (not_agree)

/-! ## Pieces and environments -/

/-- A piece: one free name, the pair `p`. -/
abbrev Piece : Type := Tm [.shared Bits] Bit
abbrev x₁ : Piece := .fst (.var .here)
abbrev x₂ : Piece := .snd (.var .here)
/-- A coin. All coins have the same place, so that only their number and order tell. -/
abbrev toss {Γ : Ctx} : Tm Γ Bit := .choice 1 (.lit false) (.lit true)
/-- `c; e`: ask for the bit `c`, and ignore it. -/
abbrev thenDo {Γ : Ctx} (c e : Tm Γ Bit) : Tm Γ Bit := .ite c e e
/-- `true` after the bit `c`: an unused choice. -/
abbrev waits {Γ : Ctx} (c : Tm Γ Bit) : Tm Γ Bit := thenDo c (.lit true)

/-- `let p := d; let y := e; t`. -/
abbrev inEnv {b : Ty} (d : Tm [] Bits) (e : Piece) (t : Tm [.shared .bit, .shared Bits] b) : Tm [] b :=
  .letS d (.letS e t)

/-- Both bits from one coin `c`, and the other way round. -/
def oneCoin (a b : Tm [.shared Bit] Bit) : Tm [] Bits := .letS toss (.pair a b)
abbrev c : Tm [.shared Bit] Bit := .var .here

/-! ## None of the eight can be left out -/

/-- **Only the test at `i` tells these two pieces apart.** -/
def OnlyBy (i : Nat) (d : Tm [] Bits) (e e' : Piece) : Prop :=
  ∀ (j : Nat) (h : j < envTests.length), Agree (inEnv d e envTests[j].2) (inEnv d e' envTests[j].2) ↔ j ≠ i

/-! A run of a client is slow to compute in the kernel. Reading the demands is much faster, and decides the same
(`test_iff_demands`), as in step REP16. -/

/-- What the bits `g` give, read off the lifted value. -/
abbrev reading {a : Ty} (e : Tm [] a) (g : List (Leaf a)) (ks : List Bool) : Walk (List Bool) :=
  demands g (copy e 0 []) [] ks

/-- Two readings have the same outcome, computed. -/
def same (P P' : KicsLean.ID → Option Nat) : Walk (List Bool) → Walk (List Bool) → Bool
  | .ok v D ks, .ok w E js => decide (ks = js) && (decide (v = w) &&
      decide (D.map (decisionView P) = E.map (decisionView P')))
  | .need i, .need j => decide (P i = P' j)
  | _, _ => false

theorem same_iff {P P' : KicsLean.ID → Option Nat} {w w' : Walk (List Bool)} :
    same P P' w w' = true ↔ LikeLog P P' w w' := by
  cases w <;> cases w' <;> first | exact ⟨nofun, fun h => h.elim⟩ | exact decide_eq_true_iff | skip
  exact Bool.and_eq_true_iff.trans (and_congr decide_eq_true_iff
    (Bool.and_eq_true_iff.trans (and_congr decide_eq_true_iff decide_eq_true_iff)))

def done : Walk (List Bool) → Bool
  | .ok .. => true
  | _ => false

/-- The readings agree on all lists of at most `n` alternatives, and all of them have ended by then. -/
def passes {a : Ty} (n : Nat) (e e' : Tm [] a) (g : List (Leaf a)) : Bool := (inputs n).all fun ks =>
  same (placeOf e) (placeOf e') (reading e g ks) (reading e' g ks) &&
    (decide (ks.length < n) || (done (reading e g ks) && done (reading e' g ks)))

/-- They don't, by one of these lists. -/
def fails {a : Ty} (n : Nat) (e e' : Tm [] a) (g : List (Leaf a)) : Bool := (inputs n).any fun ks =>
  !same (placeOf e) (placeOf e') (reading e g ks) (reading e' g ks)

/-- A reading that has ended leaves the rest of a longer list. -/
theorem reading_longer {a : Ty} {e : Tm [] a} {g : List (Leaf a)} {ks r : List Bool} {vs : List Bool}
    {D : KicsLean.DecisionMap} (h : reading e g ks = .ok vs D r) (more : List Bool) :
    reading e g (ks ++ more) = .ok vs D (r ++ more) := by
  obtain ⟨⟨u, rfl, m⟩, _⟩ := demands_ends g _ h
  rw [List.append_assoc]
  exact m _

theorem passes_sound {a : Ty} {n : Nat} {e e' : Tm [] a} {g : List (Leaf a)} (h : passes n e e' g = true)
    (ks : List Bool) : LikeLog (placeOf e) (placeOf e') (reading e g ks) (reading e' g ks) := by
  have key : ∀ ks : List Bool, ks.length ≤ n → _ := fun ks hk =>
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp h ks (mem_inputs hk))
  rcases Nat.le_total ks.length n with hk | hk
  · exact same_iff.mp (key ks hk).1
  · have hl : (ks.take n).length = n := by rw [List.length_take]; exact Nat.min_eq_left hk
    obtain ⟨h₁, h₂⟩ := key (ks.take n) (Nat.le_of_eq hl)
    have h₁ := same_iff.mp h₁
    rcases Bool.or_eq_true_iff.mp h₂ with h₂ | h₂
    · exact absurd (of_decide_eq_true h₂) (by rw [hl]; exact Nat.lt_irrefl n)
    · obtain ⟨d₁, d₂⟩ := Bool.and_eq_true_iff.mp h₂
      cases hr : reading e g (ks.take n) <;> rw [hr] at d₁ h₁ <;> try cases d₁
      cases hr' : reading e' g (ks.take n) <;> rw [hr'] at d₂ h₁ <;> try cases d₂
      have a₁ := reading_longer hr (ks.drop n)
      have a₂ := reading_longer hr' (ks.drop n)
      rw [List.take_append_drop] at a₁ a₂
      rw [a₁, a₂]
      exact ⟨by rw [h₁.1], h₁.2⟩

theorem fails_sound {a : Ty} {n : Nat} {e e' : Tm [] a} {g : List (Leaf a)} (h : fails n e e' g = true) :
    ¬ ∀ ks, LikeLog (placeOf e) (placeOf e') (reading e g ks) (reading e' g ks) := fun hA => by
  obtain ⟨ks, _, hk⟩ := List.any_eq_true.mp h
  rw [same_iff.mpr (hA ks)] at hk
  cases hk

/-- A check of `OnlyBy` on the lists of at most `n` alternatives. -/
def onlyBy (n i : Nat) (d : Tm [] Bits) (e e' : Piece) : Bool :=
  (List.finRange envOrders.length).all fun j =>
    if j.1 = i then fails n (pack d e) (pack d e') envOrders[j] else passes n (pack d e) (pack d e') envOrders[j]

theorem onlyBy_sound {n i : Nat} {d : Tm [] Bits} {e e' : Piece} (h : onlyBy n i d e e' = true) :
    OnlyBy i d e e' := fun j hj => (envTests_order j hj).trans (by
  have h := List.all_eq_true.mp h ⟨j, hj⟩ (List.mem_finRange _)
  dsimp only at h
  by_cases hi : j = i
  · rw [ite_eq_left hi] at h
    exact ⟨fun hA => (fails_sound h hA).elim, fun hn => (hn hi).elim⟩
  · rw [ite_eq_right hi] at h
    exact ⟨fun _ => hi, fun _ => passes_sound h⟩)

/-- **`y`**: both fields are one coin. `x₁; false` against `false`. A client that asks for either field sees no
difference. -/
theorem needs_y : OnlyBy 0 (oneCoin c c) (thenDo x₁ (.lit false)) (.lit false) :=
  onlyBy_sound (n := 1) (by decide +kernel)

/-- **`(y, x₂)`**: asking for `x₁` spends the coin of `x₂`, and `x₁` itself doesn't show which. -/
theorem needs_y_snd : OnlyBy 2 (oneCoin (waits c) c)
    (thenDo x₁ (thenDo toss (.lit false))) (thenDo toss (thenDo x₁ (.lit false))) :=
  onlyBy_sound (n := 3) (by decide +kernel)
/-- **`(y, x₁)`**, the mirror image. -/
theorem needs_y_fst : OnlyBy 1 (oneCoin c (waits c))
    (thenDo x₂ (thenDo toss (.lit false))) (thenDo toss (thenDo x₂ (.lit false))) :=
  onlyBy_sound (n := 3) (by decide +kernel)

/-- **`(x₁, y, x₂)`**: `x₁` waits for a coin of its own. Once it's known, the piece asks for `x₂` first or last. -/
theorem needs_around : OnlyBy 5 (.pair (waits toss) toss)
    (thenDo x₁ (thenDo x₂ (thenDo toss (.lit false)))) (thenDo toss (thenDo x₂ (thenDo x₁ (.lit false)))) :=
  onlyBy_sound (n := 3) (by decide +kernel)
/-- **`(x₂, y, x₁)`**, the mirror image. -/
theorem needs_around' : OnlyBy 6 (.pair toss (waits toss))
    (thenDo x₂ (thenDo x₁ (thenDo toss (.lit false)))) (thenDo toss (thenDo x₁ (thenDo x₂ (.lit false)))) :=
  onlyBy_sound (n := 3) (by decide +kernel)

/-- **`(x₁, y)`**: the bit that is asked for first decides which of the other coins the piece still needs. -/
theorem needs_fst : OnlyBy 3 (.letS toss (.pair (waits c) (thenDo toss (waits c))))
    (thenDo toss (.ite toss (thenDo x₁ (.lit false)) (thenDo x₂ (.lit false))))
    (thenDo x₁ (.ite toss (thenDo toss (.lit false)) (thenDo x₂ (thenDo toss (.lit false))))) :=
  onlyBy_sound (n := 5) (by decide +kernel)
/-- **`(x₂, y)`**, the mirror image. -/
theorem needs_snd : OnlyBy 4 (.letS toss (.pair (thenDo toss (waits c)) (waits c)))
    (thenDo toss (.ite toss (thenDo x₂ (.lit false)) (thenDo x₁ (.lit false))))
    (thenDo x₂ (.ite toss (thenDo toss (.lit false)) (thenDo x₁ (thenDo toss (.lit false))))) :=
  onlyBy_sound (n := 5) (by decide +kernel)

/-- A coin that is the result, and then the bit `e`, ignored. -/
abbrev resultThen (e : Piece) : Piece := .ite toss (thenDo e (.lit false)) (thenDo e (.lit true))

/-- **`(x₁, x₂, y)`**: with both fields known, the result is the coin right after them. -/
theorem needs_both : OnlyBy 7 (.pair (waits toss) (waits toss))
    (thenDo x₁ (.ite toss (thenDo toss (thenDo toss (resultThen x₂)))
      (thenDo toss (thenDo x₂ (resultThen toss)))))
    (thenDo toss (.ite toss (thenDo toss (thenDo x₁ (resultThen x₂)))
      (thenDo x₁ (thenDo x₂ (resultThen toss))))) :=
  onlyBy_sound (n := 6) (by decide +kernel)

/-- **None of the eight tests can be left out**: for each, two pieces that only this test tells apart. -/
theorem none_redundant : ∀ i, i < envTests.length → ∃ d e e', OnlyBy i d e e'
  | 0, _ => ⟨_, _, _, needs_y⟩
  | 1, _ => ⟨_, _, _, needs_y_fst⟩
  | 2, _ => ⟨_, _, _, needs_y_snd⟩
  | 3, _ => ⟨_, _, _, needs_fst⟩
  | 4, _ => ⟨_, _, _, needs_snd⟩
  | 5, _ => ⟨_, _, _, needs_around⟩
  | 6, _ => ⟨_, _, _, needs_around'⟩
  | 7, _ => ⟨_, _, _, needs_both⟩
  | n + 8, h => (Nat.not_lt.mpr (Nat.le_add_left 8 n) h).elim

/-! ## Each bit alone isn't enough -/

/-- A client that asks for one bit only: the result, or a field. -/
def single : List EnvTest := [⟨_, askR⟩, ⟨_, .fst askP⟩, ⟨_, .snd askP⟩]

/-- **An unused field tells two pieces apart.** Both pieces are `false`, and ask for `x₁` and a coin, in one order or
the other. Neither uses `x₂`. Who asks for one bit only sees no difference. Only `x₂` after the result shows whether
its coin was the first or the second (`needs_y_snd`: no other test does). No pieces with a single question do this
(`scripts/rep27/orders.py`). -/
theorem not_separately : ∃ (d : Tm [] Bits) (e e' : Piece),
    (∀ t ∈ single, Agree (inEnv d e t.2) (inEnv d e' t.2)) ∧ ¬ Agree (inEnv d e (.pair askR (.snd askP)))
      (inEnv d e' (.pair askR (.snd askP))) := by
  refine ⟨oneCoin (waits c) c, thenDo x₁ (thenDo toss (.lit false)), thenDo toss (thenDo x₁ (.lit false)), ?_,
    not_agree [false, true] (by decide)⟩
  simp only [single, List.forall_mem_cons]
  exact ⟨agree_of_bound 3 (by decide), agree_of_bound 3 (by decide), agree_of_bound 3 (by decide),
    fun _ h => (List.not_mem_nil h).elim⟩

/-- Nor are all tests of one or two bits: the pieces of `needs_around` pass them all. -/
example : ∃ (d : Tm [] Bits) (e e' : Piece), (∀ j (h : j < envTests.length), j < 5 →
    Agree (inEnv d e envTests[j].2) (inEnv d e' envTests[j].2)) ∧
    ¬ Agree (inEnv d e envTests[5].2) (inEnv d e' envTests[5].2) :=
  ⟨_, _, _, fun j h hj => (needs_around j h).mpr (Nat.ne_of_lt hj), fun hA => (needs_around 5 (by decide)).mp hA rfl⟩

/-! ## The tests in use -/

/-- **In an environment of one coin the two fields are the same**, for every client. -/
theorem same_coin {b : Ty} (t : Tm [.shared .bit, .shared Bits] b) :
    Agree (inEnv (oneCoin c c) x₁ t) (inEnv (oneCoin c c) x₂ t) := by
  refine pair_env_iff.mp ?_ t
  simp only [envTests, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => (List.not_mem_nil h).elim⟩ <;> exact agree_of_bound 1 (by decide)

/-- With two coins they aren't, though the results alone agree. -/
example : Agree (inEnv (.pair toss toss) x₁ askR) (inEnv (.pair toss toss) x₂ askR) ∧
    ¬ Agree (inEnv (.pair toss toss) x₁ (.pair askR (.fst askP)))
      (inEnv (.pair toss toss) x₂ (.pair askR (.fst askP))) :=
  ⟨agree_of_bound 1 (by decide), not_agree [false] (by decide)⟩

/-! ## Three fields -/

abbrev Fields : Ty := .pair Bit Bits
abbrev All : Ty := .pair Fields Bit
abbrev result : Leaf All := .snd .bit

/-- `(c; true, if c then f else g, c; f)` with three coins `c`, `f`, `g`. Once `c` is known, each of the last two fields
is one coin, whatever `c` is. Whether it's the same coin depends on `c`. -/
def threeEnv : Tm [] Fields := .letS toss (.letS toss (.letS toss (
  let c := .var (.there (.there .here))
  let f := .var (.there .here)
  .pair (waits c) (.pair (.ite c (.var .here) f) (thenDo c f)))))
def firstField : Tm [.shared Fields] Bit := .fst (.var .here)
def fieldFirst : Tm [.shared Fields] Bit := thenDo firstField (thenDo toss (.lit false))
def coinFirst : Tm [.shared Fields] Bit := thenDo toss (thenDo firstField (.lit false))

/-- The orders in which at most one field is asked for after the result. -/
def oneAfter : List (List (Leaf All)) :=
  (seqs (Leaf.all All) 4).filter fun g => decide ((g.dropWhile (· ≠ result)).length ≤ 2)

theorem one_after : oneAfter.all (passes 4 (pack threeEnv fieldFirst) (pack threeEnv coinFirst)) = true := by
  decide +kernel

/-- **With three fields, one field after the result isn't enough.** These two pieces agree in every order with at most
one field after the result, and differ in the result, then the second field, then the third. -/
theorem three_fields : (∀ l ls, (l :: ls) ∈ oneAfter →
      Agree (.letS (pack threeEnv fieldFirst) (tup l ls)) (.letS (pack threeEnv coinFirst) (tup l ls))) ∧
    ¬ Agree (.letS (pack threeEnv fieldFirst) (tup result [.fst (.snd (.fst .bit)), .fst (.snd (.snd .bit))]))
      (.letS (pack threeEnv coinFirst) (tup result [.fst (.snd (.fst .bit)), .fst (.snd (.snd .bit))])) :=
  ⟨fun l ls hm => test_of_demands (passes_sound (List.all_eq_true.mp one_after (l :: ls) hm)),
    fun hA => fails_sound (n := 3) (by decide +kernel) (test_iff_demands.mp hA)⟩

/-! ## How many tests -/

/-- Eight of fifteen. -/
example : envTests.length = 8 ∧ (tests (.pair Bits Bit)).length = 15 ∧ oneAfter.length = 47 := by decide +kernel

/-- info: 'Cleap.Trace.Obs.PairEnv.pair_env_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pair_env_iff
/-- info: 'Cleap.Trace.Obs.PairEnv.demands_swap' depends on axioms: [propext] -/
#guard_msgs in #print axioms demands_swap
/-- info: 'Cleap.Tests.REP27Env.none_redundant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms none_redundant
/-- info: 'Cleap.Tests.REP27Env.three_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_fields

end Cleap.Tests.REP27Env
