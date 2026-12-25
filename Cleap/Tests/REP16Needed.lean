import Cleap.Bridge.REP16Nested
import Cleap.Tests.REP9Independent

/-!
# Cleap.Tests.REP16Needed: none of the 23 tests can be left out (step REP16.3)

doc/TASK-LEAN-PARALLEL-501.md, REP16. The value is a bit beside a pair of bits. `tight_iff`
(`Cleap/Bridge/REP16Nested.lean`) decides every client of it with 23 sequences of demands. For each of them there are
two programs here that differ in it and agree in the other 22 (`needed`). So no smaller part of the 23 is enough
(`no_part`).

All programs have the form `let p, q, … := coin; (b, c; (x, y))` with all coins at one place: `b` is the first bit, `c`
is what the inner constructor demands, and `x` and `y` are the inner bits. An event says that a coin was tossed and what
it gave, and not which coin it was. The fields demand the same coins in different orders, and the test is the only one
that shows the difference.
-/

namespace Cleap.Tests.REP16Needed

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Seen Cleap.Tests.TraceCount Cleap.Tests.REP9Independent

/-- A bit beside a pair of bits. -/
abbrev Three : Ty := .pair .bit Bits

/-- The outer constructor, the first bit, the inner constructor, and its two bits. -/
abbrev O : Pos Three := .con
abbrev B : Pos Three := .fst .bit
abbrev C : Pos Three := .snd .con
abbrev X : Pos Three := .snd (.fst .bit)
abbrev Y : Pos Three := .snd (.snd .bit)

/-! ## The programs -/

/-- Five shared coins at the place 1. -/
abbrev Coins : Ctx := [.shared Bit, .shared Bit, .shared Bit, .shared Bit, .shared Bit]
abbrev Part : Type := Tm Coins Bit
abbrev p : Part := .var .here
abbrev q : Part := .var (.there .here)
abbrev r : Part := .var (.there (.there .here))
abbrev s : Part := .var (.there (.there (.there .here)))
abbrev t : Part := .var (.there (.there (.there (.there .here))))

def coins {a : Ty} (e : Tm Coins a) : Tm [] a :=
  .letS (coin 1) (.letS (coin 1) (.letS (coin 1) (.letS (coin 1) (.letS (coin 1) e))))

/-- `false`, without a demand. -/
abbrev o : Part := .lit false
/-- Demand the coins in this order and return `false`. -/
def drop : List Part → Part
  | [] => o
  | u :: us => .ite (.ite u o o) (drop us) o
/-- Demand the coins in this order, and go on. -/
def toss (us : List Part) (e : Part) : Part := .ite (drop us) e o
/-- `u` is `true`, and `v` and `w` are `false`. -/
def only (u v w : Part) : Part := .ite u o (.ite v (.ite w (.lit true) o) o)
/-- The coin that comes last: `t`, or `s` if the condition holds. -/
def last (c : Part) : Part := .ite c (toss [s] t) (toss [t] s)

/-- `(b, c; (x, y))`. The bit of `c` is always `false`. -/
def triple (b c x y : Part) : Tm Coins Three := .pair b (.ite c (.pair x y) (.pair o o))
def prog (b c x y : Part) : Tm [] Three := coins (triple b c x y)

/-- Demand `u`, and `v` too if `u` is `false`. -/
def also (u v : Part) : Part := .ite u (drop [v]) o

/-- A row: the test, the two programs that only it tells apart, and the number of coins that they can toss. -/
structure Row : Type where
  test : List (Pos Three)
  bound : Nat
  left : Tm [] Three
  right : Tm [] Three

def rows : List Row := [
  ⟨[O], 1, prog (drop [p]) (drop [p]) o o, coins (.ite p (triple o o o o) (triple o o o o))⟩,
  ⟨[B], 1, prog (drop [p]) (drop [p]) o o, prog o (drop [p]) o o⟩,
  ⟨[C], 1, prog (drop [p]) (drop [p]) (drop [p]) (drop [p]), prog (drop [p]) o (drop [p]) (drop [p])⟩,
  ⟨[X], 1, prog (drop [p]) o (drop [p]) (drop [p]), prog (drop [p]) o o (drop [p])⟩,
  ⟨[Y], 1, prog (drop [p]) o (drop [p]) (drop [p]), prog (drop [p]) o (drop [p]) o⟩,
  -- Two demands: the first tosses `q` and `r` in one order or the other, and the second also tosses `p` if `q` is false.
  ⟨[B, C], 3, prog (drop [q, r]) (also q p) (drop [p]) (drop [p]), prog (drop [r, q]) (also q p) (drop [p]) (drop [p])⟩,
  ⟨[C, B], 3, prog (also q p) (drop [q, r]) (drop [p]) (drop [p]), prog (also q p) (drop [r, q]) (drop [p]) (drop [p])⟩,
  ⟨[B, X], 3, prog (drop [q, r]) (drop [q, r]) (also q p) (drop [p]), prog (drop [r, q]) (drop [q, r]) (also q p) (drop [p])⟩,
  ⟨[X, B], 3, prog (also q p) o (drop [q, r]) (drop [p]), prog (also q p) o (drop [r, q]) (drop [p])⟩,
  ⟨[B, Y], 3, prog (drop [q, r]) (drop [q, r]) (drop [p]) (also q p), prog (drop [r, q]) (drop [q, r]) (drop [p]) (also q p)⟩,
  ⟨[Y, B], 3, prog (also q p) o (drop [p]) (drop [q, r]), prog (also q p) o (drop [p]) (drop [r, q])⟩,
  ⟨[X, Y], 3, prog (drop [p]) o (drop [q, r]) (also q p), prog (drop [p]) o (drop [r, q]) (also q p)⟩,
  ⟨[Y, X], 3, prog (drop [p]) o (also q p) (drop [q, r]), prog (drop [p]) o (also q p) (drop [r, q])⟩,
  -- Three demands, without the inner constructor.
  ⟨[X, B, Y], 3, prog (drop [p, q, r]) o (drop [p]) (toss [p, q, r] (only q p r)),
    prog (drop [q, r, p]) o (drop [p]) (toss [p, r, q] (only r p q))⟩,
  ⟨[Y, B, X], 3, prog (drop [p, q, r]) o (toss [p, q, r] (only q p r)) (drop [p]),
    prog (drop [q, r, p]) o (toss [p, r, q] (only r p q)) (drop [p])⟩,
  ⟨[X, Y, B], 3, prog (toss [p, q, r] (only q p r)) o (drop [p]) (drop [p, q, r]),
    prog (toss [p, r, q] (only r p q)) o (drop [p]) (drop [q, r, p])⟩,
  ⟨[Y, X, B], 3, prog (toss [p, q, r] (only q p r)) o (drop [p, q, r]) (drop [p]),
    prog (toss [p, r, q] (only r p q)) o (drop [q, r, p]) (drop [p])⟩,
  ⟨[B, X, Y], 4, prog (drop [p]) (drop [p, q]) (drop [s]) (last p),
    prog (drop [p]) (drop [q, p]) (drop [s]) (last q)⟩,
  ⟨[B, Y, X], 4, prog (drop [p]) (drop [p, q]) (last p) (drop [s]),
    prog (drop [p]) (drop [q, p]) (last q) (drop [s])⟩,
  -- The inner constructor first, then the first bit.
  ⟨[C, B, X], 4, prog (drop [p, q, r]) (drop [p]) (toss [p, q, r] (.ite (only q p r) o (drop [s]))) (drop [p, q, r, s]),
    prog (drop [q, r, p]) (drop [p]) (toss [p, r, q] (.ite (only r p q) o (drop [s]))) (drop [p, r, q, s])⟩,
  ⟨[C, B, Y], 4, prog (drop [p, q, r]) (drop [p]) (drop [p, q, r, s]) (toss [p, q, r] (.ite (only q p r) o (drop [s]))),
    prog (drop [q, r, p]) (drop [p]) (drop [p, r, q, s]) (toss [p, r, q] (.ite (only r p q) o (drop [s])))⟩,
  ⟨[C, B, X, Y], 5, prog (drop [p, q, r]) (drop [p]) (toss [p, q, r] (drop [s]))
      (toss [p, q, r] (last (only q p r))),
    prog (drop [q, r, p]) (drop [p]) (toss [p, r, q] (drop [s]))
      (toss [p, r, q] (last (only r p q)))⟩,
  ⟨[C, B, Y, X], 5, prog (drop [p, q, r]) (drop [p]) (toss [p, q, r] (last (only q p r)))
      (toss [p, q, r] (drop [s])),
    prog (drop [q, r, p]) (drop [p]) (toss [p, r, q] (last (only r p q)))
      (toss [p, r, q] (drop [s]))⟩]

/-! ## The check -/

/-- The two programs agree for the test of a sequence. -/
def AgreeOn (e e' : STm [] Three) : List (Pos Three) → Prop
  | [] => True
  | l :: ls => SAgree (.letS e (stup l ls)) (.letS e' (stup l ls))

/-! A run of a client is slow to compute in the kernel. The reading of the demands is fast, and `asked_iff` says that it
decides the same. -/

/-- What is demanded of the program, read off its lifted value. -/
abbrev reading {a : Ty} (e : STm [] a) (g : List (Pos a)) (ks : List Bool) : Walk (List Bool) :=
  demands (g.map Pos.leaf) (root (Seen.mark e)) [] ks

/-- Two readings have the same outcome, computed. -/
def same (P P' : KicsLean.ID → Option Nat) : Walk (List Bool) → Walk (List Bool) → Bool
  | .ok v D ks, .ok w E js => decide (ks = js) && (decide (v = w) &&
      decide (D.map (decisionView P) = E.map (decisionView P')))
  | .need i, .need j => decide (P i = P' j)
  | _, _ => false

theorem same_iff {P P' : KicsLean.ID → Option Nat} {w w' : Walk (List Bool)} : same P P' w w' = true ↔ LikeLog P P' w w' := by
  cases w <;> cases w' <;> first | exact ⟨nofun, fun h => h.elim⟩ | exact decide_eq_true_iff | skip
  exact Bool.and_eq_true_iff.trans (and_congr decide_eq_true_iff
    (Bool.and_eq_true_iff.trans (and_congr decide_eq_true_iff decide_eq_true_iff)))

def done : Walk (List Bool) → Bool
  | .ok .. => true
  | _ => false

/-- They agree on all lists with at most `d` alternatives, and all runs of that length end. -/
def passes {a : Ty} (d : Nat) (e e' : STm [] a) (g : List (Pos a)) : Bool := (inputs d).all fun ks =>
  same (placeOf (Seen.mark e)) (placeOf (Seen.mark e')) (reading e g ks) (reading e' g ks) &&
    (decide (ks.length < d) || done (reading e g ks))

/-- They don't, by one of these lists. -/
def fails {a : Ty} (d : Nat) (e e' : STm [] a) (g : List (Pos a)) : Bool := (inputs d).any fun ks =>
  !same (placeOf (Seen.mark e)) (placeOf (Seen.mark e')) (reading e g ks) (reading e' g ks)

theorem agree_of_passes {d : Nat} {e e' : STm [] Three} : ∀ {g : List (Pos Three)}, passes d e e' g = true →
    AgreeOn e e' g
  | [], _ => trivial
  | l :: ls, h => by
    refine sagree_of_bound d (List.all_eq_true.mpr fun ks hk => ?_)
    obtain ⟨hs, hd⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h ks hk)
    have h₁ : asked e l ls ks = asked e' l ls ks := asked_iff.mpr (same_iff.mp hs)
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, ?_⟩
    · rw [run_mark, run_mark, mapOut_inj (sflat_inj ls) h₁]
    · refine Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp hd).imp id fun hd => ?_)
      have h₂ := stup_log e l ls ks
      revert h₂ hd
      show done (demands ((l :: ls).map Pos.leaf) _ [] ks) = true → _
      cases run (Seen.mark (.letS e (stup l ls))) ks <;> cases demands ((l :: ls).map Pos.leaf) (root (Seen.mark e)) [] ks <;>
        intro hd h₂ <;> first | exact h₂.elim | rfl | cases hd

theorem not_agree_of_fails {d : Nat} {e e' : STm [] Three} {l : Pos Three} {ls : List (Pos Three)}
    (h : fails d e e' (l :: ls) = true) : ¬ AgreeOn e e' (l :: ls) := fun hA => by
  obtain ⟨ks, _, hk⟩ := List.any_eq_true.mp h
  rw [same_iff.mpr (asked_iff.mp (agree_asked.mp hA ks))] at hk
  cases hk

/-- The row's programs differ in its test and agree in all other tight ones. -/
def Row.check (w : Row) : Bool := !w.test.isEmpty && fails w.bound (up w.left) (up w.right) w.test &&
  (tightSeqs Three).all fun g => decide (g = w.test) || passes w.bound (up w.left) (up w.right) g

theorem rows_checked : rows.all Row.check = true := by decide +kernel

/-- There is a row for each of the tests. -/
theorem rows_cover : ∀ g ∈ tightSeqs Three, ∃ w ∈ rows, w.test = g := by decide +kernel

/-- **Each of the 23 tests is needed**: two programs differ in it and agree in the other 22. -/
theorem needed : ∀ g ∈ tightSeqs Three, ∃ e e' : Tm [] Three, ¬ AgreeOn (up e) (up e') g ∧
    ∀ g' ∈ tightSeqs Three, g' ≠ g → AgreeOn (up e) (up e') g' := by
  intro g hg
  obtain ⟨w, hw, rfl⟩ := rows_cover g hg
  obtain ⟨hf, hp⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows_checked w hw)
  obtain ⟨hn, hf⟩ := Bool.and_eq_true_iff.mp hf
  refine ⟨w.left, w.right, ?_, fun g' hg' hne => ?_⟩
  · revert hn hf
    cases w.test with
    | nil => exact nofun
    | cons l ls => exact fun _ => not_agree_of_fails
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hp g' hg') with h | h
  · exact (hne (of_decide_eq_true h)).elim
  · exact agree_of_passes h

/-- **No smaller part of the 23 decides every client.** This says nothing about families of other clients. -/
theorem no_part (gs : List (List (Pos Three))) (hs : ∀ g ∈ gs, g ∈ tightSeqs Three)
    (h : ∀ e e' : STm [] Three, (∀ g ∈ gs, AgreeOn e e' g) →
      ∀ {b : Ty} (t : STm [.shared Three] b), SAgree (.letS e t) (.letS e' t)) :
    ∀ g ∈ tightSeqs Three, g ∈ gs := by
  intro g hg
  refine Decidable.byContradiction fun hn => ?_
  obtain ⟨e, e', hd, ha⟩ := needed g hg
  cases g with
  | nil => exact hd trivial
  | cons l ls => exact hd (h (up e) (up e') (fun g' hg' => ha g' (hs g' hg') fun e => hn (e ▸ hg')) (stup l ls))

/-- info: 'Cleap.Tests.REP16Needed.needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms needed
/-- info: 'Cleap.Tests.REP16Needed.no_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_part

end Cleap.Tests.REP16Needed
