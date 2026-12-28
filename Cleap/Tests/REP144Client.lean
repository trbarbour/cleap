import Cleap.Bridge.REP144Runs
import Cleap.Tests.REP77Client
import Cleap.Tests.REP144Queries

/-!
# Cleap.Tests.REP144Client: failing paths of texts with unknown pairs (step REP144)

doc/TASK-LEAN-AFTER-1258.md, "REP144"; `Cleap/Bridge/REP144Walk.lean`, `Cleap/Bridge/REP144Runs.lean`;
doc/reports/REPORT-REP144.md. The texts are written in the language of step REP77, where a match on a pair gives names to
its bits.

1. The texts: an indirect clash of projections, the same with a live branch, equalities of whole pairs, a projection taken twice.
2. **Small worlds**: the paths against a list of all inputs.
3. **A cut match and a spent budget**, and what is a failure in them.
4. **A world of 2 ^ 29 assignments**, most of it unread.
5. The controls: a path of a live branch, a cut taken for a failure, entries written one after the other, paths that overlap.
6. Two queries that `@[logic]` generates.
-/

namespace Cleap.Tests.REP144Client

open Cleap.REP31 (bit)
open Cleap.REP41 (Ty Var)
open Cleap.REP51 (size record bitTy)
open Cleap.REP59 (mass)
open Cleap.REP69 (count)
open Cleap.REP77 (Ctx Src world inputs)
open Cleap.REP107 (meaning Dead Never Point)
open Cleap.REP114 (Interval)
open Cleap.REP123 Cleap.REP144
open Cleap.Tests.REP77Client (onBit equalS againS)
open Cleap.Tests.REP144Queries
open KicsLean (DecisionMap Decision ID Program Sem)

/-! ## The texts -/

abbrev pairTy : Ty .type := .data (.alt (.field bitTy (.field bitTy .nil)) .none)
/-- `let (a, b) := x; q`, where `q` has `a` and `b` as its first names. -/
abbrev onPair {Γ : Ctx} (x : Var Γ pairTy) (q : Src (bitTy :: bitTy :: Γ) none) : Src Γ none := .case x (.arm q .done)
/-- `(x =:= true) &> q` and `(x =:= false) &> q`. -/
abbrev isTrue {Γ : Ctx} (x : Var Γ bitTy) (q : Src Γ none) : Src Γ none := onBit x .fail q
abbrev isFalse {Γ : Ctx} (x : Var Γ bitTy) (q : Src Γ none) : Src Γ none := onBit x q .fail

/-- The world of the bit `c` and the pairs `p`, `q` and `r`, with more unknowns that nobody reads. -/
abbrev Four (Γ : Ctx) : Ctx := bitTy :: pairTy :: pairTy :: pairTy :: Γ

/-- `match c with | true => p.2 | false => (p.1 =:= q.1) &> (q.1 =:= r.1) &> (p.1 =:= true) &> last`. The names in `last` are,
from the first on, the bits of `r`, of `q` and of `p`. -/
def branch {Γ : Ctx} (last : Src (bitTy :: bitTy :: bitTy :: bitTy :: bitTy :: bitTy :: Four Γ) none) : Src (Four Γ) none :=
  onBit .z
    (onPair (.s .z) (onPair (.s (.s (.s (.s .z)))) (.same (.s (.s .z)) .z
      (onPair (.s (.s (.s (.s (.s (.s (.s .z))))))) (.same (.s (.s .z)) .z (isTrue (.s (.s (.s (.s .z)))) last))))))
    (onPair (.s .z) (onBit (.s .z) (.ret false) (.ret true)))

/-- **An indirect clash**: the first bit of `p` is `true` and that of `r` is `false`. -/
def clashT {Γ : Ctx} : Src (Four Γ) none := branch (isFalse .z (.ret true))
/-- The same with `true` for `r`, so the branch is live. -/
def liveT : Src (Four []) none := branch (isTrue .z (.ret true))
/-- `(p =:= q) &> (q =:= r) &> (p.1 =:= true) &> last`, **with equalities of whole pairs**. -/
def whole (last : Src (bitTy :: bitTy :: bitTy :: bitTy :: [pairTy, pairTy, pairTy]) none) : Src [pairTy, pairTy, pairTy] none :=
  .same .z (.s .z) (.same (.s .z) (.s (.s .z)) (onPair .z (isTrue .z (onPair (.s (.s (.s (.s .z)))) last))))
def wholeClash := whole (isFalse .z (.ret true))
def wholeLive := whole (isTrue .z (.ret true))
/-- `match p.1 with | false => false | true => (p.1 =:= true) &> (p.2 =:= true) &> true`, where **the second `p.1` is a projection
of its own**, by another match on `p`. -/
def twiceT : Src [pairTy] none :=
  onPair .z (onBit .z (.ret false) (onPair (.s (.s .z)) (isTrue .z (isTrue (.s (.s (.s .z))) (.ret true)))))

/-! ## Entries of paths -/

abbrev root (k : Nat) : ID := .prog [k]
abbrev fst (k : Nat) : ID := .arg 0 (root k)
abbrev snd (k : Nat) : ID := .arg 1 (root k)
/-- A bit, a pair of which more is known, and two equal places. -/
abbrev is (i : ID) (v : Bool) : ID × Decision := (i, .ctor v.toNat 0)
abbrev two (k : Nat) : ID × Decision := (root k, .ctor 0 2)
abbrev eqs (i j : ID) : ID × Decision := (i, .alias j)

/-! ## Small worlds -/

/-- What the theorems give and what a list of all inputs gives: the assignments, those with `true`, with `false`, the failing ones
by the paths, and the failing inputs, counted one by one. -/
def books {Γ : Ctx} (p : Src Γ none) : Nat × Nat × Nat × Nat × Nat :=
  (size (world 0 Γ) [], p.ways true, p.ways false, mass (world 0 Γ) (failures p), (inputs Γ).countP fun ρ => (p.eval ρ).isNone)

/-- **The paths have as many assignments as there are failing inputs.** -/
theorem small_worlds : books (clashT (Γ := [])) = (128, 32, 32, 64, 64) ∧ books liveT = (128, 40, 32, 56, 56) ∧
    books wholeClash = (64, 0, 0, 64, 64) ∧ books wholeLive = (64, 2, 0, 62, 62) := by decide +kernel

/-- The last two texts are from step REP77, with a pair inside an option. -/
theorem more_worlds : books twiceT = (4, 1, 2, 1, 1) ∧ books equalS = (30, 5, 5, 20, 20) ∧ books againS = (6, 5, 1, 0, 0) := by
  decide +kernel

/-- **And they are the same ones**: each assignment is on one path if it fails, and on none if it doesn't. -/
def matched {Γ : Ctx} (p : Src Γ none) : Bool :=
  (REP41.all (record (world 0 Γ))).all fun x => (failures p).countP (on (W := world 0 Γ) · x) == if gives p x = none then 1 else 0

theorem small_matched : matched liveT = true ∧ matched wholeLive = true ∧ matched equalS = true := by decide +kernel

/-- **The whole branch of the clash is one path**, and the pairs aren't on it. If the pairs themselves are equal, the whole text
fails, and its one path has no entry. -/
theorem clash_paths : failures (clashT (Γ := [])) = [[is (root 0) false]] ∧ failures wholeClash = [[]] := by decide +kernel

/-- **A projection that is taken twice is one place.** The second match on `p` splits nothing. -/
theorem twice_path : failures twiceT = [[is (snd 0) false, is (fst 0) true, two 0]] := by decide +kernel

/-- The live branch: the first path fails behind both equalities, the others at one of them. -/
theorem live_paths : failures liveT =
    [[is (fst 3) false, eqs (fst 2) (fst 3), two 3, eqs (fst 1) (fst 2), two 2, two 1, is (root 0) false],
      [is (fst 3) true, is (fst 2) false, two 3, eqs (fst 1) (fst 2), two 2, two 1, is (root 0) false],
      [is (fst 3) false, is (fst 2) true, two 3, eqs (fst 1) (fst 2), two 2, two 1, is (root 0) false],
      [is (fst 2) true, is (fst 1) false, two 2, two 1, is (root 0) false],
      [is (fst 2) false, is (fst 1) true, two 2, two 1, is (root 0) false]] := by decide +kernel

/-- **Two pairs differ in the first bit, or the first bits are equal and the second ones differ.** There are 4 paths for `p` and
`q`, 4 for `q` and `r`, and one behind both equalities. -/
theorem whole_paths : (failures wholeLive).length = 9 ∧
    [is (snd 1) true, is (snd 0) false, eqs (fst 0) (fst 1), two 1, two 0] ∈ failures wholeLive := by decide +kernel

/-! ## An incomplete search -/

/-- What the client says: whether a match was cut and whether the budget was spent, the intervals of `true` and `false`, and
whether it has a proof that they are the counts. -/
structure Said where
  cut : Bool
  spent : Bool
  yes : Nat × Nat
  no : Nat × Nat
  exact : Bool
  deriving DecidableEq

def says {Γ : Ctx} (p : Src Γ none) (n budget : Nat) : Said :=
  let i := textInterval p n budget
  let f := (count (world 0 Γ) bit (fueled p).run n budget).reply.flags
  ⟨f.narrowingCut, f.budgetCut, (i.low true, i.high true), (i.low false, i.high false), i.exact?.isSome⟩

/-- **A cut with an exact interval.** At fuels 3 and 4 the branch of the clash is still cut. All that it lacks is a failure, so
the counts are right. -/
theorem clash_rows : [2, 3, 4].map (says (clashT (Γ := [])) · 200) =
    [⟨true, false, (0, 64), (0, 64), false⟩, ⟨true, false, (32, 32), (32, 32), true⟩,
      ⟨true, false, (32, 32), (32, 32), true⟩] := by
  decide +kernel

/-- **With the live branch the same cut leaves 8 open**, the ones with `true` in it. The second list is **the other way to be
incomplete**: enough fuel, and a budget of 6, 7, 12 and 13 nodes. No match is cut there. -/
theorem live_rows : [2, 3, 5, 6].map (says liveT · 200) =
      [⟨true, false, (0, 72), (0, 72), false⟩, ⟨true, false, (32, 40), (32, 40), false⟩, ⟨true, false, (32, 40), (32, 40), false⟩,
        ⟨false, false, (40, 40), (32, 32), true⟩] ∧
    [6, 7, 12, 13].map (says liveT 6 ·) =
      [⟨false, true, (0, 72), (0, 72), false⟩, ⟨false, true, (0, 40), (32, 72), false⟩, ⟨false, true, (32, 40), (32, 40), false⟩,
        ⟨false, false, (40, 40), (32, 32), true⟩] := by decide +kernel

/-- What the assignments give at a fuel, one by one: a value, a failure that the search has reached, a cut before a failure of the
text, a cut before a value. -/
def sorted {Γ : Ctx} (p : Src Γ none) (n : Nat) : Nat × Nat × Nat × Nat :=
  let l := (REP41.all (record (world 0 Γ))).map fun x => (meaning (fueled p) n x, gives p x)
  (l.countP fun e => e.1 != .cut && e.1 != .fail, l.countP (·.1 == .fail), l.countP (· == (.cut, none)),
    l.countP fun e => e.1 == .cut && e.2.isSome)

/-- **The text tells the two kinds of cut apart, and a run can't.** At each fuel the second and third number make up the 56
failures of the text. -/
theorem live_sorted : [2, 3, 4, 5, 6].map (sorted liveT) =
    [(0, 0, 56, 72), (64, 32, 24, 8), (64, 48, 8, 8), (64, 56, 0, 8), (72, 56, 0, 0)] := by decide +kernel

/-! ## A large world -/

/-- The clash with 11 more pairs that nobody reads. -/
abbrev wideT : Src (Four (List.replicate 11 pairTy)) none := clashT

/-- **One path for half of 2 ^ 29 assignments.** None of them is visited. -/
theorem wide_paths : failures wideT = [[is (root 0) false]] ∧ size (world 0 (Four (List.replicate 11 pairTy))) [] = 2 ^ 29 ∧
    mass (world 0 (Four (List.replicate 11 pairTy))) (failures wideT) = 2 ^ 28 := by decide +kernel

/-- **The counts are exact at fuel 3**, with a cut match. -/
theorem wide_rows : [2, 3].map (says wideT · 200) =
    [⟨true, false, (0, 2 ^ 28), (0, 2 ^ 28), false⟩, ⟨true, false, (2 ^ 27, 2 ^ 27), (2 ^ 27, 2 ^ 27), true⟩] := by decide +kernel

/-- So the text has 2 ^ 27 inputs with `true`. No premise is left, and no input was listed. -/
theorem wide_count : wideT.ways true = 2 ^ 27 := by
  have h := (textInterval wideT 3 200).holds true
  have e : ((textInterval wideT 3 200).low true, (textInterval wideT 3 200).high true) = (2 ^ 27, 2 ^ 27) := by decide +kernel
  rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2] at h
  exact Nat.le_antisymm h.2 h.1

/-! ## The controls -/

/-- **Nobody can prove that the live branch fails.** It would be 64 failures, and there are 56. -/
theorem live_refused (h : ∀ D ∈ [[is (root 0) false]], ∀ x : Point (world 0 (Four [])), on D x = true →
    Never (world 0 (Four [])) (fueled liveT) x) : False := by
  have h₁ := dead_most liveT (failing _ h)
  rw [dead_mass, mass_failing (REP77.world_nodup _ 0) (by decide +kernel) h,
    show cover (world 0 (Four [])) [] [[is (root 0) false]] = 64 by decide +kernel,
    show mass (world 0 (Four [])) (failures liveT) = 56 by decide +kernel] at h₁
  exact absurd h₁ (by decide)

/-- **So a cut may not be taken for a failure**: at fuel 3 the live branch is cut for 32 assignments, and 8 of them succeed. -/
theorem cut_isnt_failure : ∃ x : Point (world 0 (Four [])), meaning (fueled liveT) 3 x = .cut ∧
    ¬ Never (world 0 (Four [])) (fueled liveT) x := by
  have h : ((REP41.all (record (world 0 (Four [])))).any fun x => meaning (fueled liveT) 3 x == .cut && (gives liveT x).isSome) =
      true := by decide +kernel
  obtain ⟨x, _, hx⟩ := List.any_eq_true.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hx
  refine ⟨x, eq_of_beq h₁, fun hn => ?_⟩
  rw [(never_iff liveT x).mp hn] at h₂; cases h₂

/-- **The entries of the clash, one after the other, seem to leave assignments**, since no place gets two values. The runtime's
`addBinds` refuses them. -/
theorem clash_entries : let D := [eqs (fst 2) (fst 3), eqs (fst 1) (fst 2), two 3, two 2, two 1]
    let E := [is (fst 1) true, is (fst 3) false]
    DecisionMap.addBinds D E = none ∧ size (world 0 (Four [])) (E ++ D) = 16 := by decide +kernel

/-- **REP123's `meet` can't be used for these paths**: an entry about a bit of a pair doesn't fit the types alone. -/
theorem alone_unfit : ¬ Fits (world 0 [pairTy]) [is (fst 0) true] ∧ Fits (world 0 [pairTy]) [is (fst 0) true, two 0] := by
  decide +kernel

/-- **The plain sum of paths that overlap is wrong**: the first bit of `p` is `true`, the second one is. -/
theorem sum_needs_apart : let W := world 0 [pairTy]; let L := [[is (fst 0) true, two 0], [is (snd 0) true, two 0]]
    ¬ Apart W L ∧ mass W L = 4 ∧ cover W [] L = 3 := by decide +kernel

/-! ## Generated queries -/

/-- What the search of a generated query counts in the world of a text: `true`, `false`, and whether nothing waits. -/
def counts (q : Program _root_.Bool.L) (n : Nat) : Nat × Nat × Bool :=
  let c := count (world 0 (Four [])) bit (fun n s => (q n s).toRef) n 200
  (c.low true, c.low false, c.exact)

/-- **The two queries have the counts of their texts.** This is a comparison of two searches and no proof of agreement: there is
none yet for unknown pairs. -/
theorem generated : counts clash.L 1 = (32, 32, true) ∧ counts live.L 1 = (40, 32, true) := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP144.differ_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms differ_part
/-- info: 'Cleap.REP144.walk_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms walk_part
/-- info: 'Cleap.REP144.failures_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms failures_iff
/-- info: 'Cleap.REP144.failures_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms failures_apart
/-- info: 'Cleap.REP144.never_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms never_iff
/-- info: 'Cleap.REP144.dead_books' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms dead_books
/-- info: 'Cleap.REP144.left_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms left_open
/-- info: 'Cleap.Tests.REP144Client.wide_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wide_count

end Cleap.Tests.REP144Client
