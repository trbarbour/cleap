import Cleap.Bridge.REP123Paths
import Cleap.Tests.REP114Client
import Cleap.Tests.REP123Queries

/-!
# Cleap.Tests.REP123Client: overlapping lists of failed paths (step REP123)

doc/TASK-LEAN-AFTER-1147.md, "REP123"; `Cleap/Bridge/REP123Paths.lean`; doc/reports/REPORT-REP123.md. The generated queries are in
`Cleap/Tests/REP123Queries.lean`, `REP107Queries.lean` and `REP114Queries.lean`. This module imports them.

1. Two paths that are identical, nested, in conflict or independent, and all pairs of paths over three bits, against a walk over
   the world.
2. Nested types with equalities, a cycle of equalities, and an empty type.
3. **The controls**: the plain sum, the product rule, two paths written one after the other, the formula for lists that aren't
   disjoint, and paths that don't fit.
4. `hopeless` of step REP107 again, with numbers from the paths.
5. `wide`: the exact counts in a world of 2 ^ 28 assignments, without a walk over them.
-/

namespace Cleap.Tests.REP123Client

open Cleap.REP24 (round)
open Cleap.REP31 (bit)
open Cleap.REP51 (World size bitTy)
open Cleap.REP59 (mass)
open Cleap.REP69 (count)
open Cleap.REP76 (Follows ofTm ways reads isTest ensure_ref)
open Cleap.REP96 (setting refer refined worldOf)
open Cleap.REP107 (Dead Dies Barren NoTrue Never openPaths ensure_barren test_noTrue)
open Cleap.REP114 (Interval interval lower_count)
open Cleap.REP123
open Cleap.Tests.REP51Nested (outer two empty x y a c d pair withTwo)
open Cleap.Tests.REP107Queries
open Cleap.Tests.REP107Client (hopelessS hopeless_follows hopeless_dies toCut closed)
open Cleap.Tests.REP114Client (Said shape)
open Cleap.Tests.REP123Queries
open KicsLean (DecisionMap Supply ID)

/-! ## Paths over bits -/

/-- Three unknown bits. -/
def three : World := [([0], bitTy), ([1], bitTy), ([2], bitTy)]

/-- The entry that gives the unknown `k` a value. -/
def is (k : Nat) (v : Bool) : ID × KicsLean.Decision := (.prog [k], .ctor v.toNat 0)

/-- What two paths have: each alone, both together, at least one of them. -/
structure Two where
  left : Nat
  right : Nat
  both : Nat
  either : Nat
  deriving DecidableEq

/-- From the paths alone. -/
def counted (W : World) (D E : DecisionMap) : Two := ⟨alone W D, alone W E, common W D E, cover W [] [D, E]⟩

/-- By a walk over all assignments. -/
def walked (W : World) (D E : DecisionMap) : Two :=
  ⟨points W (on D), points W (on E), points W fun x => on D x && on E x, points W fun x => on D x || on E x⟩

/-- **The five cases**, in a world of 8 assignments. -/
theorem cases : counted three [is 0 false] [is 0 false] = ⟨4, 4, 4, 4⟩ ∧
    counted three [is 0 false] [is 1 false, is 0 false] = ⟨4, 2, 2, 4⟩ ∧
    counted three [is 0 false] [is 0 true] = ⟨4, 4, 0, 8⟩ ∧
    counted three [is 0 false] [is 1 false] = ⟨4, 4, 2, 6⟩ ∧
    counted three [is 1 false, is 0 false] [is 2 true, is 1 false] = ⟨2, 2, 1, 3⟩ := by decide +kernel

/-- All 27 paths that give some of the three bits a value. -/
def everyPath : List DecisionMap :=
  let one (k : Nat) : List DecisionMap := [[], [is k false], [is k true]]
  (one 2).flatMap fun D => (one 1).flatMap fun E => (one 0).map fun F => D ++ E ++ F

/-- **All 729 pairs agree with the walk.** -/
theorem all_pairs : everyPath.length = 27 ∧
    (everyPath.all fun D => everyPath.all fun E => counted three D E == walked three D E) = true := by decide +kernel

/-! ## Nested types and equalities

`x` and `y` are unknowns of the type `none | some (c : none | two (a b : Bool))`, which has 6 values. -/

/-- The entries of `x = some c` and `y = some d`. -/
def bothSome : DecisionMap := [(y, .ctor 1 1), (x, .ctor 1 1)]

/-- **Labels that are shared only through an equality.** 1. `x = y` with `x = none` and with `y = some _`. 2. `x = y` with two
different constructors: neither ID has two values in the paths, and still they have nothing in common. 3. `x = some c, y = some d,
c = d` with `x = some (two false _)`. 4. A child of `x` with a child of `y`. The numbers are those of the walk. -/
theorem equalities :
    counted pair [(x, .alias y)] [(x, .ctor 0 0)] = ⟨6, 6, 1, 11⟩ ∧
    counted pair [(x, .alias y)] [(y, .ctor 1 1)] = ⟨6, 30, 5, 31⟩ ∧
    counted pair [(x, .alias y)] [(y, .ctor 1 1), (x, .ctor 0 0)] = ⟨6, 5, 0, 11⟩ ∧
    counted pair ((c, .alias d) :: bothSome) [(a, .ctor 0 0), (c, .ctor 1 2), (x, .ctor 1 1)] = ⟨5, 12, 2, 15⟩ ∧
    counted pair [(c, .ctor 0 0), (x, .ctor 1 1)] [(d, .ctor 0 0), (y, .ctor 1 1)] = ⟨6, 6, 1, 11⟩ := by decide +kernel

theorem equalities_walk :
    ([([(x, .alias y)], [(x, .ctor 0 0)]), ([(x, .alias y)], [(y, .ctor 1 1)]),
      ([(x, .alias y)], [(y, .ctor 1 1), (x, .ctor 0 0)]),
      ((c, .alias d) :: bothSome, [(a, .ctor 0 0), (c, .ctor 1 2), (x, .ctor 1 1)]),
      ([(c, .ctor 0 0), (x, .ctor 1 1)], [(d, .ctor 0 0), (y, .ctor 1 1)])] : List (DecisionMap × DecisionMap)).all
      (fun e => decide (Fits pair e.1) && decide (Fits pair e.2) && counted pair e.1 e.2 == walked pair e.1 e.2) = true := by
  decide +kernel

/-- **A cycle of equalities** is no path of a search, and the product over its unread places is wrong: 1 in place of 6. It fits
all the same, and `alone` is right, because the entries are posted anew. -/
theorem cycle : Fits pair [(x, .alias y), (y, .alias x)] ∧ size pair [(x, .alias y), (y, .alias x)] = 1 ∧
    alone pair [(x, .alias y), (y, .alias x)] = 6 := by decide +kernel

/-- Beside an unknown of an empty type every number is 0, also for paths that agree. -/
theorem nothing : counted [([0], bitTy), ([1], empty)] [is 0 false] [is 0 false] = ⟨0, 0, 0, 0⟩ := by decide +kernel

/-! ## The controls -/

/-- **Three wrong ways to count two paths.** The sum counts the common part twice: 8 for 4, and 8 for 6. The product rule, which
is right for independent paths, gives 1 for 2 if one is nested in the other. And two paths that conflict still have a product over
what is unread if they are written one after the other: 4 for 0. -/
theorem wrong : alone three [is 0 false] + alone three [is 0 false] ≠ cover three [] [[is 0 false], [is 0 false]] ∧
    alone three [is 0 false] + alone three [is 1 false] ≠ cover three [] [[is 0 false], [is 1 false]] ∧
    alone three [is 0 false] * alone three [is 1 false, is 0 false] / size three [] = 1 ∧
    common three [is 0 false] [is 1 false, is 0 false] = 2 ∧
    size three ([is 0 false] ++ [is 0 true]) = 4 ∧ common three [is 0 false] [is 0 true] = 0 := by decide +kernel

/-- Two lists of disjoint paths. They overlap in two places. -/
def left : List DecisionMap := [[is 0 false], [is 1 false, is 0 true]]
def right : List DecisionMap := [[is 2 false, is 1 false], [is 2 true]]

/-- **The formula for two lists**, with its premise. The sums are 6 each, 5 assignments are in both, and 7 in at least one. -/
theorem two_lists : Apart three left ∧ Apart three right ∧ (left.map (alone three)).sum = 6 ∧ (right.map (alone three)).sum = 6 ∧
    shared three left right = 5 ∧ cover three [] (left ++ right) = 7 := by decide +kernel

/-- **Without the premise the formula is wrong**, and `cover` is right: the first list has a path twice. -/
theorem premise_needed : let L := [[is 0 false], [is 0 false]]; let R := [[is 1 false]]
    ¬ Apart three L ∧ (L.map (alone three)).sum + (R.map (alone three)).sum - shared three L R = 8 ∧
    cover three [] (L ++ R) = 6 ∧ (points three fun x => (L ++ R).any (on · x)) = 6 := by decide +kernel

/-- **Paths that don't fit are recognised**: a bit with two values, a constructor that its type doesn't have, a child of an ID
that isn't decided, and an unknown that isn't in the world. The first has no assignment, but its product is 4. -/
theorem unfit : ¬ Fits three [is 0 false, is 0 true] ∧ size three [is 0 false, is 0 true] = 4 ∧
    ¬ Fits three [(.prog [0], .ctor 2 0)] ∧ ¬ Fits pair [(c, .ctor 0 0)] ∧ ¬ Fits three [is 3 false] := by decide +kernel

/-! ## `hopeless` again -/

theorem cut_fits : ∀ E ∈ [toCut], Fits (worldOf hopelessS) E := by decide +kernel

/-- The failures from the shape of the term, as a list of paths. -/
def shapeL : Dead (worldOf hopelessS) (refined hopeless_follows) := failing [toCut] fun D hD => by
  cases List.mem_singleton.mp hD
  exact shape.never

/-- The number of the search's failures with those of the shape, from the open paths of the search. -/
def joint (n : Nat) : Nat :=
  size (worldOf hopelessS) [] + cover (worldOf hopelessS) [] [toCut] -
    cover (worldOf hopelessS) [] (openPaths (refer hopeless.L n Supply.root) 60 ++ [toCut])

/-- **Step REP114's overlap, from paths**: 4 at fuel 0, where the two sets are disjoint, and 4 at fuel 1, where one holds the
other. -/
theorem hopeless_joint : joint 0 = 4 ∧ joint 1 = 4 ∧ ((closed hopeless_follows rfl 0 60).or shapeL).mass = 4 ∧
    ((closed hopeless_follows rfl 1 60).or shapeL).mass = 4 := by decide +kernel

theorem hopeless_mass (n : Nat) : ((closed hopeless_follows rfl n 60).or shapeL).mass = joint n :=
  mass_search_or (setting hopeless_follows rfl).typed n 60 cut_fits _

/-! ## A large world -/

abbrev wideS := ofTm (source% wide)
theorem wide_follows : Follows wide.L wideS := agreement% wide

/-- One reason: `a` is `false`. -/
def byA : List DecisionMap := [[is 0 false]]
/-- Another: `b` is `false`. The term reads `a` first, so there are two paths. The first is inside the path of `byA`. -/
def byB : List DecisionMap := [[is 1 false, is 0 false], [is 1 false, is 0 true]]

/-- **On each of the three paths the program dies**, at every fuel at once: neither branch of the demand's match has a `true`.
Nothing is searched. -/
theorem wide_dies (m : Nat) : ∀ D ∈ byA ++ byB, Dies D (refer wide.L m Supply.root) := by
  have h₂ : ∀ b x, Barren (KicsLean.ensure.L m (_root_.Bool.L.toRef (wide.M2.L m (fun _ => .false) (fun _ => .false) b)) x) :=
    fun b x => ensure_barren (by rw [isTest wide.M2.G]; exact test_noTrue .no .no _ _) _ _
  have h₄ : ∀ b x, Barren (KicsLean.ensure.L m (_root_.Bool.L.toRef (wide.M4.L m (fun _ => .false) (fun _ => .false) b)) x) :=
    fun b x => ensure_barren (by rw [isTest wide.M4.G]; exact test_noTrue .no .no _ _) _ _
  intro D hD
  simp only [byA, byB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl <;> cases m <;> first
    | exact .step (k := 0) (a := 0) (by decide) (.here (cast (congrArg Barren (ensure_ref _ _ _).symm) (h₂ _ _)))
    | exact .step (k := 1) (a := 0) (by decide) (.step (k := 0) (a := 0) (by decide)
        (.here (cast (congrArg Barren (ensure_ref _ _ _).symm) (h₄ _ _))))

theorem wide_never : ∀ D ∈ byA ++ byB, ∀ x : Cleap.REP107.Point (worldOf wideS), on D x = true →
    Never (worldOf wideS) (refined wide_follows) x := fun D hD x hx =>
  (Dead.dying (W := worldOf wideS) (P := refined wide_follows) D 0 fun m _ => wide_dies m D hD).never x hx

theorem wide_fits : ∀ E ∈ byA ++ byB, Fits (worldOf wideS) E := by decide +kernel

/-- **The numbers of the two lists**: 2 ^ 27 assignments each, 2 ^ 26 in both, and 3 * 2 ^ 26 in at least one. With the plain sum
nothing would be left of the world. -/
theorem wide_lists : size (worldOf wideS) [] = 2 ^ 28 ∧ Apart (worldOf wideS) byA ∧ Apart (worldOf wideS) byB ∧
    (byA.map (alone (worldOf wideS))).sum = 2 ^ 27 ∧ (byB.map (alone (worldOf wideS))).sum = 2 ^ 27 ∧
    shared (worldOf wideS) byA byB = 2 ^ 26 ∧ cover (worldOf wideS) [] (byA ++ byB) = 3 * 2 ^ 26 := by decide +kernel

/-- The failures of both lists. -/
def wideF : Dead (worldOf wideS) (refined wide_follows) := failing (byA ++ byB) wide_never

theorem wide_mass : wideF.mass = 3 * 2 ^ 26 :=
  (mass_failing ((setting wide_follows rfl).typed 0).nodup wide_fits wide_never).trans wide_lists.2.2.2.2.2.2

/-- The client at fuel 0, where two matches are cut. -/
def wideSays : Interval (ways wideS) :=
  narrow (setting wide_follows rfl) wideF (lower_count (setting wide_follows rfl) 0 60) _ wide_mass

/-- **The bounds meet**, at 2 ^ 25 for both values. -/
theorem wide_rows : Said.of wideSays = ⟨(2 ^ 25, 2 ^ 25), (2 ^ 25, 2 ^ 25), true⟩ ∧
    (count (worldOf wideS) bit (refer wide.L) 0 60).reply.flags.narrowingCut = true := by decide +kernel

/-- **So the text gives each value 2 ^ 25 times.** To list its readings one by one would take 2 ^ 28 steps. -/
theorem wide_ways (v : Bool) : ways wideS v = 2 ^ 25 := by
  have h := wideSays.holds v
  have h₁ : ∀ v, wideSays.low v = 2 ^ 25 ∧ wideSays.high v = 2 ^ 25 := by decide +kernel
  rw [(h₁ v).1, (h₁ v).2] at h
  exact Nat.le_antisymm h.2 h.1

/-- The failures of the first list alone. -/
def lessF : Dead (worldOf wideS) (refined wide_follows) :=
  failing byA fun D hD => wide_never D (List.mem_append_left _ hD)

theorem less_mass : lessF.mass = 2 ^ 27 := by
  have h : cover (worldOf wideS) [] byA = 2 ^ 27 := by decide +kernel
  rw [← h]
  exact mass_failing ((setting wide_follows rfl).typed 0).nodup (fun E h => wide_fits E (List.mem_append_left _ h)) _

/-- **With one list the interval stays open.** With the plain sum of both the upper bound would be 0, below what was counted. -/
theorem wide_less : Said.of (narrow (setting wide_follows rfl) lessF (lower_count (setting wide_follows rfl) 0 60) _ less_mass) =
    ⟨(2 ^ 25, 2 ^ 25 + 2 ^ 26), (2 ^ 25, 2 ^ 25 + 2 ^ 26), false⟩ ∧ 2 ^ 28 - 2 ^ 25 - (2 ^ 27 + 2 ^ 27) = 0 := by
  decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP123.meet_sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms meet_sat
/-- info: 'Cleap.REP123.meet_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms meet_none
/-- info: 'Cleap.REP123.common_points' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms common_points
/-- info: 'Cleap.REP123.cover_points' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cover_points
/-- info: 'Cleap.REP123.union_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms union_two
/-- info: 'Cleap.REP123.mass_failing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mass_failing
/-- info: 'Cleap.REP123.mass_search_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mass_search_or
/-- info: 'Cleap.REP123.narrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms narrow
/-- info: 'Cleap.Tests.REP123Client.wide_ways' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wide_ways

end Cleap.Tests.REP123Client
