import Cleap
import Cleap.Std.Bool
import Cleap.Bridge.REP51Search

/-!
# Cleap.Tests.REP51Nested: runtime paths over a nested optional pair, and their patterns (step REP51)

doc/TASK-LEAN-AFTER-726.md, "REP51"; `Cleap/Bridge/REP51Paths.lean`, `REP51Read.lean`, `REP51Bits.lean`, `REP51Search.lean`.
The main type is `Outer`: `none | some (c : Two)`, with step REP37's `Two`: `none | two (a b : Bool)`. It has six values.

1. Four queries: an inactive child, a shared name, a merge below two constructors, a contradictory guard.
2. For each, the runtime's shares by the theorem, the counts of the patterns, and the same numbers from ordinary Lean types.
3. A type without values. Draw histories.
4. Step REP37's paths once more. A generated query. Broken controls.
-/

namespace Cleap.Tests.REP51Nested

open Cleap.REP24 (occurrences)
open Cleap.REP41 (Ty Val Var Pat all)
open Cleap.REP31 (bit Settled)
open Cleap.REP51
open KicsLean (DecisionMap Decision ID Supply searchAt GuardOK)

abbrev Ref := KicsLean.Bool.L

/-! ## The types -/

inductive Two
  | none
  | two (a b : Bool)
  deriving DecidableEq, Nonempty

inductive Outer
  | none
  | some (c : Two)
  deriving DecidableEq, Nonempty

def Two.every : List Two := [.none, .two false false, .two false true, .two true false, .two true true]
def Outer.every : List Outer := .none :: Two.every.map .some

/-- `none | two (a b : Bool)`, as step REP37 has it. -/
def two : Ty .type := choiceTy [0, 2]
/-- `none | some (c : t)`. -/
def opt (t : Ty .type) : Ty .type := .data (.alt .nil (.alt (.field t .nil) .none))
def outer : Ty .type := opt two
def empty : Ty .type := .data .none

theorem sizes_of : two.size = 5 ∧ outer.size = 6 ∧ empty.size = 0 ∧ outer.depth = 2 ∧
    Two.every.length = 5 ∧ Outer.every.length = 6 := by decide

/-! ## Queries -/

def x : ID := .prog [0]
def y : ID := .prog [1]
/-- The child of `x`, and its bits. -/
def c : ID := .arg 0 x
def a : ID := .arg 0 c
def b : ID := .arg 1 c
def d : ID := .arg 0 y

/-- `match i with | .none => t | .some _ => e`. -/
def caseOpt (i : ID) (t e : Ref) : Ref := .choice i [0, 1] fun | 0 => t | 1 => e | _ => .fail
/-- `match i with | .none => t | .two _ _ => e`. -/
def caseTwo (i : ID) (t e : Ref) : Ref := .choice i [0, 2] fun | 0 => t | 1 => e | _ => .fail
/-- `match i with | false => t | true => e`. -/
def caseBit (i : ID) (t e : Ref) : Ref := .choice i [0, 0] fun | 0 => t | 1 => e | _ => .fail
def same (i j : ID) (t : Ref) : Ref := .guard (.prog [9]) (.bind [(i, .alias j)]) t

/-- `match x with | none => true | some c => match c with | none => false | two _ _ => true`. -/
def innerT : Ref := caseOpt x .true (caseTwo c .false .true)
/-- `match x with | none => false | some c => (c =:= y) &> true`, for an unknown `y : Two`. -/
def sharedT : Ref := caseOpt x .false (same c y .true)
/-- `match x, y with | some (two a _), some d => (x =:= y) &> a | _, _ => false`. -/
def mergeT : Ref := caseOpt x .false (caseTwo c .false (caseOpt y .false (same x y (caseBit a .false .true))))
/-- `match x with | none => true | some c => match c with | none => (x =:= y) &> match y with | none => true | some d =>
(d =:= two _ _) &> true | two _ _ => false`: the guard asks for `two` where `none` is known. -/
def clashT : Ref := caseOpt x .true (caseTwo c
  (same x y (caseOpt y .true (.guard (.prog [8]) (.bind [(d, .ctor 1 2)]) .true))) .false)

def one : World := [([0], outer)]
def withTwo : World := [([0], outer), ([1], two)]
def pair : World := [([0], outer), ([1], outer)]

def run (t : Ref) : KicsLean.Program Ref := fun _ _ => t

/-- The shares of the answers with the value `v`, and their number. -/
def found (W : World) (t : Ref) (v : Bool) : Nat × Nat :=
  let l := occurrences bit v (searchAt (run t) 0 60).answers
  (shares W l, l.length)

/-- The counts of the patterns of these answers. A path without a pattern counts as 1000. -/
def byPattern (W : World) (t : Ref) (v : Bool) : List Nat :=
  (occurrences bit v (searchAt (run t) 0 60).answers).map fun r => match pattern W r.map 12 with
    | some p => (all (record W)).countP p.agrees
    | none => 1000

/-! ## The premises -/

/-- Two alternatives. -/
theorem two_alts {P : Nat → Nat → Prop} {m n : Nat} (h₀ : P 0 m) (h₁ : P 1 n) : ∀ k a, KicsLean.nth [m, n] k = some a → P k a
  | 0, _, h => by cases h; exact h₀
  | 1, _, h => by cases h; exact h₁

theorem case_within {W : World} {K : DecisionMap} {i : ID} {cs : Ty .alts} {m n : Nat} {f : Nat → Ref}
    (hi : typeAt W K i = some (.data cs)) (ha : ((altAt cs 0).map (len (k := .fields)) = some m) ∧
        (altAt cs 1).map (len (k := .fields)) = some n)
    (h₀ : Within W ((i, .ctor 0 m) :: K) (f 0)) (h₁ : Within W ((i, .ctor 1 n) :: K) (f 1)) : Within W K (.choice i [m, n] f) :=
  .choice hi (two_alts (P := fun k a => (altAt cs k).map (len (k := .fields)) = some a) ha.1 ha.2)
    (two_alts (P := fun k a => Within W ((i, .ctor k a) :: K) (f k)) h₀ h₁)

theorem case_good {Γ : KicsLean.Scope} {i : ID} {m n : Nat} {f : Nat → Ref} (hi : KicsLean.InScope Γ i)
    (h₀ : KicsLean.Bool.L.Good ((i, m) :: Γ) (f 0)) (h₁ : KicsLean.Bool.L.Good ((i, n) :: Γ) (f 1)) :
    KicsLean.Bool.L.Good Γ (.choice i [m, n] f) :=
  .choice hi (two_alts (P := fun k a => KicsLean.Bool.L.Good ((i, a) :: Γ) (f k)) h₀ h₁)

theorem same_within {W : World} {K : DecisionMap} {i j : ID} {t : Ref} (h : fitsB W K (i, .alias j) = true) (ht : Within W K t) :
    Within W K (same i j t) := .guard (fun _ e => by cases e; exact ⟨h, trivial⟩) ht

theorem same_good {Γ : KicsLean.Scope} {i j : ID} {t : Ref} (hi : KicsLean.InScope Γ i) (hj : KicsLean.InScope Γ j)
    (ht : KicsLean.Bool.L.Good Γ t) : KicsLean.Bool.L.Good Γ (same i j t) :=
  .guard (guard_good ⟨hi, fun _ e => by cases e; exact hj, trivial⟩) ht

/-- **The four queries ask only for what is there, at its type.** -/
theorem within : Within one [] innerT ∧ Within withTwo [] sharedT ∧ Within pair [] mergeT ∧ Within pair [] clashT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact case_within rfl ⟨rfl, rfl⟩ .true (case_within rfl ⟨rfl, rfl⟩ .false .true)
  · exact case_within rfl ⟨rfl, rfl⟩ .false (same_within (by decide) .true)
  · exact case_within rfl ⟨rfl, rfl⟩ .false (case_within rfl ⟨rfl, rfl⟩ .false (case_within rfl ⟨rfl, rfl⟩ .false
      (same_within (by decide) (case_within (cs := .alt .nil (.alt .nil .none)) rfl ⟨rfl, rfl⟩ .false .true))))
  · exact case_within rfl ⟨rfl, rfl⟩ .true (case_within rfl ⟨rfl, rfl⟩ (same_within (by decide) (case_within rfl ⟨rfl, rfl⟩ .true
      (.guard (fun _ e => by cases e; exact ⟨by decide, trivial⟩) .true))) .false)

theorem c_scope {Γ : KicsLean.Scope} : KicsLean.InScope ((x, 1) :: Γ) c := ⟨trivial, 1, List.mem_cons_self, Nat.one_pos⟩

theorem good : KicsLean.Bool.L.Good [] innerT ∧ KicsLean.Bool.L.Good [] sharedT ∧ KicsLean.Bool.L.Good [] mergeT ∧
    KicsLean.Bool.L.Good [] clashT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact case_good trivial .true (case_good c_scope .false .true)
  · exact case_good trivial .false (same_good c_scope trivial .true)
  · exact case_good trivial .false (case_good c_scope .false (case_good trivial .false (same_good trivial trivial (case_good
      ⟨⟨trivial, 1, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), Nat.one_pos⟩, 2,
        List.mem_cons_of_mem _ List.mem_cons_self, Nat.succ_pos 1⟩ .false .true))))
  · exact case_good trivial .true (case_good c_scope (same_good trivial trivial (case_good trivial .true
      (.guard (guard_good ⟨⟨trivial, 1, List.mem_cons_self, Nat.one_pos⟩, fun _ e => (nomatch e), trivial⟩) .true))) .false)

theorem settled_case {i : ID} {ars : List Nat} {f : Nat → Ref} (h₀ : Settled (f 0)) (h₁ : Settled (f 1))
    (h : ∀ k, Settled (f (k + 2))) : Settled (.choice i ars f) := .choice fun
  | 0 => h₀
  | 1 => h₁
  | k + 2 => h k

theorem settled : Settled innerT ∧ Settled sharedT ∧ Settled mergeT ∧ Settled clashT := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> repeat first
    | exact .true
    | exact .false
    | exact .fail
    | exact fun _ => .fail
    | apply Settled.guard
    | apply settled_case

theorem no_cut : [innerT, sharedT, mergeT, clashT].all (fun t => !(searchAt (run t) 0 60).flags.budgetCut) = true := by
  decide +kernel

/-! ## The counts -/

/-- (assignments, answers) for `true` and for `false`. -/
theorem rows :
    -- `none`, and the four values with `two`. With `none` inside there are no bits, so that path stands for 1 and not for 4.
    (found one innerT true, found one innerT false) = ((5, 2), (1, 1)) ∧
    -- A shared name: the child is `y`, so five of thirty. The other five have no child.
    (found withTwo sharedT true, found withTwo sharedT false) = ((5, 1), (5, 1)) ∧
    -- The merge makes the children equal, and one bit is read: two and two.
    (found pair mergeT true, found pair mergeT false) = ((2, 1), (2 + 4 + 6 + 6, 4)) ∧
    -- After the guard `y` has the constructor of `x`, and its child is `none`. The second guard is refused.
    (found pair clashT true, found pair clashT false) = ((6, 1), (24, 1)) := by decide +kernel

/-- **The patterns say the same**, path by path. Here step REP41 counts by listing all values. -/
theorem pattern_rows :
    [byPattern one innerT true, byPattern one innerT false] = [[1, 4], [1]] ∧
    [byPattern withTwo sharedT true, byPattern withTwo sharedT false] = [[5], [5]] ∧
    [byPattern pair clashT true, byPattern pair clashT false] = [[6], [24]] := by decide +kernel

/-- **By the theorem**, the assignments under which the terms mean `true`. -/
theorem assignments : valued one innerT true = 5 ∧ valued withTwo sharedT true = 5 ∧ valued pair mergeT true = 2 ∧
    valued pair clashT true = 6 := by
  have go : ∀ {W : World} {t : Ref} {n m : Nat}, (W.map Prod.fst).Nodup → Within W [] t → KicsLean.Bool.L.Good [] t → Settled t →
      (!(searchAt (run t) 0 60).flags.budgetCut) = true → found W t true = (n, m) → valued W t true = n := by
    intro W t n m hW ht hG hS hq h
    refine (searchAt_nested (P := run t) (n := 0) (budget := 60) hW ht hG ((Bool.not_eq_true' _).mp hq) (g := bit) ?_ true).trans
      (congrArg Prod.fst h)
    rw [(REP24.searchAt_round (run t) 0 60).1]
    exact fun a ha => REP31.reads_of_settled hS 60 a (List.mem_reverse.mp ha)
  obtain ⟨w₁, w₂, w₃, w₄⟩ := within
  obtain ⟨g₁, g₂, g₃, g₄⟩ := good
  obtain ⟨s₁, s₂, s₃, s₄⟩ := settled
  obtain ⟨r₁, r₂, r₃, r₄⟩ := rows
  have q := List.all_eq_true.mp no_cut
  exact ⟨go (by decide) w₁ g₁ s₁ (q _ (by simp)) (Prod.mk.inj r₁).1, go (by decide) w₂ g₂ s₂ (q _ (by simp)) (Prod.mk.inj r₂).1,
    go (by decide) w₃ g₃ s₃ (q _ (by simp)) (Prod.mk.inj r₃).1, go (by decide) w₄ g₄ s₄ (q _ (by simp)) (Prod.mk.inj r₄).1⟩

/-- **The same numbers from ordinary Lean types**: no search, no ID and no theorem of this step. -/
theorem apart :
    (Outer.every.countP fun | .none => true | .some .none => false | .some (.two ..) => true) = 5 ∧
    (Outer.every.map fun x => Two.every.countP fun y => match x with | .none => false | .some c => decide (c = y)).sum = 5 ∧
    (Outer.every.map fun x => Outer.every.countP fun y => match x, y with
      | .some (.two a _), .some _ => decide (x = y) && a | _, _ => false).sum = 2 ∧
    (Outer.every.map fun x => Outer.every.countP fun y => match x, y with
      | .none, _ => true
      | .some .none, .none => decide (x = y)
      | .some .none, .some (.two ..) => decide (x = y)
      | .some .none, .some .none => false
      | .some (.two ..), _ => false).sum = 6 := by decide

/-! ## Paths and patterns -/

/-- The path of `sharedT` and its pattern: one name of type `Two`, the place `y`. It stands below `some` in `x`, and for `y`. -/
theorem shared_path : (occurrences bit true (searchAt (run sharedT) 0 60).answers).map KicsLean.Answer.map =
      [[(c, .alias y), (x, .ctor 1 1)]] ∧
    leaves [(c, .alias y), (x, .ctor 1 1)] withTwo = [(y, two)] ∧
    pattern withTwo [(c, .alias y), (x, .ctor 1 1)] 3 =
      some (.pair (.con (.there (.here (.pair (.var .z) .unit)))) (.pair (.var .z) .unit)) := by
  refine ⟨by decide +kernel, by decide +kernel, rfl⟩

/-- **The runtime merges below two constructors**: `x =:= y` became an equality of the children, one level down. -/
theorem merge_path : (occurrences bit true (searchAt (run mergeT) 0 60).answers).map KicsLean.Answer.map =
      [[(a, .ctor 1 0), (d, .alias c), (y, .ctor 1 1), (c, .ctor 1 2), (x, .ctor 1 1)]] ∧
    leaves [(a, .ctor 1 0), (d, .alias c), (y, .ctor 1 1), (c, .ctor 1 2), (x, .ctor 1 1)] pair = [(b, bitTy)] := by
  decide +kernel

/-- **An inactive child.** With `none` inside, no bit is a place. With `two`, both are. -/
theorem inactive : leaves [(c, .ctor 0 0), (x, .ctor 1 1)] one = [] ∧ size one [(c, .ctor 0 0), (x, .ctor 1 1)] = 1 ∧
    leaves [(c, .ctor 1 2), (x, .ctor 1 1)] one = [(a, bitTy), (b, bitTy)] ∧ size one [(c, .ctor 1 2), (x, .ctor 1 1)] = 4 ∧
    leaves [(x, .ctor 0 0)] one = [] ∧ leaves [(x, .ctor 1 1)] one = [(c, two)] := by decide

/-- **A contradictory guard** leaves no path, and nothing of the source satisfies it: `x` is `some none`, `y` is equal to `x`,
and the child of `y` is a `two`. -/
def clash : Ref := caseOpt x .false (caseTwo c (same x y (caseOpt y .true (.guard (.prog [8]) (.bind [(d,
    .ctor 1 2)]) .true))) .false)

theorem contradictory : found pair clash true = (0, 0) ∧ (searchAt (run clash) 0 60).flags.budgetCut = false ∧
    region pair [(d, .ctor 1 2), (y, .ctor 1 1), (c, .ctor 0 0), (x, .alias y)] = 0 := by decide +kernel

/-! ## A type without values -/

/-- `none | some (e : Empty)`, with one value. The runtime has an answer for `some _`, and its share is 0. So the shares are right
without any premise that a type has a value, but **an answer alone doesn't show that an assignment exists**. -/
theorem nothing_inside : (opt empty).size = 1 ∧ found [([0], opt empty)] (caseOpt x .true .false) true = (1, 1) ∧
    found [([0], opt empty)] (caseOpt x .true .false) false = (0, 1) ∧
    byPattern [([0], opt empty)] (caseOpt x .true .false) false = [0] := by decide +kernel

/-- An unknown without values that nobody reads makes every share 0. -/
theorem nothing_beside : found [([0], outer), ([1], empty)] innerT true = (0, 2) ∧
    (all (record [([0], outer), ([1], empty)])).length = 0 := by decide +kernel

/-- `path_inhabited` needs its premise: this path fits the types and is well-scoped, and nothing satisfies it. -/
theorem inhabited_needed : Linked [([0], opt empty)] [(x, .ctor 1 1)] ∧ DecisionMap.wellScoped [(x, .ctor 1 1)] = true ∧
    region [([0], opt empty)] [(x, .ctor 1 1)] = 0 := by decide

/-! ## Histories -/

/-- `innerT`'s answer, on values. -/
def says : Val outer → Bool
  | .con (.here _) => true
  | .con (.there (.here (.pair (.con (.here _)) _))) => false
  | .con (.there (.here (.pair (.con (.there _)) _))) => true

/-- **Assignments aren't histories of draws.** Drawing the tag, the inner tag and both bits first gives 16 histories for six
values, and `true` has 12 of them where it has 5 assignments. -/
theorem histories : outer.drawn = 16 ∧ (all outer).countP says = 5 ∧
    ((REP41.draws outer).countP fun h => says h.value) = 12 := by decide +kernel

/-- No factor leads from one to the other: `false` has 1 assignment and 4 histories, `true` 5 and 12. -/
theorem no_factor : ¬ ∃ m n : Nat, 0 < m ∧ m * 1 = n * 4 ∧ m * 5 = n * 12 := by rintro ⟨m, n, h, h₁, h₂⟩; omega

/-! ## The types of step REP37 -/

/-- Two unknowns of step REP37, both `two`, with a bit of one equal to a bit of the other. Its share is the pattern's count. -/
def bits : DecisionMap := [(.arg 0 (.prog [0]), .alias (.arg 1 (.prog [1]))), (.prog [1], .ctor 1 2), (.prog [0], .ctor 1 2)]
def old : REP37.World := [([0], [0, 2]), ([1], [0, 2])]

theorem old_share : REP37.share old bits = 8 ∧ size (nest old) bits = 8 ∧
    ((pattern (nest old) bits 4).map fun p => (all (record (nest old))).countP p.agrees) = some 8 := by decide +kernel

/-- **Step REP37 has no world for the paths here**: a constructor with fields below another one isn't linked in any. -/
theorem before_fails (W : REP37.World) (D : DecisionMap) (h : (c, Decision.ctor 1 2) ∈ D) : ¬ REP37.Linked W D := fun hl => by
  obtain ⟨ars, hi, h⟩ := hl _ h
  rcases h with ⟨_, _, e, hk⟩ | ⟨_, e, _⟩
  · cases e; cases hi with | field => cases REP37.flat_bit _ _ hk
  · cases e

/-! ## A generated query -/

deriving instance Lifted for Two
deriving instance Lifted for Outer

@[logic] def inner : Bool := let x : Outer :=
    free; match x with | .none => true | .some c => match c with | .none => false | .two _ _ => true

/-- **The search of a query that `@[logic]` generates has the paths of `innerT`**, in the same order. -/
theorem generated : (searchAt inner.L 2 60).answers.map (fun r => (bit ⟨r.value.toRef, r.map⟩, r.map)) =
      (searchAt (run innerT) 0 60).answers.map (fun r => (bit r, r.map)) ∧
    ((searchAt inner.L 2 60).answers.map fun r => size one r.map).sum = 6 := by decide +kernel

/-! ## Broken controls -/

/-- **A child that isn't there.** The path says that `x` is `none` and that its child is `two`. It is not linked, no pattern sees
the entry for the child, and the product says 1 where nothing satisfies the path. -/
theorem absent_child : ¬ Linked one [(c, .ctor 1 2), (x, .ctor 0 0)] ∧ size one [(c, .ctor 1 2), (x, .ctor 0 0)] = 1 ∧
    region one [(c, .ctor 1 2), (x, .ctor 0 0)] = 0 := by decide

/-- **An equality at different types**, an `Outer` and a `Two`: not linked. The product still says 5, and one assignment satisfies
the path, since both types write `none` as constructor 0 without fields. -/
theorem wrong_type : ¬ Linked withTwo [(x, .alias y)] ∧ size withTwo [(x, .alias y)] = 5 ∧ region withTwo [(x,
    .alias y)] = 1 := by
  decide +kernel

/-- **A wrong number of fields**: the type says two and the path one. Not linked, and there is no pattern. -/
theorem wrong_fields : ¬ Linked [([0], two)] [(x, .ctor 1 1)] ∧ (pattern [([0], two)] [(x, .ctor 1 1)] 5).isNone := by decide

/-- **A cycle of equalities** fits the types. It has no pattern at any fuel, and the product says 1 where six pairs satisfy it. So
`pattern_total` and `region_size` need the rank that `WellScoped` gives. -/
theorem cycle : Linked pair [(x, .alias y), (y, .alias x)] ∧ size pair [(x, .alias y), (y, .alias x)] = 1 ∧
    region pair [(x, .alias y), (y, .alias x)] = 6 ∧ ∀ f, pattern pair [(x, .alias y), (y, .alias x)] f = none := by
  refine ⟨by decide, by decide +kernel, by decide +kernel, fun f => ?_⟩
  have go : ∀ f L, read [(x, .alias y), (y, .alias x)] L f x outer = none ∧ read [(x, .alias y), (y,
      .alias x)] L f y outer = none := by
    intro f L
    induction f with
    | zero => exact ⟨rfl, rfl⟩
    | succ f ih => exact ⟨(read_alias (by rfl) f).trans ih.2, (read_alias (by rfl) f).trans ih.1⟩
  show (read _ _ f x outer).bind _ = none
  rw [(go f _).1]; rfl

/-- **A place listed twice** in the world: the second listing is never read, so the counts differ. -/
theorem twice : size [([0], outer), ([0], outer)] [(x, .ctor 0 0)] = 1 ∧ region [([0], outer), ([0], outer)] [(x,
    .ctor 0 0)] = 6 := by
  decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.REP51.code_inj' does not depend on any axioms -/
#guard_msgs in #print axioms code_inj
/-- info: 'Cleap.REP51.typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms typed
/-- info: 'Cleap.REP51.read_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms read_value
/-- info: 'Cleap.REP51.read_inside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms read_inside
/-- info: 'Cleap.REP51.wellScoped_of_linked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wellScoped_of_linked
/-- info: 'Cleap.REP51.sat_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sat_iff
/-- info: 'Cleap.REP51.leaves_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms leaves_nodup
/-- info: 'Cleap.REP51.uses_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms uses_all
/-- info: 'Cleap.REP51.region_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms region_eq
/-- info: 'Cleap.REP51.pattern_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pattern_total
/-- info: 'Cleap.REP51.region_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms region_size
/-- info: 'Cleap.REP51.path_inhabited' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms path_inhabited
/-- info: 'Cleap.REP51.linked_nest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linked_nest
/-- info: 'Cleap.REP51.all_nest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms all_nest
/-- info: 'Cleap.REP51.region_nest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms region_nest
/-- info: 'Cleap.REP51.share_nest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms share_nest
/-- info: 'Cleap.REP51.share_pattern' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms share_pattern
/-- info: 'Cleap.REP51.region_share_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms region_share_any
/-- info: 'Cleap.REP51.canon_type' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms canon_type
/-- info: 'Cleap.REP51.addAlias_type' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms addAlias_type
/-- info: 'Cleap.REP51.guard_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms guard_good
/-- info: 'Cleap.REP51.linkedTree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linkedTree
/-- info: 'Cleap.REP51.answer_pattern' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms answer_pattern
/-- info: 'Cleap.REP51.searchAt_nested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchAt_nested
/-- info: 'Cleap.REP51.ways_patterns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ways_patterns
/-- info: 'Cleap.Tests.REP51Nested.sizes_of' does not depend on any axioms -/
#guard_msgs in #print axioms sizes_of
/-- info: 'Cleap.Tests.REP51Nested.two_alts' does not depend on any axioms -/
#guard_msgs in #print axioms two_alts
/-- info: 'Cleap.Tests.REP51Nested.case_within' does not depend on any axioms -/
#guard_msgs in #print axioms case_within
/-- info: 'Cleap.Tests.REP51Nested.case_good' does not depend on any axioms -/
#guard_msgs in #print axioms case_good
/-- info: 'Cleap.Tests.REP51Nested.same_within' does not depend on any axioms -/
#guard_msgs in #print axioms same_within
/-- info: 'Cleap.Tests.REP51Nested.same_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms same_good
/-- info: 'Cleap.Tests.REP51Nested.within' does not depend on any axioms -/
#guard_msgs in #print axioms within
/-- info: 'Cleap.Tests.REP51Nested.c_scope' does not depend on any axioms -/
#guard_msgs in #print axioms c_scope
/-- info: 'Cleap.Tests.REP51Nested.good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms good
/-- info: 'Cleap.Tests.REP51Nested.settled_case' does not depend on any axioms -/
#guard_msgs in #print axioms settled_case
/-- info: 'Cleap.Tests.REP51Nested.settled' does not depend on any axioms -/
#guard_msgs in #print axioms settled
/-- info: 'Cleap.Tests.REP51Nested.no_cut' does not depend on any axioms -/
#guard_msgs in #print axioms no_cut
/-- info: 'Cleap.Tests.REP51Nested.rows' does not depend on any axioms -/
#guard_msgs in #print axioms rows
/-- info: 'Cleap.Tests.REP51Nested.pattern_rows' does not depend on any axioms -/
#guard_msgs in #print axioms pattern_rows
/-- info: 'Cleap.Tests.REP51Nested.assignments' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms assignments
/-- info: 'Cleap.Tests.REP51Nested.apart' does not depend on any axioms -/
#guard_msgs in #print axioms apart
/-- info: 'Cleap.Tests.REP51Nested.shared_path' does not depend on any axioms -/
#guard_msgs in #print axioms shared_path
/-- info: 'Cleap.Tests.REP51Nested.merge_path' does not depend on any axioms -/
#guard_msgs in #print axioms merge_path
/-- info: 'Cleap.Tests.REP51Nested.inactive' does not depend on any axioms -/
#guard_msgs in #print axioms inactive
/-- info: 'Cleap.Tests.REP51Nested.contradictory' does not depend on any axioms -/
#guard_msgs in #print axioms contradictory
/-- info: 'Cleap.Tests.REP51Nested.nothing_inside' does not depend on any axioms -/
#guard_msgs in #print axioms nothing_inside
/-- info: 'Cleap.Tests.REP51Nested.nothing_beside' does not depend on any axioms -/
#guard_msgs in #print axioms nothing_beside
/-- info: 'Cleap.Tests.REP51Nested.inhabited_needed' does not depend on any axioms -/
#guard_msgs in #print axioms inhabited_needed
/-- info: 'Cleap.Tests.REP51Nested.histories' does not depend on any axioms -/
#guard_msgs in #print axioms histories
/-- info: 'Cleap.Tests.REP51Nested.no_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_factor
/-- info: 'Cleap.Tests.REP51Nested.old_share' does not depend on any axioms -/
#guard_msgs in #print axioms old_share
/-- info: 'Cleap.Tests.REP51Nested.before_fails' does not depend on any axioms -/
#guard_msgs in #print axioms before_fails
/-- info: 'Cleap.Tests.REP51Nested.generated' does not depend on any axioms -/
#guard_msgs in #print axioms generated
/-- info: 'Cleap.Tests.REP51Nested.absent_child' does not depend on any axioms -/
#guard_msgs in #print axioms absent_child
/-- info: 'Cleap.Tests.REP51Nested.wrong_type' does not depend on any axioms -/
#guard_msgs in #print axioms wrong_type
/-- info: 'Cleap.Tests.REP51Nested.wrong_fields' does not depend on any axioms -/
#guard_msgs in #print axioms wrong_fields
/-- info: 'Cleap.Tests.REP51Nested.cycle' depends on axioms: [propext] -/
#guard_msgs in #print axioms cycle
/-- info: 'Cleap.Tests.REP51Nested.twice' does not depend on any axioms -/
#guard_msgs in #print axioms twice

end Cleap.Tests.REP51Nested
