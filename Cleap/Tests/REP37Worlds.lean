import Cleap
import Cleap.Std.Bool
import Cleap.Bridge.REP37Source

/-!
# Cleap.Tests.REP37Worlds: assignments of a type whose second constructor has two bits (step REP37)

doc/TASK-LEAN-AFTER-654.md, "REP37"; `Cleap/Bridge/REP37World.lean`, `REP37Region.lean`, `REP37Runtime.lean`, `REP37Source.lean`.

1. Counts by the theorem, and the same numbers from the source's meaning alone.
2. Four numbers that must not be confused: values, assignments, histories of draws, occurrences in the search.
3. Each premise broken on its own, and counts that go wrong.
4. Queries that `@[logic]` generates for the type are translations of programs of the language.
5. What the world can't have: a bit below a bit.
-/

namespace Cleap.Tests.REP37Worlds

open Cleap.REP24 (occurrences)
open Cleap.REP37
open Cleap.REP31 (Names nobody bit)
open KicsLean (DecisionMap Decision ID Supply levels searchAt)

abbrev Ref := KicsLean.Bool.L

/-! ## Programs -/

/-- One unknown of the type. -/
abbrev One : List Kind := [.two]
abbrev Pair : List Kind := [.two, .two]
def x₁ : Var One .two := .here
def x : Var Pair .two := .here
def y : Var Pair .two := .there .here
def tt {Δ : List Kind} {Γ : Nat} : Src Δ Γ := .lit true
def ff {Δ : List Kind} {Γ : Nat} : Src Δ Γ := .lit false

/-- `match x with | none => true | two _ _ => false`: no bit is read. -/
def isNoneS : Src One 0 := .cases x₁ tt ff
/-- `(match x with | none => true | two _ _ => false) &> true`: only `none` is left. -/
def onlyNoneS : Src One 0 := .post isNoneS tt
/-- `| two a _ => a`: the first bit is read, the second isn't. -/
def firstS : Src One 0 := .cases x₁ tt (.test (.var 0) tt ff)
/-- `| two a b => (a =:= b) &> true`: the two bits must be equal, and neither is read. -/
def aliasedS : Src One 0 := .cases x₁ tt (.post (.eq 1 (.var 0) (.var 1)) tt)
/-- `| two a b => (a =:= b) &> a`: they are equal, and then one is read. -/
def aliasReadS : Src One 0 := .cases x₁ ff (.post (.eq 1 (.var 0) (.var 1)) (.test (.var 0) tt ff))
/-- `(x =:= y) &> match x with | none => true | two _ _ => false`. -/
def equalS : Src Pair 0 := .post (.same 2 x y) (.cases x tt ff)
/-- `x =:= y` after both were found to be a `two`: the runtime makes the bits equal, one by one. -/
def laterS : Src Pair 0 := .cases x ff (.cases y ff (.post (.same 2 x y) tt))
/-- A bit of `x` equal to a bit of `y`, and the second bit of `x` fixed. -/
def crossS : Src Pair 0 :=
  .cases x ff (.cases y ff (.post (.eq 2 (.var 0) (.var 3)) (.post (.eq 3 (.var 2) tt) tt)))

/-- The total of the shares of the answers with the value `v`, and their number. -/
def found {Δ : List Kind} (p : Src Δ 0) (n budget : Nat) (v : Bool) : Nat × Nat :=
  let l := occurrences bit v (searchAt p.run n budget).answers
  (shares (world .top 0 Δ) l, l.length)

/-- (assignments, answers) for `true` and for `false`. -/
def row {Δ : List Kind} (p : Src Δ 0) : (Nat × Nat) × (Nat × Nat) := (found p 1 40 true, found p 1 40 false)

/-- What is checked for a row to be read as a count. -/
def fine {Δ : List Kind} (p : Src Δ 0) : Bool := p.settled && !(searchAt p.run 1 40).flags.budgetCut

theorem by_shares {Δ : List Kind} {p : Src Δ 0} (h : fine p = true) : p.ways true = (row p).1.1 ∧ p.ways false = (row p).2.1 := by
  unfold fine at h
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨count_ways h.1 h.2 true, count_ways h.1 h.2 false⟩

/-! ## The counts -/

/-- **An unknown has five values, and `none` is one of them.** -/
theorem five : (Inputs.all One).length = 5 ∧ worldSize (world .top 0 One) = 5 ∧ (Inputs.all Pair).length = 25 := by decide

theorem rows :
    -- `none` stands for one assignment, `two` for four.
    row isNoneS = ((1, 1), (4, 1)) ∧
    -- A guard that only `none` satisfies leaves one.
    row onlyNoneS = ((1, 1), (0, 0)) ∧
    -- One bit read: `none` and one half of the four; the other half.
    row firstS = ((3, 2), (2, 1)) ∧
    -- Equal bits: `none` and two of the four. The other two are refused.
    row aliasedS = ((3, 2), (0, 0)) ∧
    row aliasReadS = ((1, 1), (2, 2)) ∧
    -- Two equal unknowns: five of twenty-five, in the same proportion as one.
    row equalS = ((1, 1), (4, 1)) ∧
    -- Equal constructors with equal bits: four. Either is `none`: nine, in two paths.
    row laterS = ((4, 1), (9, 2)) ∧
    -- One bit of `x` equal to one of `y`, one fixed: two bits are left of four.
    row crossS = ((4, 1), (9, 2)) := by decide +kernel

theorem all_fine : fine isNoneS = true ∧ fine onlyNoneS = true ∧ fine firstS = true ∧ fine aliasedS = true ∧ fine aliasReadS = true ∧
    fine equalS = true ∧ fine laterS = true ∧ fine crossS = true := by decide +kernel

/-- (ways to `true`, ways to `false`) in the source. -/
def both {Δ : List Kind} (p : Src Δ 0) : Nat × Nat := (p.ways true, p.ways false)

/-- **By the theorem**, the source's assignments are the first numbers of the rows. -/
theorem assignments : both isNoneS = (1, 4) ∧ both onlyNoneS = (1, 0) ∧ both firstS = (3, 2) ∧ both aliasedS = (3, 0) ∧ both aliasReadS = (1, 2) ∧
    both equalS = (1, 4) ∧ both laterS = (4, 9) ∧ both crossS = (4, 9) := by
  have go : ∀ {Δ : List Kind} {p : Src Δ 0} {a b c d : Nat}, fine p = true → row p = ((a, b), (c, d)) → both p = (a, c) :=
    fun h r => by
      have h := by_shares h
      rw [r] at h
      exact congr (congrArg Prod.mk h.1) h.2
  obtain ⟨f₁, f₀, f₂, f₃, f₄, f₅, f₆, f₇⟩ := all_fine
  obtain ⟨r₁, r₀, r₂, r₃, r₄, r₅, r₆, r₇⟩ := rows
  exact ⟨go f₁ r₁, go f₀ r₀, go f₂ r₂, go f₃ r₃, go f₄ r₄, go f₅ r₅, go f₆ r₆, go f₇ r₇⟩

/-- **The same numbers from the meaning**: no search, no ID, no theorem of this step. -/
theorem apart : both isNoneS = (1, 4) ∧ both onlyNoneS = (1, 0) ∧ both firstS = (3, 2) ∧ both aliasedS = (3, 0) ∧ both aliasReadS = (1, 2) ∧
    both equalS = (1, 4) ∧ both laterS = (4, 9) ∧ both crossS = (4, 9) := by decide +kernel

/-- The paths of `aliasedS`: `none` without any bit, and `two` with one bit equal to the other. -/
theorem aliased_maps : (searchAt aliasedS.run 1 40).answers.map (fun a => (a.map, share (world .top 0 One) a.map)) =
    [([(.prog [0], .ctor 0 0)], 1),
      ([(.arg 0 (.prog [0]), .alias (.arg 1 (.prog [0]))), (.prog [0], .ctor 1 2)], 2)] := by decide +kernel

/-- The path of `laterS` that gives `true`: the runtime posted two equalities of bits for one of unknowns. -/
theorem later_map : (occurrences bit true (searchAt laterS.run 1 40).answers).map KicsLean.Answer.map =
    [[(.arg 1 (.prog [0]), .alias (.arg 1 (.prog [1]))), (.arg 0 (.prog [0]), .alias (.arg 0 (.prog [1]))),
      (.prog [1], .ctor 1 2), (.prog [0], .ctor 1 2)]] := by decide +kernel

/-! ## Four numbers -/

/-- The same type drawn by hand: a tag and two bits, all three drawn first. -/
abbrev Three : List Kind := [.bit, .bit, .bit]
/-- `if tag then (a =:= b) &> true else true`. -/
def drawnS : Src Three 0 :=
  .test (.unknown .here) (.post (.eq 3 (.unknown (.there .here)) (.unknown (.there (.there .here)))) tt) tt

/-- How many different results a program has. -/
def results {Δ : List Kind} (p : Src Δ 0) : Nat := [false, true].countP fun v => Nat.blt 0 (p.ways v)

/-- **Values, assignments, histories and occurrences are four numbers.** For "`none`, or two equal bits":

| | with one unknown `Two` | with a tag and two bits drawn first |
| --- | --- | --- |
| different results | 1 | 1 |
| occurrences of `true` in the search | 2 | 2 |
| assignments that give `true` | 3 of 5 | 6 of 8 |

The eight are histories of draws. A history has the two bits also where the tag says `none`, so `none` is there four times. -/
theorem four_numbers : results aliasedS = 1 ∧ results drawnS = 1 ∧
    found aliasedS 1 40 true = (3, 2) ∧ found drawnS 1 40 true = (6, 2) ∧
    (Inputs.all One).length = 5 ∧ (Inputs.all Three).length = 8 ∧ drawnS.ways true = 6 := by decide +kernel

/-- **The proportions differ too**, so no common factor corrects the histories: `none` is 1 of 5, and 4 of 8. -/
theorem no_factor : ¬ ∃ c, (Src.test (Δ := Three) (Γ := 0) (.unknown .here) ff tt).ways true = c * isNoneS.ways true ∧
    (Src.test (Δ := Three) (Γ := 0) (.unknown .here) ff tt).ways false = c * isNoneS.ways false := by
  rintro ⟨c, h₁, h₂⟩
  rw [show Src.ways _ true = 4 by decide +kernel, show isNoneS.ways true = 1 by decide +kernel] at h₁
  rw [show Src.ways _ false = 4 by decide +kernel, show isNoneS.ways false = 4 by decide +kernel] at h₂
  omega

/-! ## The earlier link -/

/-- **REP28's link fails for every one of its worlds** as soon as the search has tried `two`. -/
theorem before_fails (W : Cleap.REP24.World) (n : Nat) : ¬ Cleap.REP28.LinkedTree W (isNoneS.lift .top n nobody) := by
  intro h
  refine not_linked_before (k := 1) (a := 1) (i := .prog [0]) (D := [(.prog [0], .ctor 1 2)]) (List.mem_singleton_self _)
    (h 1 _ ?_)
  exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))

/-- The bits listed as choices of their own, beside the constructor. -/
def loose : Cleap.REP24.World := [(.prog [0], 2), (.arg 0 (.prog [0]), 2), (.arg 1 (.prog [0]), 2)]

/-- **Listing the bits as choices of their own counts histories**: the path that read `none` gets a share of four. -/
theorem loose_counts : Cleap.REP24.share loose [(.prog [0], .ctor 0 0)] = 4 ∧
    share (world .top 0 One) [(.prog [0], .ctor 0 0)] = 1 ∧ Cleap.REP24.share loose [] = 8 ∧ share (world .top 0 One) [] = 5 := by
  decide +kernel

/-! ## Each premise broken -/

/-- **A wrong list of constructors.** With one bit for `two` in the world, the tree isn't linked. -/
theorem wrong_arity (n : Nat) : ¬ LinkedTree [([0], [0, 1])] (isNoneS.lift .top n nobody) := by
  intro h
  obtain ⟨ars, hi, h⟩ := h 1 [(.prog [0], .ctor 1 2)]
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) _ (List.mem_singleton_self _)
  obtain rfl := hi.unique (by decide) (.root (List.mem_singleton_self _))
  rcases h with ⟨_, _, e, h⟩ | ⟨_, e, _⟩ <;> cases e
  cases h

/-- `| two a _ => a`, with the bit returned and not read. -/
def openS : Src One 0 := .cases x₁ tt (.var 0)

/-- **An unread bit as the result.** The answer for `two` is open. A reader that must name a bit says `false` for all four. The
check on the source refuses the program. -/
theorem open_answer : openS.settled = false ∧ both openS = (3, 2) ∧ row openS = ((1, 1), (4, 1)) := by decide +kernel

/-- **A run that was cut.** Without fuel no branch has a value: the two paths that were cut hold all five assignments. After two
nodes the path for `two` still waits. -/
theorem cut_short : found isNoneS 0 40 true = (0, 0) ∧
    ((Cleap.REP24.everywhere (Cleap.REP24.round (isNoneS.lift .top 0 nobody) 40)).map (share (world .top 0 One))) = [4, 1] ∧
    (searchAt isNoneS.run 1 2).flags.budgetCut = true ∧ found isNoneS 1 2 false = (0, 0) := by decide +kernel

/-- **A path that no search builds**: a bit of a `none`. The product formula needs a well-scoped path. Here it says 1, and
since a bit that isn't there reads as `0`, the count is 0 or 1 depending on the entry. -/
theorem unscoped : region (world .top 0 One) [(.arg 0 (.prog [0]), .ctor 1 0), (.prog [0], .ctor 0 0)] = 0 ∧
    share (world .top 0 One) [(.arg 0 (.prog [0]), .ctor 1 0), (.prog [0], .ctor 0 0)] = 1 ∧
    ¬ DecisionMap.WellScoped [(.arg 0 (.prog [0]), .ctor 1 0), (.prog [0], .ctor 0 0)] := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => ?_⟩
  obtain ⟨_, k, a, h, ha⟩ := h.keys _ List.mem_cons_self
  rcases List.mem_cons.mp h with e | h
  · cases e
  · cases List.mem_singleton.mp h; exact absurd ha (Nat.not_lt_zero _)

/-! ## The first constructor that still doesn't fit -/

/-- **A constructor with an argument inside another.** The world lists bits below its choices, and nothing below these. -/
theorem no_deeper (W : World) (t t' : Nat) (i : ID) (ars : List Nat) : ¬ At W (.arg t (.arg t' i)) ars := fun h => nomatch h

/-- So a path that found a constructor with an argument below a choice is linked in no world. -/
theorem nested_fails (W : World) (t k a : Nat) (i : ID) (D : DecisionMap) (h : (ID.arg t i, Decision.ctor k (a + 1)) ∈ D) :
    ¬ Linked W D := fun hl => by
  obtain ⟨ars, hi, h⟩ := hl _ h
  rcases h with ⟨_, _, e, hk⟩ | ⟨_, e, _⟩
  · cases e
    cases hi with | field => cases flat_bit _ _ hk
  · cases e

/-! ## Generated queries -/

deriving instance Lifted for Two

@[logic] def isNone : Bool := let x : Two := free; match x with | .none => true | .two _ _ => false
@[logic] def fixed : Bool := let x : Two := free; match x with | .none => true | .two a _ => (a =:= true) &> true
@[logic] def aliased : Bool := let x : Two := free; match x with | .none => true | .two a b => (a =:= b) &> true

-- `=:=` between two unknowns of the type is a guard of the language here. The command doesn't offer it for this type.
/-- error: logic: `=:=` at type `Two` needs a type connected to the runtime (Peano or two-constant shape, TASK-3i J1) -/
#guard_msgs in
@[logic] def equal : Bool := let x : Two := free; let y : Two := free; (x =:= y) &> true

def fixedS : Src One 0 := .cases x₁ tt (.post (.eq 1 (.var 0) tt) tt)

theorem ensure_ref (t : Bool.L) (n : Nat) (b : Ref) : (KicsLean.ensure.L n b t).toRef = KicsLean.ensure.L n b t.toRef := by
  have body : ∀ (k : Ref → Bool.L) (k' : Ref → Ref), (∀ b, (k b).toRef = k' b) →
      ∀ b, (KicsLean.ensure.G t k b).toRef = KicsLean.ensure.G t.toRef k' b := by
    intro k k' h b
    induction b with
    | choice i ars alts ih => exact congrArg (KicsLean.Bool.L.choice i ars) (funext ih)
    | hole i => exact congrArg (KicsLean.Bool.L.choice i [0, 0]) (funext fun
      | 0 => h _
      | 1 => h _
      | _ + 2 => rfl)
    | guard g c b ih => exact congrArg (KicsLean.Bool.L.guard g c) ih
    | _ => rfl
  induction n generalizing b with
  | zero => exact body _ _ (fun _ => rfl) b
  | succ n ih => exact body _ _ ih b

/-- **Three generated queries are translations of programs of the language**, at every fuel and supply. -/
theorem translations (n : Nat) (s : Supply) :
    (isNone.L n s).toRef = isNoneS.lift (.at s) n nobody ∧ (fixed.L n s).toRef = fixedS.lift (.at s) n nobody ∧
      (aliased.L n s).toRef = aliasedS.lift (.at s) n nobody := by
  -- The generator's match looks one level of fuel further down than the language's.
  have levels : n = 0 ∨ n = 1 ∨ ∃ m, n = m + 2 := match n with
    | 0 => .inl rfl
    | 1 => .inr (.inl rfl)
    | m + 2 => .inr (.inr ⟨m, rfl⟩)
  refine ⟨?_, ?_, ?_⟩ <;> rcases levels with rfl | rfl | ⟨m, rfl⟩ <;> refine congrArg (KicsLean.Bool.L.choice _ [0, 2]) (funext fun q => ?_) <;>
    match q with
    | 0 | _ + 2 => rfl
    | 1 => first
      | rfl
      | exact (ensure_ref _ _ _).trans (by rw [Bool.L.toRef_ofRef]; rfl)

/-- **Their trees are linked too**, at every fuel and supply. -/
theorem generated_linked (n : Nat) (s : Supply) : LinkedTree (world (.at s) 0 One) (isNone.L n s) ∧
    LinkedTree (world (.at s) 0 One) (fixed.L n s) ∧ LinkedTree (world (.at s) 0 One) (aliased.L n s) := by
  have go : ∀ {t : Bool.L} {p : Src One 0}, t.toRef = p.lift (.at s) n nobody → LinkedTree (world (.at s) 0 One) t := by
    intro t p h
    have same : ∀ d, levels t d = levels t.toRef d := fun d => by
      induction d with
      | zero => rfl
      | succ d ih =>
        show (levels t d).flatMap _ = (levels t.toRef d).flatMap _
        rw [ih]
        exact congrArg (fun f => List.flatMap f _) (funext fun D => KicsLean.Transport.children_map D Bool.L.refMaps.ofRef _)
    intro d D hD
    rw [same, h] at hD
    exact lift_linked p n d D hD
  obtain ⟨h₁, h₂, h₃⟩ := translations n s
  exact ⟨go h₁, go h₂, go h₃⟩

/-- The match with a pattern inside: a bit is read by the same match. -/
@[logic] def first : Bool := let x : Two := free; match x with | .none => true | .two true _ => true | .two false _ => false

/-- **A pattern inside a pattern costs a second unit of fuel** in the generated match, and none in the language, where it is a
test of its own. So `first` isn't in `translations`. From two units on the answers and their paths are the same. -/
theorem nested_fuel : (searchAt first.L 1 40).flags.narrowingCut = true ∧ (searchAt firstS.run 1 40).flags.narrowingCut = false ∧
    (searchAt first.L 2 40).answers.map (fun a => (bit ⟨a.value.toRef, a.map⟩, a.map)) =
      (searchAt firstS.run 2 40).answers.map (fun a => (bit a, a.map)) := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP37.restrict_val' does not depend on any axioms -/
#guard_msgs in #print axioms restrict_val
/-- info: 'Cleap.REP37.total_draw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms total_draw
/-- info: 'Cleap.REP37.region_share' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms region_share
/-- info: 'Cleap.REP37.share_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms share_split
/-- info: 'Cleap.REP37.linkedTree_of_within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linkedTree_of_within
/-- info: 'Cleap.REP37.searchAt_family' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchAt_family
/-- info: 'Cleap.REP37.searchAt_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms searchAt_count
/-- info: 'Cleap.REP37.linked_widen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linked_widen
/-- info: 'Cleap.REP37.share_widen' depends on axioms: [propext] -/
#guard_msgs in #print axioms share_widen
/-- info: 'Cleap.REP37.lift_sem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lift_sem
/-- info: 'Cleap.REP37.ways_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ways_eq
/-- info: 'Cleap.REP37.lift_linked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lift_linked
/-- info: 'Cleap.REP37.lift_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms lift_good
/-- info: 'Cleap.REP37.count_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_at
/-- info: 'Cleap.REP37.count_ways' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_ways
/-- info: 'Cleap.REP37.restrict_fibres' does not depend on any axioms -/
#guard_msgs in #print axioms restrict_fibres
/-- info: 'Cleap.Tests.REP37Worlds.rows' depends on axioms: [propext] -/
#guard_msgs in #print axioms rows
/-- info: 'Cleap.Tests.REP37Worlds.assignments' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms assignments
/-- info: 'Cleap.Tests.REP37Worlds.apart' depends on axioms: [propext] -/
#guard_msgs in #print axioms apart
/-- info: 'Cleap.Tests.REP37Worlds.four_numbers' depends on axioms: [propext] -/
#guard_msgs in #print axioms four_numbers
/-- info: 'Cleap.Tests.REP37Worlds.no_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_factor
/-- info: 'Cleap.Tests.REP37Worlds.before_fails' does not depend on any axioms -/
#guard_msgs in #print axioms before_fails
/-- info: 'Cleap.Tests.REP37Worlds.wrong_arity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wrong_arity
/-- info: 'Cleap.Tests.REP37Worlds.open_answer' depends on axioms: [propext] -/
#guard_msgs in #print axioms open_answer
/-- info: 'Cleap.Tests.REP37Worlds.cut_short' does not depend on any axioms -/
#guard_msgs in #print axioms cut_short
/-- info: 'Cleap.Tests.REP37Worlds.unscoped' depends on axioms: [propext] -/
#guard_msgs in #print axioms unscoped
/-- info: 'Cleap.Tests.REP37Worlds.nested_fails' does not depend on any axioms -/
#guard_msgs in #print axioms nested_fails
/-- info: 'Cleap.Tests.REP37Worlds.translations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms translations
/-- info: 'Cleap.Tests.REP37Worlds.generated_linked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms generated_linked
/-- info: 'Cleap.Tests.REP37Worlds.nested_fuel' depends on axioms: [propext] -/
#guard_msgs in #print axioms nested_fuel

end Cleap.Tests.REP37Worlds
