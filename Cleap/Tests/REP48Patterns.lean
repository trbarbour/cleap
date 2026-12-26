import Cleap.Bridge.REP48Normal

/-!
# Cleap.Tests.REP48Patterns: constraints on bits, their patterns and their counts (step REP48)

doc/TASK-LEAN-AFTER-726.md, "REP48"; `Cleap/Bridge/REP48Pattern.lean`, `Cleap/Bridge/REP48Normal.lean`. There are four unknowns: a
bit `b`, `t : none | two _ _`, a bit `c` and `u : none | two _ _`. Together they have 2 * 5 * 2 * 5 = 100 inputs, and each
count is
taken a second time over their list.
-/

namespace Cleap.Tests.REP48Patterns

open Cleap.REP48
set_option maxRecDepth 4000
open Cleap.REP37 (Two Kind Inputs Var)

abbrev Four : List Kind := [.bit, .two, .bit, .two]

def b : Pos Four := .bit .here
def t : Var Four .two := .there .here
def c : Pos Four := .bit (.there (.there .here))
def u : Var Four .two := .there (.there (.there .here))

/-- The entries for the four unknowns. -/
def row (e₁ : Term Four) (e₂ : Entry Four .two) (e₃ : Term Four) (e₄ : Entry Four .two) : Pat Four :=
  .cons (.bit e₁) (.cons e₂ (.cons (.bit e₃) (.cons e₄ .nil)))

/-- By the pattern, by the list of inputs, and by REP37's count of the guard. -/
def counts (cs : List (Con Four)) : Option Nat × Nat × Nat :=
  ((normalise cs).map fun P => 2 ^ P.bits * 5 ^ P.wholes, (Inputs.all Four).countP fun ρ => cs.all (sat ρ), (guard cs).ways true)

/-! ## Accepted -/

theorem nothing : normalise ([] : List (Con Four)) = some (row (.name b) .open (.name c) .open) := rfl

/-- **A chain of aliases.** The four places have one name, and `u` stays open: 2 * 5. -/
def chain : List (Con Four) := [.eq b c, .eq c (.fst t), .eq (.fst t) (.snd t)]
theorem chain_pattern :
    normalise chain = some (row (.name (.snd t)) (.two (.name (.snd t)) (.name (.snd t))) (.name (.snd t)) .open) := rfl
theorem chain_counts : counts chain = (some 10, 10, 10) := by decide

/-- The same in another order, with one equality written twice and one the other way round. The name is another place, and the
solutions are the same. -/
def chain' : List (Con Four) := [.eq (.snd t) (.fst t), .eq (.fst t) c, .eq c (.snd t), .eq c b]
theorem chain_pattern' : normalise chain' = some (row (.name b) (.two (.name b) (.name b)) (.name b) .open) := rfl
theorem chain_counts' : counts chain' = (some 10, 10, 10) := by decide

/-- **Unused places.** Only the constructor of `t` is asked. Its bits are two classes that no equality names: 2 * 4 * 2 * 5. -/
theorem unused_pattern :
    normalise [.isTwo t] = some (row (.name b) (.two (.name (.fst t)) (.name (.snd t))) (.name c) .open) := rfl
theorem unused_counts : counts [.isTwo t] = (some 80, 80, 80) := by decide

/-- **A class fixed by a literal**, before or after its places are joined. No name is left of it. -/
def fixed : List (Con Four) := [.eq b (.fst t), .lit (.fst t) true, .eq b (.snd u)]
theorem fixed_pattern : normalise fixed
    = some (row (.lit true) (.two (.lit true) (.name (.snd t))) (.name c) (.two (.name (.fst u)) (.lit true))) := rfl
theorem fixed_counts : counts fixed = (some 8, 8, 8) := by decide

/-- A cycle without tests is no contradiction: 2 * 5 * 5. -/
theorem cycle_counts : counts [.eq b c, .eq c b, .eq b b] = (some 50, 50, 50) := by decide

/-- A `none` counts once, whatever its two bits would be. -/
theorem none_counts : counts [.isNone t, .eq b c] = (some 10, 10, 10) := by decide

/-! ## Contradictions -/

/-- **A cycle whose tests contradict each other.** Without the last constraint there are solutions. -/
def broken : List (Con Four) := [.lit b true, .eq b (.fst t), .eq (.fst t) (.snd u), .lit (.snd u) false]
theorem broken_none : normalise broken = none := rfl
theorem broken_counts : counts broken = (none, 0, 0) := by decide
theorem unbroken_counts : counts (broken.take 3) = (some 8, 8, 8) := by decide

/-- **A bit below `none`**, in either order, and also in an equality of the place with itself. -/
theorem forbidden : [[.isNone t, .lit (.fst t) true], [.lit (.fst t) true, .isNone t], [.isNone t, .eq (.fst t) (.fst t)],
    [.isNone t, .eq b (.snd t)]].map (counts ·) = [(none, 0, 0), (none, 0, 0), (none, 0, 0), (none, 0, 0)] := by decide

/-- So an equality of a place with itself isn't trivial. It says that the bit is there: 4 of the 5 values. -/
theorem reflexive : counts [.eq (.fst t) (.fst t)] = (some 80, 80, 80) := by decide

/-! ## The premises -/

/-- **Broken control: a test that ignores a missing bit.** "If `t` has a first bit, it is true" leaves 3 of the 5 values of
`t`. No
pattern counts 3, so this can't be a constraint here. Such a condition needs one pattern for each constructor. -/
theorem no_vacuous : ((Inputs.all [.two]).countP fun ρ => (read ρ (.fst .here)).getD true) = 3 ∧ ∀ P : Pat [.two],
    2 ^ P.bits * 5 ^ P.wholes ≠ 3 := by
  refine ⟨by decide, fun P h => ?_⟩
  cases hw : P.wholes with
  | zero =>
    rw [hw] at h
    match hb : P.bits with
    | 0 | 1 => rw [hb] at h; exact absurd h (by decide)
    | n + 2 => rw [hb, Nat.pow_succ, Nat.pow_succ] at h; have := Nat.pow_pos (n := n) (Nat.two_pos); omega
  | succ n =>
    rw [hw, Nat.pow_succ] at h
    have := Nat.mul_pos (Nat.pow_pos (n := P.bits) Nat.two_pos) (Nat.pow_pos (n := n) (show 0 < 5 by decide))
    rw [← Nat.mul_assoc] at h; omega

/-- **Broken control: a pattern that isn't solved.** Two bits have each other's names. The formula counts no class, but the
four free
choices give four different inputs. -/
def crossed : Pat [.bit, .bit] := .cons (.bit (.name (.bit (.there .here)))) (.cons (.bit (.name (.bit .here))) .nil)

theorem crossed_counts : 2 ^ crossed.bits * 5 ^ crossed.wholes = 1
    ∧ ((Inputs.all [.bit, .bit]).map fun ρ => (crossed.inst (envOf ρ)).get .here) = [false, true, false, true] := by decide

theorem crossed_unsolved : ¬ Solved crossed := fun h => by
  have := h (.bit .here) (.bit (.there .here)) rfl
  cases this

/-- Counting places instead of names: `chain` has four places with a name, but one class. -/
theorem places : ∃ P, normalise chain = some P ∧ P.bits = 1
    ∧ ([b, c, .fst t, .snd t].countP fun p => (P.at p).isSome) = 4 := ⟨_, rfl, by decide, by decide⟩

/-! ## Axioms -/

/-- info: 'Cleap.REP48.inst_fits' does not depend on any axioms -/
#guard_msgs in #print axioms inst_fits
/-- info: 'Cleap.REP48.subst_adds' does not depend on any axioms -/
#guard_msgs in #print axioms subst_adds
/-- info: 'Cleap.REP48.join_adds' does not depend on any axioms -/
#guard_msgs in #print axioms join_adds
/-- info: 'Cleap.REP48.steps_adds' depends on axioms: [propext] -/
#guard_msgs in #print axioms steps_adds
/-- info: 'Cleap.REP48.normalise_solved' depends on axioms: [propext] -/
#guard_msgs in #print axioms normalise_solved
/-- info: 'Cleap.REP48.normalise_some' depends on axioms: [propext] -/
#guard_msgs in #print axioms normalise_some
/-- info: 'Cleap.REP48.normalise_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms normalise_none
/-- info: 'Cleap.REP48.inst_unique' does not depend on any axioms -/
#guard_msgs in #print axioms inst_unique
/-- info: 'Cleap.REP48.same_class' depends on axioms: [propext] -/
#guard_msgs in #print axioms same_class
/-- info: 'Cleap.REP48.fixed_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms fixed_iff
/-- info: 'Cleap.REP48.count_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_normal
/-- info: 'Cleap.REP48.count_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms count_none
/-- info: 'Cleap.REP48.eval_guard' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms eval_guard
/-- info: 'Cleap.REP48.ways_guard' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ways_guard
/-- info: 'Cleap.Tests.REP48Patterns.nothing' does not depend on any axioms -/
#guard_msgs in #print axioms nothing
/-- info: 'Cleap.Tests.REP48Patterns.chain_pattern' does not depend on any axioms -/
#guard_msgs in #print axioms chain_pattern
/-- info: 'Cleap.Tests.REP48Patterns.chain_counts' does not depend on any axioms -/
#guard_msgs in #print axioms chain_counts
/-- info: 'Cleap.Tests.REP48Patterns.chain_pattern'' does not depend on any axioms -/
#guard_msgs in #print axioms chain_pattern'
/-- info: 'Cleap.Tests.REP48Patterns.chain_counts'' does not depend on any axioms -/
#guard_msgs in #print axioms chain_counts'
/-- info: 'Cleap.Tests.REP48Patterns.unused_pattern' does not depend on any axioms -/
#guard_msgs in #print axioms unused_pattern
/-- info: 'Cleap.Tests.REP48Patterns.unused_counts' does not depend on any axioms -/
#guard_msgs in #print axioms unused_counts
/-- info: 'Cleap.Tests.REP48Patterns.fixed_pattern' does not depend on any axioms -/
#guard_msgs in #print axioms fixed_pattern
/-- info: 'Cleap.Tests.REP48Patterns.fixed_counts' does not depend on any axioms -/
#guard_msgs in #print axioms fixed_counts
/-- info: 'Cleap.Tests.REP48Patterns.cycle_counts' does not depend on any axioms -/
#guard_msgs in #print axioms cycle_counts
/-- info: 'Cleap.Tests.REP48Patterns.none_counts' does not depend on any axioms -/
#guard_msgs in #print axioms none_counts
/-- info: 'Cleap.Tests.REP48Patterns.broken_none' does not depend on any axioms -/
#guard_msgs in #print axioms broken_none
/-- info: 'Cleap.Tests.REP48Patterns.broken_counts' does not depend on any axioms -/
#guard_msgs in #print axioms broken_counts
/-- info: 'Cleap.Tests.REP48Patterns.unbroken_counts' does not depend on any axioms -/
#guard_msgs in #print axioms unbroken_counts
/-- info: 'Cleap.Tests.REP48Patterns.forbidden' does not depend on any axioms -/
#guard_msgs in #print axioms forbidden
/-- info: 'Cleap.Tests.REP48Patterns.reflexive' does not depend on any axioms -/
#guard_msgs in #print axioms reflexive
/-- info: 'Cleap.Tests.REP48Patterns.no_vacuous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_vacuous
/-- info: 'Cleap.Tests.REP48Patterns.crossed_counts' does not depend on any axioms -/
#guard_msgs in #print axioms crossed_counts
/-- info: 'Cleap.Tests.REP48Patterns.crossed_unsolved' does not depend on any axioms -/
#guard_msgs in #print axioms crossed_unsolved
/-- info: 'Cleap.Tests.REP48Patterns.places' does not depend on any axioms -/
#guard_msgs in #print axioms places

end Cleap.Tests.REP48Patterns
