import Cleap.Std.Prod
import Cleap.Tests.CapsuleCount
import KicsLean.CountDerivations

/-!
# Cleap.Tests.CountDerivations: what a count counts (step C5)

doc/TASK-C5.md, tests T1 to T4; `KicsLean/CountDerivations.lean`.

The programs are those of `Cleap.Tests.CapsuleCount` (the table of doc/REVIEW-39-53.md §5), which
this module imports for them and for their gates. In T2 only the count is evaluated; the number of
derivations follows from it by the theorem.
-/

namespace Cleap.Tests.CountDerivations

open Cleap.Tests
open Cleap.Tests.Exhibits
open Cleap.Tests.CapsuleCount
open Cleap.Std (N)
open KicsLean (Answer CountedCapsule CountedBag DecisionMap DerivationOf Differ Enumerates
  HasDerivation ID Normalize OpenSteps Probe Result Supply capsuleCounted groundAnswers searchAt)

attribute [local instance] Cleap.Tests.Capsule.instGroundReadLN

/-! ## T1: two broken searches -/

/-- `0 ⁇ 0` and the constant 0, as runs. -/
def two0 : KicsLean.Program KicsLean.N.L := fun _ s => zeroZero (Supply.id (0 :: s))
def one0 : KicsLean.Program KicsLean.N.L := fun _ _ => .zero

/-- A search that merges answers with equal values. -/
def merging (P : KicsLean.Program KicsLean.N.L) (k budget : Nat) : List (Answer KicsLean.N.L) :=
  (searchAt P k budget).answers.foldr
    (fun a as => if as.any (fun b => a.value.toNat? == b.value.toNat?) then as else a :: as) []

/-- A search that reports each answer twice. -/
def doubling (P : KicsLean.Program KicsLean.N.L) (k budget : Nat) : List (Answer KicsLean.N.L) :=
  (searchAt P k budget).answers.flatMap fun a => [a, a]

/-- C5.2's statement holds of the real search. -/
theorem t1_real : Enumerates (HasDerivation (two0 4 Supply.root)) (searchAt two0 4 10).answers ∧
    Enumerates (HasDerivation (one0 4 Supply.root)) (searchAt one0 4 10).answers :=
  ⟨KicsLean.searchAt_enumerates _ _ _ (by decide +kernel),
    KicsLean.searchAt_enumerates _ _ _ (by decide +kernel)⟩

/-- **Merging equal values** loses a derivation of `0 ⁇ 0`. -/
theorem t1_merging : ¬ Enumerates (HasDerivation (two0 4 Supply.root)) (merging two0 4 10) := by
  intro h
  have hl := h.length_eq t1_real.1
  exact absurd hl (by decide +kernel)

/-- On the constant that search is right: the test needs `0 ⁇ 0`. -/
theorem t1_merging_constant :
    Enumerates (HasDerivation (one0 4 Supply.root)) (merging one0 4 10) := t1_real.2

/-- **Reporting twice** fails on both, by a map that occurs twice. -/
theorem t1_doubling : ¬ Enumerates (HasDerivation (two0 4 Supply.root)) (doubling two0 4 10) ∧
    ¬ Enumerates (HasDerivation (one0 4 Supply.root)) (doubling one0 4 10) :=
  ⟨fun h => absurd h.distinct (by decide +kernel), fun h => absurd h.distinct (by decide +kernel)⟩

/-! ## T2: the five programs

Each theorem speaks of any list `l` that has every derivation once, at any fuel `m` from 4 on. -/

/-- The count and the size that `countOf` shows, as facts about a decided capsule. -/
theorem of_countOf {β : Type} [DecidableEq β] {c : CountedCapsule β} {v : β} {a b : Nat}
    (h : countOf c v = some (a, b)) : ∃ B, c = .decided B ∧ B.count v = a ∧ B.size = b := by
  cases c with
  | undecided => cases h
  | decided B => cases h; exact ⟨B, rfl, rfl, rfl⟩

/-- The same for a list of ground answers. -/
theorem of_listCountOf {β : Type} [DecidableEq β] {o : Option (List β)} {v : β} {a b : Nat}
    (h : listCountOf o v = some (a, b)) : ∃ vs, o = some vs ∧ vs.count v = a ∧ vs.length = b := by
  cases o with
  | none => cases h
  | some vs => cases h; exact ⟨vs, rfl, rfl, rfl⟩

section Five

variable {m : Nat} (hm : 4 ≤ m)
include hm

/-- `zero` has one derivation, and it is one of 0. -/
theorem t2_zero {l l₀ : List (Answer N.L)}
    (h : Enumerates (HasDerivation (zeroR.run m Supply.root)) l)
    (h₀ : Enumerates (DerivationOf (zeroR.run m Supply.root) (n 0)) l₀) :
    l.length = 1 ∧ l₀.length = 1 := by
  obtain ⟨B, hB, hc, hs⟩ := of_countOf row_zero
  exact ⟨(KicsLean.capsuleCounted_size_derivations hB hm h).symm.trans hs,
    (KicsLean.capsuleCounted_count_derivations hB hm _ h₀).symm.trans hc⟩

/-- `zero <|> zero` has two, both of 0. -/
theorem t2_zero2 {l l₀ : List (Answer N.L)}
    (h : Enumerates (HasDerivation (zero2.R.run m Supply.root)) l)
    (h₀ : Enumerates (DerivationOf (zero2.R.run m Supply.root) (n 0)) l₀) :
    l.length = 2 ∧ l₀.length = 2 := by
  obtain ⟨B, hB, hc, hs⟩ := of_countOf row_zero2
  exact ⟨(KicsLean.capsuleCounted_size_derivations hB hm h).symm.trans hs,
    (KicsLean.capsuleCounted_count_derivations hB hm _ h₀).symm.trans hc⟩

/-- `let x := coin; zero` has one: the choice is never demanded. -/
theorem t2_unused {l l₀ : List (Answer N.L)}
    (h : Enumerates (HasDerivation (unused.R.run m Supply.root)) l)
    (h₀ : Enumerates (DerivationOf (unused.R.run m Supply.root) (n 0)) l₀) :
    l.length = 1 ∧ l₀.length = 1 := by
  obtain ⟨B, hB, hc, hs⟩ := of_countOf row_unused
  exact ⟨(KicsLean.capsuleCounted_size_derivations hB hm h).symm.trans hs,
    (KicsLean.capsuleCounted_count_derivations hB hm _ h₀).symm.trans hc⟩

/-- `let x := coin; (x,x)` has two, one of them of `(0,0)` and none of `(0,1)`. The pairs are built
by hand and have no gate, so the theorem is the one about the ground answers. -/
theorem t2_shared {l l₀ l₁ : List (Answer NP)}
    (h : Enumerates (HasDerivation (shared.run m Supply.root)) l)
    (h₀ : Enumerates (DerivationOf (shared.run m Supply.root) (0, 0)) l₀)
    (h₁ : Enumerates (DerivationOf (shared.run m Supply.root) (0, 1)) l₁) :
    l.length = 2 ∧ l₀.length = 1 ∧ l₁.length = 0 := by
  obtain ⟨vs, hv, hc, hs⟩ := of_listCountOf row_shared.1
  obtain ⟨vs', hv', hc', _⟩ := of_listCountOf row_shared.2.2
  exact ⟨(KicsLean.groundAnswers_length_derivations _ hm hv h).symm.trans hs,
    (KicsLean.groundAnswers_count_derivations _ hm hv _ h₀).symm.trans hc,
    (KicsLean.groundAnswers_count_derivations _ hm hv' _ h₁).symm.trans hc'⟩

/-- `(coin,coin)` has four, one of them of `(0,1)`. -/
theorem t2_two {l l₁ : List (Answer NP)}
    (h : Enumerates (HasDerivation (two.run m Supply.root)) l)
    (h₁ : Enumerates (DerivationOf (two.run m Supply.root) (0, 1)) l₁) :
    l.length = 4 ∧ l₁.length = 1 := by
  obtain ⟨vs, hv, hc, hs⟩ := of_listCountOf row_two.2.1
  exact ⟨(KicsLean.groundAnswers_length_derivations _ hm hv h).symm.trans hs,
    (KicsLean.groundAnswers_count_derivations _ hm hv _ h₁).symm.trans hc⟩

end Five

/-- The hypotheses of T2 can be met: the search's own list, here for `zero <|> zero`. -/
example : ∃ l, Enumerates (DerivationOf (zero2.R.run 4 Supply.root) (n 0)) l ∧ l.length = 2 :=
  let ⟨_, hB, hc, _⟩ := of_countOf row_zero2
  let h := KicsLean.capsuleCounted_derivationsOf hB (Nat.le_refl 4) (n 0)
  ⟨_, h.1, h.2.symm.trans hc⟩

/-! ## T3: the hypothesis is needed, and what is not a hypothesis -/

/-- A type whose probe forgets what was decided: after either alternative of a choice it goes on
under one and the same map. -/
inductive Forgetful where
  | it

instance : Normalize Forgetful where
  probe D _ := match D with
    | [] => .need (.prog [0]) [0, 0]
    | [(.prog [0], _)] => .assume (.prog [1]) [(.prog [1], .ctor 0 0)]
    | _ => .value .it

/-- **Its search reports one map twice.** -/
theorem t3_twice : (searchAt (fun _ _ => Forgetful.it) 0 10).answers.map Answer.map =
    [[(.prog [1], .ctor 0 0)], [(.prog [1], .ctor 0 0)]] := by
  decide +kernel

/-- So C5.1 fails for it, and its probe isn't lawful. -/
theorem t3_fails :
    ¬ ((searchAt (fun _ _ => Forgetful.it) 0 10).answers.map Answer.map).Nodup ∧
      ¬ OpenSteps Forgetful := by
  have h : ¬ ((searchAt (fun _ _ => Forgetful.it) 0 10).answers.map Answer.map).Nodup := by
    rw [t3_twice]; decide +kernel
  exact ⟨h, fun _ => h (KicsLean.searchAt_distinct _ _ _)⟩

/-- **A list of arities that repeats a number is harmless** (K2 of the brief expected it to break
the claim): alternatives are numbered by position. Three equal arities and three equal values give
three derivations. -/
def triple : KicsLean.Program KicsLean.N.L := fun _ s =>
  .choice (Supply.id s) [0, 0, 0] fun _ => .zero

theorem t3_repeated {l : List (Answer KicsLean.N.L)}
    (h : Enumerates (HasDerivation (triple 0 Supply.root)) l) : l.length = 3 := by
  rw [h.length_eq (KicsLean.searchAt_enumerates triple 0 10 (by decide +kernel))]
  decide +kernel

/-- **What the theorem doesn't say**: two coins given one ID by mistake have two derivations and
not four. The count is then right about the target and wrong about the source: that separate choices
get separate IDs is a property of the supply, not of the search. -/
def collided : KicsLean.Refining NP := constP fun s => .mk (coin (Supply.id s)) (coin (Supply.id s))

theorem t3_collided {l : List (Answer NP)}
    (h : Enumerates (HasDerivation (collided.run 4 Supply.root)) l) : l.length = 2 := by
  rw [h.length_eq (KicsLean.searchAt_enumerates collided.run 4 10 (by decide +kernel))]
  decide +kernel

/-! ## T4: a round that was cut -/

/-- With five nodes the search of `(coin,coin)` is cut after two answers. Each has a derivation, and
they differ at a choice. -/
theorem t4_cut :
    (searchAt two.run 4 5).flags.budgetCut = true ∧
      (searchAt two.run 4 5).answers.length = 2 ∧
      (∀ a ∈ (searchAt two.run 4 5).answers, HasDerivation (two.run 4 Supply.root) a) ∧
      ((searchAt two.run 4 5).answers.map Answer.map).Pairwise Differ :=
  ⟨by decide +kernel, by decide +kernel, KicsLean.searchAt_derives _ _ _,
    KicsLean.searchAt_differ _ _ _⟩

/-- They aren't all: the program has four (`t2_two`), so the round doesn't enumerate them. -/
theorem t4_not_all :
    ¬ Enumerates (HasDerivation (two.run 4 Supply.root)) (searchAt two.run 4 5).answers := by
  intro h
  have := h.length_eq (KicsLean.searchAt_enumerates two.run 4 10 (by decide +kernel))
  exact absurd this (by decide +kernel)

/-! ## Step C6.1: the law is the owner's, and a gate asks for it

doc/TASK-C6.md K1, T5. `Cleap/Std/` provides `OpenSteps` for the numbers, the bits and the product.
A client's own type has it by one line. Without it a count is refused, and nothing else is. -/

/-- The owners' law reaches a nested pair, for the `Normalize` instance that a search of it uses. -/
theorem c6_nested (P : KicsLean.Program (Prod.L N.L (Prod.L Bool.L N.L))) (n budget : Nat)
    (h : (searchAt P n budget).flags.budgetCut = false) :
    Enumerates (HasDerivation (P n Supply.root)) (searchAt P n budget).answers :=
  KicsLean.searchAt_enumerates P n budget h

/-- A client's type, lifted and connected, with no row for counting. -/
inductive Flag where
  | up | down
  deriving Repr, DecidableEq, Lifted

@[logic] def flags : Flag := (Flag.up <|> Flag.up)

/-- Its search and its lifted answers need no law. -/
example : (flags.R.search 4).answers.length = 2 := by decide +kernel

/--
error: count gate: `Cleap.Tests.CountDerivations.flags` is refused: its result type `Flag.L` has no instance of `KicsLean.OpenSteps`, the law of the row `counting` in the owners' contract (Cleap/Std/Contract.lean). Without it a search may report one path twice. The owner of a type `T` that is connected to a reference type provides it by `instance : KicsLean.OpenSteps T.L := KicsLean.Transport.openSteps T.L.refMaps`
-/
#guard_msgs in
count_gate flags := fun _ => .up

-- The forgetful type has no row, and can't have one (`t3_fails`).
/--
error: count gate: `Cleap.Tests.CountDerivations.flags` is refused: its result type `Forgetful` has no instance of `KicsLean.OpenSteps`, the law of the row `counting` in the owners' contract (Cleap/Std/Contract.lean). Without it a search may report one path twice. The owner of a type `T` that is connected to a reference type provides it by `instance : KicsLean.OpenSteps T.L := KicsLean.Transport.openSteps T.L.refMaps`
-/
#guard_msgs in
run_meta Cleap.Meta.requireOpenSteps `Cleap.Tests.CountDerivations.flags (Lean.mkConst ``Forgetful)

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.CountDerivations.c6_nested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms c6_nested

/-- info: 'Cleap.Tests.CountDerivations.t2_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t2_two
/-- info: 'Cleap.Tests.CountDerivations.t3_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms t3_fails

end Cleap.Tests.CountDerivations
