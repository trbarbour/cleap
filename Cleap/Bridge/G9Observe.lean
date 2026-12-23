import Cleap.Source.Semantics

/-!
# Cleap.Bridge.G9Observe: what is claimed for a pair with undefined parts (step G9.5)

doc/TASK-G9.md G9.5, D8, C5; Fable's ruling on G9 (4). The graph claims are about total results.
Step G8's open projection identifies an undefined pair `⊥` with the known pair `(⊥, ⊥)` of two
undefined fields (REPORT-G8 F3). This module fixes what is and isn't claimed for a value with undefined parts;
the statement in the owner's documentation is in `Cleap/Std/ProdProj.lean` ("What is and is not
claimed for a pair with undefined parts").

* **C5** (`c5_separates`): the two undefined values are **not** interchangeable. The source's
  information order separates them: at `x = (⊥, ⊥)` the term `x` derives `(⊥, ⊥)`; at `x = ⊥` it
  does not. The observation is the value itself, whose outer constructor is known in one case and
  not in the other.
* **The brief's context does not exist in `Tm`** (recorded as a disagreement, REPORT-G9): no term
  former of the source language inspects a pair's constructor. `fst`/`snd` are lazy (both undefined
  values project to only `⊥`: `fst_bot_iff`, `fst_pairBot_iff`), `=:=` needs a total value,
  `atom`/`checked` read numbers. The one context that would inspect it, a strict pair `match`, is
  refused by `source%` on a pair that may fail (pinned in `Cleap/Bridge/ExtractTests.lean`, `ignoresPair`);
  on an unknown pair, which always has its constructor, it is read (step G15.1).
* **Not claimed**: that no source context separates the two at a **total** observation. We believe
  it (an induction on `Derives` with a relation swapping `⊥` and `(⊥, ⊥)` at pair positions), but it
  is not proved here; it is a conjecture of REPORT-G9.
-/

namespace Cleap.Bridge.G9Observe

open Cleap.Source

/-- The environment of one pair variable holding `u`. -/
abbrev envP {a b : Ty} (u : Val (.pair a b)) : Env [.pair a b] := .cons u .nil

/-- **C5**: an undefined pair and the known pair of two undefined fields are distinguished by the
source: the variable derives `(⊥, ⊥)` at the second and not at the first. -/
theorem c5_separates {a b : Ty} :
    Derives (envP (.pair .bot .bot : Val (.pair a b))) (.var .here) (.pair .bot .bot) ∧
      ¬ Derives (envP (.bot : Val (.pair a b))) (.var .here) (.pair .bot .bot) := by
  refine ⟨Derives.var_iff.mpr (Le.refl _), fun h => ?_⟩
  have h' := Derives.var_iff.mp h
  cases h'

/-- The lazy first projection does not separate them: at `x = ⊥` it derives only `⊥` ... -/
theorem fst_bot_iff {a b : Ty} (v : Val a) :
    Derives (envP (.bot : Val (.pair a b))) (.fst (.var .here)) v ↔ v = .bot := by
  rw [Derives.fst_iff, Derives.var_iff]
  constructor
  · rintro (h | h)
    · exact h
    · cases h
  · exact .inl

/-- ... and at `x = (⊥, ⊥)` too. -/
theorem fst_pairBot_iff {a b : Ty} (v : Val a) :
    Derives (envP (.pair .bot .bot : Val (.pair a b))) (.fst (.var .here)) v ↔ v = .bot := by
  rw [Derives.fst_iff, Derives.var_iff]
  constructor
  · rintro (h | h)
    · exact h
    · cases h with | pair h₁ _ => exact Le.bot_iff.mp h₁
  · exact .inl

end Cleap.Bridge.G9Observe

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.G9Observe.c5_separates' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Bridge.G9Observe.c5_separates
/-- info: 'Cleap.Bridge.G9Observe.fst_bot_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.G9Observe.fst_bot_iff
/-- info: 'Cleap.Bridge.G9Observe.fst_pairBot_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.G9Observe.fst_pairBot_iff
