import Cleap.Source.Witnesses
theorem CleapLibraryModule.Cleap.Source.PairObs.source : True := trivial

/-!
# The observation of a pair result (step P3.4, I5)

doc/TASK-P3.md F5–F7, I5. Before any instance for a pair-valued result is built (F8), this
module states at the source what such a result means, and pins it on four expressions.

**Specification.** The observation of a closed pair expression `e : Tm [] (.pair a b)` is
`Obs e`, the total pairs it derives (S1e). Read as a relation between the fields, it is the
**joint** relation (F5): `(u, v)` is observed when one derivation, under one environment, makes
the first field `u` and the second `v`. A variable bound once (an unknown, `let x := free`) is
one value at every use, so two fields that read it are related (F5: named public variables sit
in the same relation); an unknown used only inside a field is private to it and quantified
there. A field's observation alone is not the pair's (F7): `snd_of_pair` gives a field's
observations from the pair's, not back.

**Demand** (F6). Internal observation is demand-sensitive: `fst (zero, failed)` observes `zero`
(`Examples.e5_obs`), but `(zero, failed)` has no total pair (`zeroFailed_obs`), although it
derives the half-defined pair `(zero, ⊥)`. The source therefore needs no notion of a half-defined pair
beyond the approximate values it already has: a half-defined pair is a derivation, never an
observation.

I5's four cases:
* `let x := free; (x, x)`: the diagonal (`sharedFree_obs`);
* `(free, free)`: all four pairs (`twoFree_obs`);
* `(zero, failed)`: nothing total (`zeroFailed_obs`);
* `fst (zero, failed)`: `zero` (`Examples.e5_obs`, restated as `fstZeroFailed_obs`).
-/

namespace Cleap.Source

namespace PairObs

open Examples (v0)

/-- `let x := free; (x, x)`: one shared unknown bit in both fields. -/
def sharedFree : Tm [] (.pair .bit .bit) := .let_ .free (.pair v0 v0)
/-- `(free, free)`: two independent unknown bits. -/
def twoFree : Tm [] (.pair .bit .bit) := .pair .free .free
/-- `(zero, failed)`. -/
def zeroFailed : Tm [] (.pair .bit .bit) := .pair .zero .failed
/-- `fst (zero, failed)`. -/
def fstZeroFailed : Tm [] .bit := .fst zeroFailed

/-- **I5.** A shared unknown: the diagonal. -/
theorem sharedFree_obs (v : Val (.pair .bit .bit)) :
    Obs sharedFree v ↔ v = .pair .zero .zero ∨ v = .pair .one .one := by
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨u, _, hb⟩ := Derives.let_iff.mp h
    rcases Derives.pair_iff.mp hb with rfl | ⟨v₁, v₂, rfl, h₁, h₂⟩
    · cases ht
    · obtain ⟨t₁, t₂⟩ := Total.pair_iff.mp ht
      have e₁ : v₁ = u := t₁.le_eq (Derives.var_iff.mp h₁)
      have e₂ : v₂ = u := t₂.le_eq (Derives.var_iff.mp h₂)
      subst e₁; subst e₂
      rcases Total.bit_iff.mp t₁ with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨.pair .zero .zero,
        Derives.let_iff.mpr ⟨.zero, .free, .pair (.var (.refl _)) (.var (.refl _))⟩⟩
    · exact ⟨.pair .one .one,
        Derives.let_iff.mpr ⟨.one, .free, .pair (.var (.refl _)) (.var (.refl _))⟩⟩

/-- **I5.** Two independent unknowns: every pair of bits. -/
theorem twoFree_obs (v : Val (.pair .bit .bit)) :
    Obs twoFree v ↔ v = .pair .zero .zero ∨ v = .pair .zero .one ∨ v = .pair .one .zero ∨
      v = .pair .one .one := by
  constructor
  · rintro ⟨ht, h⟩
    rcases Derives.pair_iff.mp h with rfl | ⟨v₁, v₂, rfl, _, _⟩
    · cases ht
    · obtain ⟨t₁, t₂⟩ := Total.pair_iff.mp ht
      rcases Total.bit_iff.mp t₁ with rfl | rfl <;> rcases Total.bit_iff.mp t₂ with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact ⟨.pair (by constructor) (by constructor), .pair .free .free⟩

/-- **I5, F6.** `(zero, failed)` observes nothing: a request for the total pair demands the
failed field. -/
theorem zeroFailed_obs (v : Val (.pair .bit .bit)) : ¬ Obs zeroFailed v := by
  rintro ⟨ht, h⟩
  rcases Derives.pair_iff.mp h with rfl | ⟨v₁, v₂, rfl, _, h₂⟩
  · cases ht
  · obtain ⟨_, t₂⟩ := Total.pair_iff.mp ht
    exact t₂.ne_bot (Derives.failed_iff.mp h₂)

/-- **F6.** It still derives the half-defined pair `(zero, ⊥)`: a derivation, not an observation. -/
theorem zeroFailed_partial : Derives .nil zeroFailed (.pair .zero .bot) := .pair .zero .bot

/-- **I5, F6.** `fst (zero, failed)` observes `zero`: the projection demands its field only. -/
theorem fstZeroFailed_obs (v : Val .bit) : Obs fstZeroFailed v ↔ v = .zero :=
  Examples.e5_obs v

/-- **F7.** A field's observations follow from the pair's (one derivation gives the field's),
under the projection; the converse fails (`zeroFailed_obs` against `fstZeroFailed_obs`). -/
theorem fst_of_pair {a b : Ty} {e : Tm [] (.pair a b)} {u : Val a} {v : Val b}
    (h : Obs e (.pair u v)) : Obs (.fst e) u := by
  obtain ⟨ht, hd⟩ := h
  obtain ⟨tu, _⟩ := Total.pair_iff.mp ht
  exact ⟨tu, .fst (Derives.mono hd (.pair (Le.refl u) .bot))⟩

theorem snd_of_pair {a b : Ty} {e : Tm [] (.pair a b)} {u : Val a} {v : Val b}
    (h : Obs e (.pair u v)) : Obs (.snd e) v := by
  obtain ⟨ht, hd⟩ := h
  obtain ⟨_, tv⟩ := Total.pair_iff.mp ht
  exact ⟨tv, .snd (Derives.mono hd (.pair .bot (Le.refl v)))⟩

end PairObs

end Cleap.Source

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Source.PairObs.sharedFree_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Source.PairObs.sharedFree_obs
/-- info: 'Cleap.Source.PairObs.twoFree_obs' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Source.PairObs.twoFree_obs
/-- info: 'Cleap.Source.PairObs.zeroFailed_obs' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Source.PairObs.zeroFailed_obs
