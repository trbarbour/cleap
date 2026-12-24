{-# OPTIONS --safe --cubical --guardedness #-}

-- What an equivalence of derivations keeps, and what it doesn't. `0 ⁇ 0` has two
-- derivations, one distinct value, and one proof that there is a value at all. And
-- the two derivations may be swapped, for a client that counts them alone.
module Univalence.Occurrences where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Univalence
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Equality using (eqToPath; pathToEq; pathToEq-eqToPath)
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr)
open import Cubical.Data.SumFin using (Fin)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.PropositionalTruncation as Trunc using (∥_∥₁; ∣_∣₁; squash₁)

import Kics.Base as K
import Kics.Bag as K
open import Kics.Runtime using (Tree; ret; choice; Derivation; NoAnswer; ID)
open import Link.Follow using (Corresponds)
open import Orders using (WentLeft; coin-first; by-correspondence)

k : ID
k = K.[]

twoZeros : Tree ℕ
twoZeros = choice k (ret 0) (ret 0)

Zero : Type
Zero = Derivation K.[] twoZeros 0

private
  one-way : {m n : ℕ} → isProp (m K.≡ n)
  one-way p q = sym (pathToEq-eqToPath p) ∙ cong pathToEq (isSetℕ _ _ (eqToPath p) (eqToPath q)) ∙ pathToEq-eqToPath q

  right≢left : K.just K.true K.≡ K.just K.false → ⊥
  right≢left ()

swap : Zero ≃ Zero
swap = isoToEquiv (iso turn turn back back)
  where
  turn : Zero → Zero
  turn (K.inl p) = K.inr p
  turn (K.inr p) = K.inl p
  back : (d : Zero) → turn (turn d) ≡ d
  back (K.inl p) = refl
  back (K.inr p) = refl

------------------------------------------------------------------------
-- The client that counts is content with the swap

Count : Type → Type
Count D = Σ[ n ∈ ℕ ] (D ≃ Fin n)

two : Count Zero
two = 2 , isoToEquiv (iso
  (λ { (K.inl _) → inl tt ; (K.inr _) → inr (inl tt) })
  (λ { (inl _) → K.inl K.refl ; (inr (inl _)) → K.inr K.refl })
  (λ { (inl _) → refl ; (inr (inl _)) → refl })
  (λ { (K.inl p) → cong K.inl (one-way K.refl p) ; (K.inr p) → cong K.inr (one-way K.refl p) }))

counted : Count Zero
counted = subst Count (ua swap) two

still-two : fst counted ≡ 2
still-two = refl

------------------------------------------------------------------------
-- The client that looks at the choice is not. The family is the one that both
-- trees of Orders use, here on both sides of the swap.

Left : Zero → Type
Left = WentLeft K.[] twoZeros k

no-families : PathP (λ n → ua swap n → Type) Left Left → ⊥
no-families f = right≢left (transport (ua→⁻ f (K.inl K.refl)) K.refl)

-- Nor is there any map from the one family to the other above it.
no-law : ((d : Zero) → Left d → Left (equivFun swap d)) → ⊥
no-law f = right≢left (f (K.inl K.refl) K.refl)

------------------------------------------------------------------------
-- Occurrences, distinct values, mere existence

not-one : isProp Zero → ⊥
not-one p = subst Side (p (K.inl K.refl) (K.inr K.refl)) tt
  where
  Side : Zero → Type
  Side (K.inl _) = Unit
  Side (K.inr _) = ⊥

-- The values that have a derivation, however many each has.
Values : Type
Values = Σ[ n ∈ ℕ ] ∥ Derivation K.[] twoZeros n ∥₁

one-value : isContr Values
one-value = (0 , ∣ K.inl K.refl ∣₁) , λ { (n , d) → Σ≡Prop (λ _ → squash₁) (Trunc.rec (isSetℕ 0 n) zero-is d) }
  where
  zero-is : {n : ℕ} → Derivation K.[] twoZeros n → 0 ≡ n
  zero-is (K.inl p) = eqToPath p
  zero-is (K.inr p) = eqToPath p

exists : isContr ∥ Zero ∥₁
exists = ∣ K.inl K.refl ∣₁ , squash₁ _

------------------------------------------------------------------------
-- For absence the difference disappears: to refute every derivation is to refute
-- that there is one. No count and no fuel can be read off either.

module _ {A : Type} (t : Tree A) (v : A) where
  refutations : (Derivation K.[] t v → ⊥) ≃ (∥ Derivation K.[] t v ∥₁ → ⊥)
  refutations = propBiimpl→Equiv (isPropΠ λ _ → Empty.isProp⊥) (isPropΠ λ _ → Empty.isProp⊥)
    (Trunc.rec Empty.isProp⊥) (λ f d → f ∣ d ∣₁)

nothing-there : ∥ Derivation K.[] coin-first K.tt ∥₁ → ⊥
nothing-there = equivFun (refutations coin-first K.tt) (λ d → none (by-correspondence K.tt d))
  where
  none : K.⊥ → ⊥
  none ()
