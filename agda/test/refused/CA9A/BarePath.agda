{-# OPTIONS --safe --cubical --guardedness #-}

-- A client moved along a path of bare carriers goes where that path says. The crossed one breaks the observation that
-- holds along the labelled path.
-- expect: UnequalTerms
module CA9A.BarePath where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (ua)
open import Agda.Builtin.Nat using (Nat)
open import Interface.Choice
open import Univalence.Bridge using (asEquiv)
open import CA9A.Structured

accepted : fst (moved Weight side-weight) (straightTo left) ≡ 0
accepted = refl

refused : subst (λ X → X → Nat) (ua (asEquiv crossed)) (fst side-weight) (straightTo left) ≡ 0
refused = refl
