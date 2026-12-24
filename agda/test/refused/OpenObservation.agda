{-# OPTIONS --safe --cubical --guardedness #-}

-- On branches of a variable type the transported observation is stuck, though the
-- transported conversion itself is not (`forward-reduces`).
-- expect: UnequalTerms
-- because: of type B
module OpenObservation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (ua)
open import Interface.Choice
open import Univalence.Bridge using (asEquiv)
open import Univalence.Choice

stuck : {B : Type} (l r : B) → subst Pick (ua (asEquiv straight)) pickSide c0 l r ≡ pickCode c0 l r
stuck l r = refl
