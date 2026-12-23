{-# OPTIONS --safe --cubical --guardedness #-}

-- The transported operation does not reduce on variables.
-- expect: UnequalTerms
-- because: != l of type B
module Transport where

open import Cubical.Foundations.Prelude
open import Univalence.Selection

stuck : {B : Type} (l r : B) → Selector.select (transported B) #0 l r ≡ l
stuck l r = refl
