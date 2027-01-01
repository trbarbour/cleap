{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37N: of two references to no place the first one is refused, not the smaller one.
-- expect: UnequalTerms
-- because: !=
module CA37N.SecondFirst where

open import Kics.Base
open import CA34T.Once using (dangling)
open import CA37N.Quick

accepted : resolved-quickly (7 ∷ 8 ∷ []) (just 9 ∷ just 2 ∷ []) ≡ inl (dangling 9)
accepted = refl

refused : resolved-quickly (7 ∷ 8 ∷ []) (just 9 ∷ just 2 ∷ []) ≡ inl (dangling 2)
refused = refl
