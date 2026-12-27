{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29T: A guard that lets only the first value of the first draw go on. The path that
-- pays all of the first draw is stopped, so the least fuel is less than the bill.
-- expect: UnequalTerms
-- because: 2 != 3
module CA29T.StopsEarly where

open import Kics.Base
open import CA29T.Controls using (largest-first; not-zero; least)
open import CA29T.Price

its-least : (List Nat → Bool) → Nat
its-least go = least 9 0 [] (drawn go (λ vs → vs) (plan (2 ∷ 1 ∷ []) []) [])

accepted : its-least not-zero ≡ bill [] (plan (2 ∷ 1 ∷ []) [])
accepted = refl

wrong : its-least largest-first ≡ bill [] (plan (2 ∷ 1 ∷ []) [])
wrong = refl
