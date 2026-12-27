{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29T: Two draws with the same keys. The second one pays nothing, so the least fuel is
-- less than the bill.
-- expect: UnequalTerms
-- because: 2 != 4
module CA29T.SharedKey where

open import Kics.Base
open import CA29T.Controls using (twice; least)
open import CA29T.Price

its-least : Rows → Nat
its-least rows = least 9 0 [] (forced rows)

accepted : its-least (plan (2 ∷ 2 ∷ []) []) ≡ bill [] (plan (2 ∷ 2 ∷ []) [])
accepted = refl

wrong : its-least twice ≡ bill [] twice
wrong = refl
