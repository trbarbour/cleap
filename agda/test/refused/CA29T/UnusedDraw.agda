{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29T: The bill with a draw that the query doesn't use isn't its price.
-- expect: UnequalTerms
-- because: 3 != 5
module CA29T.UnusedDraw where

open import Kics.Base
open import CA19F.Package using (tree)
open import CA19F.Queries using (wider-offer)
open import CA27O.Controls using (four)
open import CA29T.Controls using (x-row; w-row; y-row; least)
open import CA29T.Price

its-least : Nat
its-least = least 9 0 [] (tree wider-offer [] (four 2 2 2 1))

accepted : its-least ≡ bill [] (x-row ∷ y-row ∷ [])
accepted = refl

wrong : its-least ≡ bill [] (x-row ∷ w-row ∷ y-row ∷ [])
wrong = refl
