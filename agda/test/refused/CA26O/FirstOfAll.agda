{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26O: the first key of a list is claimed to be the first of CA19F's list also where
-- it comes again.
-- expect: UnequalTerms
-- because: false != true
module CA26O.FirstOfAll where

open import Kics.Base
open import CA25A.Use using (led-by)
open import CA19F.Program using (distinct)
open import CA26O.Controls using (a; b; c)
open import CA26O.Use

accepted : led-by (leader-of (a ∷ b ∷ a ∷ c ∷ [])) (c ∷ []) ≡ led-by (distinct (a ∷ b ∷ a ∷ c ∷ [])) (c ∷ [])
accepted = refl

wrong : led-by (a ∷ b ∷ a ∷ c ∷ []) (c ∷ []) ≡ led-by (distinct (a ∷ b ∷ a ∷ c ∷ [])) (c ∷ [])
wrong = refl
