{-# OPTIONS --safe --cubical-compatible #-}

-- A page at 8 with 7 free, offered as one that is made and has its replay set aside.
-- expect: UnequalTerms
-- because: 0 != 8 of type Nat
module CA31M.OneLess where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited using (work)
open import CA25I.Desk using (tell; text-of)
open import CA27I.Controls using (wide)
open import CA29K.Controls using (counted)
open import CA29K.Room using (says)
open import CA30L.Kept using (Sums; owing)
open import CA30M.Returning using (keep-it; refuse-it)
open import CA31M.Controls

-- What is set aside after the long page, which is the eighth command.
aside-after : Nat → List Sums → Nat
aside-after _       []              = 0
aside-after zero    (owing _ a ∷ _) = a
aside-after (suc n) (_ ∷ ws)        = aside-after n ws

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : aside-after 7 (sums refuse-it 8 22 short (Mixed list list ++ text-of 0 ∷ [])) ≡ 8
  accepted = refl

  refused′ : aside-after 7 (sums refuse-it 8 21 short (Mixed list list ++ text-of 0 ∷ [])) ≡ 8
  refused′ = refl
