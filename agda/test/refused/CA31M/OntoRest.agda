{-# OPTIONS --safe --cubical-compatible #-}

-- A desk that forgets a last frame when it comes back, offered with the size of what the right one sends.
-- expect: UnequalTerms
-- because: 173 != 171 of type Nat
module CA31M.OntoRest where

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

opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : snd (run keep-it 9 22 (52 + three 8 8 6) (Mixed list list ++ tell 0 (work 9) ∷ text-of 0 ∷ [])) ≡ 51 + three 8 8 6
  accepted = refl

  refused′ : snd (counted (W.serve-by W.onto-rest 9 (says wide (Mixed list list ++ tell 0 (work 9) ∷ text-of 0 ∷ [])) (desk 22 (52 + three 8 8 6)))) ≡ 51 + three 8 8 6
  refused′ = refl
