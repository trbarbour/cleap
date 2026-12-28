{-# OPTIONS --safe --cubical-compatible #-}

-- A page that wasn't sent and whose search wasn't kept, offered with a text that costs no replay.
-- expect: UnequalTerms
-- because: 8 != 0 of type Nat
module CA30M.NoReplay where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited using (there)
open import CA27I.Controls using (wide)
open import CA29K.Controls using (frame; last-size; Result; ok; remade; makes; in-place; no-more; last)
open import CA29K.Frames using (notice; full)
open import CA29K.Room
open import CA30M.Returning
open import CA30M.Compared
open import CA30M.Controls


opaque
  unfolding more-counted more-countedᶜ from-list

  accepted : run keep-it 5 22 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Two list list) ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 10 withheld ∷ no-more ∷ last 1 0 6 ∷ last 0 8 8 ∷ []) , 23 + (last-size 0 8 + last-size 1 6))
  accepted = refl

  refused′ : run keep-it 5 22 99 (34 + (last-size 0 18 + last-size 1 6)) 2 (Two list list) ≡ ((in-place 0 8 ∷ in-place 1 6 ∷ remade 8 (ok there) ∷ remade 6 (ok there) ∷ makes 10 withheld ∷ no-more ∷ last 1 0 6 ∷ last 0 0 8 ∷ []) , 23 + (last-size 0 8 + last-size 1 6))
  refused′ = refl
