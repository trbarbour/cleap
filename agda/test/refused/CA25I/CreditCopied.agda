{-# OPTIONS --safe --cubical-compatible #-}

-- The desk whose openings each get the credit anew, offered with the charges of the right one.
-- expect: UnequalTerms
-- because: fst (sums small (anew-by 12 twice)) != 12 of type Nat
module CA25I.CreditCopied where

open import Kics.Base
open import CA11J.RoundsStores using (list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Limited using (work)
open import CA25I.Desk
open import Saved.Controls using (small)
open import CA25I.Controls
open import CA25I.Right using (sums)

opaque
  unfolding more-counted more-countedᶜ from-list

  twice : List (Command small)
  twice = opens list (at-number 10) ∷ tell 0 (work 99) ∷ opens compressed (at-number 10) ∷ tell 1 (work 99) ∷ []

  accepted : fst (sums small (from 12 1000 twice)) ≡ 12
  accepted = refl

  refused′ : fst (sums small (anew-by 12 twice)) ≡ 12
  refused′ = refl
