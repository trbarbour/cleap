{-# OPTIONS --safe --cubical-compatible #-}

-- A move that is thought to give the credit back.
-- expect: UnequalTerms
-- because: 6 != 2 of type Nat
module CA24O.MoveIsFree where

open import Kics.Base
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (from-list)
open import CA23D.Limited hiding (refused)
open import Saved.Controls using (mine)
open import Saved.Header using (as-stored; save)
open import CA24O.Controls

opaque
  unfolding more-counted from-list

  accepted : ask 16 as-stored list (save mine 1 10) (work 8 ∷ move-to list ∷ work 8 ∷ []) ≡ showed ((suspended 2 , 8) ∷ (suspended 10 , 0) ∷ (out-of-credit 2 , 8) ∷ [])
  accepted = refl

  refused : ask 12 as-stored list (save mine 1 10) (work 8 ∷ move-to list ∷ work 8 ∷ []) ≡ showed ((suspended 2 , 8) ∷ (suspended 10 , 0) ∷ (out-of-credit 2 , 8) ∷ [])
  refused = refl
