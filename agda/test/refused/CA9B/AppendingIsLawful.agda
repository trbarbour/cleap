{-# OPTIONS --safe --cubical-compatible #-}

-- The faulty store has no proof of the contract. The two other laws are accepted,
-- and so is the lists' proof of the law that fails here.
-- expect: UnequalTerms
-- because: != find _≟_ (s ++ (k , v) ∷ []) k
module CA9B.AppendingIsLawful where

open import Kics.Base
open import CA9B.Keys
open import CA9B.Contract
open import CA9B.Stores
open import CA9B.Laws
open import CA9B.Controls

lawful-lists : Lawful (lists _≟_ Nat)
lawful-lists = record
  { empties = fst appending-keeps
  ; same    = λ k v s → pick-yes (k ≟ k) refl
  ; others  = λ k v s j k≢j → pick-no (k ≟ j) k≢j
  }

lawful-appending : Lawful (appending _≟_ Nat)
lawful-appending = record
  { empties = fst appending-keeps
  ; same    = λ k v s → pick-yes (k ≟ k) refl
  ; others  = snd appending-keeps
  }
