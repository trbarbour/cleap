{-# OPTIONS --safe --cubical-compatible #-}

-- The client compares providers of ONE expression. Two that yield the same value aren't enough.
-- expect: UnequalTerms
-- because: (zeroᵉ ⁇ᵉ zeroᵉ) != zeroᵉ of type
module CA11A.TwoExpressions where

open import Kics.Base
open import Meaning.Demand
open import CA10A.Consumer

module _ (p : Provided {nat} zeroᵉ) (q : Provided {nat} (zeroᵉ ⁇ᵉ zeroᵉ)) where

  accepted : Maybe (List Nat)
  accepted = places p p

  refused : Maybe (List Nat)
  refused = places p q
