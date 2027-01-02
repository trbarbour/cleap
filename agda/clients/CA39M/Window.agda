{-# OPTIONS --safe --cubical-compatible #-}

module CA39M.Window where

open import Kics.Base
open import CA37M.Places

-- Leave one or two places after taking each remaining answer.
fits : Nat → List Nat → Bool
fits zero (_ ∷ []) = true
fits zero (_ ∷ _ ∷ []) = true
fits (suc k) (_ ∷ ns) = fits k ns
fits _ _ = false

has : Nat → List Places → Bool
has k [] = false
has k (places ns zero ∷ ps) = _||_ (fits k ns) (has k ps)
has k (places ns (suc w) ∷ ps) = has k ps

range : Nat → List Places → Bool
range zero ps = has zero ps
range (suc k) ps = _&&_ (has (suc k) ps) (range k ps)

-- Check only possible prefixes. k is the number of answers still allowed.
window : Nat → Nat → List Places → Bool
window zero k [] = true
window zero k (p ∷ ps) = range k (p ∷ ps)
window (suc d) zero ps = window d zero (from-each false ps)
window (suc d) (suc k) ps = _&&_ (window d (suc k) (from-each false ps)) (window d k (from-each true ps))
