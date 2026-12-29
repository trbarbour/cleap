{-# OPTIONS --safe --cubical-compatible #-}

-- A place that isn't there, taken for a fault of the whole text. Its neighbours stand.
-- expect: UnequalTerms
-- because: inl malformed !=
module CA33I.MissingIsNoFault where

open import Kics.Base
open import CA32I.Controls using (tied)
open import CA33I.Controls
open import CA33I.Together

cut : inl malformed ≡ rests tied 5 [] (with-header 2 tied 5 (0 ∷ []) (3 ∷ (first-row ++ middle-row)))
cut = refl

refused : inl malformed ≡ rests tied 5 [] (with-header 2 tied 5 (0 ∷ []) (3 ∷ (first-row ++ (middle-row ++ last-row))))
refused = refl
