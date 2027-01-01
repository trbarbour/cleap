{-# OPTIONS --safe --cubical-compatible #-}

-- Agda doesn't compute with the numeral of an unknown number. So this is a premise of CA38J.Printed.
-- For a given number it is computed (`CA38J.Controls.numbered`).
-- expect: UnequalTerms
-- because: primStringToList (primShowNat n) !=
module CA38J.StringsByComputation where

open import Kics.Base
open import Agda.Builtin.String using (primStringToList; primShowNat)
open import CA38J.Lines using (decimal)

numbered : (n : Nat) → primStringToList (primShowNat n) ≡ decimal n
numbered n = refl
