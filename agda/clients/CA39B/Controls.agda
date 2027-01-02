{-# OPTIONS --safe --cubical-compatible #-}

module CA39B.Controls where

open import Kics.Base
open import CA35B.Language
open import CA38B.Fast using (two)
open import CA39B.Stops using (early)
open import CA39B.Caller using (select)

two-needed : Request
two-needed = not-both 1 0 ∷ not-both 2 2 ∷ []

both : select (meant two-needed) 2 ≡ just (two 1 0 2 2 [])
both = refl

-- The zero in the last row witnesses activity. The zero in row 2
-- cannot stand in for a positive answer at depth 2.
sample : Bool → Condition
sample _ 1 1 = true
sample _ 2 1 = true
sample _ 2 0 = true
sample a 3 1 = a
sample _ 4 0 = true
sample _ _ _ = false

zero-ended : early (sample true) 4 ≡ true
zero-ended = refl

not-a-stop : early (sample false) 4 ≡ false
not-a-stop = refl

large : select (holds (y-equals 1)) 40 ≡ nothing
large = refl
