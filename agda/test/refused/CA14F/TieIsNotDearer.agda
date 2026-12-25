{-# OPTIONS --safe --cubical-compatible #-}

-- The first payment costs less than the second. The second costs as much as the third.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA14F.TieIsNotDearer where

open import Kics.Base
open import Kics.Runtime using (_≤_)
open import CA14F.Rank

accepted : suc (charged 6 4 3 0) ≤ charged 6 4 3 1
accepted = tt

refused : suc (charged 6 4 3 1) ≤ charged 6 4 3 2
refused = tt
