{-# OPTIONS --safe --cubical-compatible #-}

-- A full page first where there are only two pages, and the last has to be a full one. With one transition more
-- it is right.
-- expect: UnequalTerms
-- because: 3 != 4 of type Nat
module CA34M.LongFirst where

open import Kics.Base
open import CA34M.Schedules

eight : first (early 8 4) ≡ 4
eight = refl

seven : first (early 7 4) ≡ 4
seven = refl
