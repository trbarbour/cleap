{-# OPTIONS --safe --cubical-compatible #-}

-- A plan with one unit of credit less than the last page needs.
-- expect: UnequalTerms
-- because: != these (pages-for (2 ∷ 4 ∷ 4 ∷ [])) of type Planned
module CA33M.OneLess where

open import Kics.Base
open import CA33M.Planning
open import CA33M.Controls

plan : planned 8 10 4 (with-pages 21 3) ≡ these (pages-for (2 ∷ 4 ∷ 4 ∷ []))
plan = refl
