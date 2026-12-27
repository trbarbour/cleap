{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30B: a key that only the answer has is taken for one of the evidence.
-- expect: UnequalTerms
-- because: false != true
module CA30B.Uncovered where

open import Kics.Base
open import CA19F.Package using (route)
open import CA30B.Controls
open import CA30B.Queries

neighbour : covered? breaks ≡ true
neighbour = refl

refused : covered? spare ≡ true
refused = refl
