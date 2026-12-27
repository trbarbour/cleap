{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30B: a cut search is taken for a witness, in a query whose answer asks for one more key.
-- expect: UnequalTerms
-- because: false != true
module CA30B.Converse where

open import Kics.Base
open import CA19F.Package using (route)
open import CA30B.Controls
open import CA30B.Queries

neighbour : witnessed? [] (route both-after-offer [] (args 0 1 0)) ≡ true
neighbour = refl

refused : witnessed? [] (route both-after-offer [] (args 0 1 1)) ≡ true
refused = refl
