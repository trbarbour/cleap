{-# OPTIONS --safe --cubical-compatible #-}

-- The rows at numbers 0 and 1 after refinement aren't the rows that were there. The first one alone is.
-- expect: UnequalTerms
-- because: 1 != 2 of type Nat
module CA24Q.SameNumbers where

open import Kics.Base
open import CA24Q.Refine
open import CA24Q.Controls

accepted : reread 2 xy 0 1 [] second 0 1 ≡ refined 2 xy 0 1 [] second 0 1
accepted = refl

refused : reread 2 xy 0 1 [] second 0 2 ≡ refined 2 xy 0 1 [] second 0 2
refused = refl
