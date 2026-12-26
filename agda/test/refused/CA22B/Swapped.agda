{-# OPTIONS --safe --cubical-compatible #-}

-- The place of a query, used for the same query with its two bounds swapped. Both have one
-- answer. The caller names its query, and the text names another one.
-- expect: UnequalTerms
-- because: refused other-query != admitted 9 16
module CA22B.Swapped where

open import Kics.Base
open import CA22B.Header

accepted : admit 100 (payment 4 1 2) (save (payment 4 1 2) 9 16) ≡ admitted 9 16
accepted = refl

refused-place : admit 100 (payment 4 2 1) (save (payment 4 1 2) 9 16) ≡ admitted 9 16
refused-place = refl
