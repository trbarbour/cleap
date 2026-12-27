{-# OPTIONS --safe --cubical-compatible #-}

-- A caller that expects a text from every search at the cap, and forgets the wrong number.
-- expect: CoverageIssue
-- because: wrong-number
module CA27Q.EndNotTold where

open import Kics.Base
open import CA22B.Text using (Symbol)
open import Saved.Opening using (Queries)
open import CA27Q.Shared

module _ (Q : Queries) where

  accepted : Last Q → List Symbol
  accepted (its-text s) = s
  accepted wrong-number = []
  accepted (unpaid _)   = []

  refused′ : Last Q → List Symbol
  refused′ (its-text s) = s
  refused′ (unpaid _)   = []
