{-# OPTIONS --safe --cubical-compatible #-}

-- Number 1 among the paths isn't number 1 of the request, if the tree draws the second key. Number 0 is the same.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA25F.PathOrder where

open import Kics.Base
open import CA22G.Exact using (mapped)
open import CA23P.Select using () renaming (selected to path-selected)
open import CA24L.Controls using (xy ; second-first)
open import CA25F.Exact using (unnumbered)
open import CA25F.Select

accepted : mapped unnumbered (path-selected 2 xy 1 [] second-first 0) ≡ selected 2 xy 1 [] second-first 0
accepted = refl

refused : mapped unnumbered (path-selected 2 xy 1 [] second-first 1) ≡ selected 2 xy 1 [] second-first 1
refused = refl
