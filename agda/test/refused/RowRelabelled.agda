{-# OPTIONS --safe --cubical-compatible #-}

-- The evidence for `coin`, with the name of `double` on it.
-- expect: UnequalTerms
-- because: quote double != quote coin
module RowRelabelled where

open import Kics.Base
open import Kics.Examples hiding (one)
open import Link.Places
open import Link.Evidence
open import Translated

rows : Covered R-coin
rows = quote _+_ by translated +ᵗ , quote double by translated coinᵗ , tt
