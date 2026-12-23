{-# OPTIONS --safe --cubical-compatible #-}

-- A declaration that is in the registry and has no evidence.
-- expect: UnequalTerms
-- because: Row (quote coin) coinᴱ coinᴸ × ⊤
module RowMissing where

open import Kics.Base
open import Kics.Examples hiding (one)
open import Link.Places
open import Link.Evidence
open import Translated

rows : Covered R-coin
rows = quote _+_ by translated +ᵗ , tt
