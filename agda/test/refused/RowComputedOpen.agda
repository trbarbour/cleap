{-# OPTIONS --safe --cubical-compatible #-}

-- A finite check given for a function, which has no finite bag to compute.
-- expect: UnequalTerms
-- because: Evidence +ᴱ _+ᴸ_
module RowComputedOpen where

open import Kics.Base
open import Kics.Examples hiding (one)
open import Link.Places
open import Link.Evidence
open import Link.Statement using (equal)
open import Translated

rows : Covered R-+
rows = quote _+_ by computed (equal refl) , tt
