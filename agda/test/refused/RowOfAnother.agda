{-# OPTIONS --safe --cubical-compatible #-}

-- The evidence for `upToTwo` given for `sharedTwice`.
-- expect: UnequalTerms
-- because: Translates sharedTwiceᴱ sharedTwiceᴸ
module RowOfAnother where

open import Kics.Base
open import Kics.Examples hiding (one)
open import Link.Places
open import Link.Evidence
open import Translated

row : Row (quote sharedTwice) sharedTwiceᴱ sharedTwiceᴸ
row = quote sharedTwice by translated upToTwoᵗ
