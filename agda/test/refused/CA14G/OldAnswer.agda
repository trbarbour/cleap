{-# OPTIONS --safe --cubical-compatible #-}

-- The first 7 has price 1, so it belongs to the round up to 1 and not to the next one.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA14G.OldAnswer where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import CA11E.Controls using (sevens; near; far)
open import CA14G.Bands

accepted : 7 ∈ band 1 0 [] sevens
accepted = from (band-prices 1 0 [] sevens) (far , tt , tt)

refused : 7 ∈ band 1 0 [] sevens
refused = from (band-prices 1 0 [] sevens) (near , tt , tt)
