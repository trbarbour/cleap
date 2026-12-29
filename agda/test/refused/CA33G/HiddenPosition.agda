{-# OPTIONS --safe --cubical-compatible #-}

-- A weight for a name that isn't shown. A table has weights for visible positions only.
-- expect: UnequalTerms
-- because: CA27F.Union.Block 1
module CA33G.HiddenPosition where

open import Kics.Base
open import CA27F.Controls using (one-of ; two-of)
open import CA32G.Controls using (table)
open import CA33G.Sum

accepted : Nat
accepted = sum-mass (table ∷ []) (two-of [])

refused : Nat
refused = sum-mass (table ∷ []) (one-of [])
