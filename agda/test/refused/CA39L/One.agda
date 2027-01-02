{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. With a single queue the client can ignore a tighter high.
-- expect: UnequalTerms
-- because: 3 != 2 of type Nat
module CA39L.One where

open import Kics.Base
open import CA38L.Controls using (Shown)
open import CA39L.Controls
open Shown

neighbour : now split ≡ by-sum split
neighbour = refl

refused : now copies ≡ by-sum copies
refused = refl
