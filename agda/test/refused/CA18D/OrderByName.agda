{-# OPTIONS --safe --cubical-compatible #-}

-- The keys come first in the order b, a, and the rows are listed with `a` first.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA18D.OrderByName where

open import Kics.Base
open import Kics.Runtime
open import CA14C.Program
open import CA18D.Word
open import CA18D.Paths
open import CA18D.Order
open import CA18D.Keyed
open import CA18D.Controls

accepted : by-name forth ≡ fitting 3 [] forth
accepted = refl

refused : by-name back ≡ fitting 3 [] back
refused = refl
