{-# OPTIONS --safe --cubical-compatible #-}

-- Both sessions give up the one place below a key that no path has drawn, one of them under 0 and one under 1. In normal form it goes, and one place is left. By the ways as they were asked, two are left.
-- expect: UnequalTerms
-- because: 2 != 1 of type Nat
module CA34L.TwoNames where

open import Kics.Base
open import CA33S.Controls renaming (costs to by-ways)
open import CA34L.Controls using (costs ; two-names)

accepted : costs 2 9 two-names ≡ 0 ∷ 2 ∷ 2 ∷ 2 ∷ 1 ∷ []
accepted = refl

refused : by-ways 2 9 two-names ≡ 0 ∷ 2 ∷ 2 ∷ 2 ∷ 1 ∷ []
refused = refl
