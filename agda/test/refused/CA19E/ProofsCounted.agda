{-# OPTIONS --safe --cubical-compatible #-}

-- The row with both bits true passes `x or y` in two ways and is still one row.
-- expect: UnequalTerms
-- because: 6 != 8 of type Nat
module CA19E.ProofsCounted where

open import Kics.Base
open import CA19E.Count
open import CA19E.Controls

accepted : tested 3 2 either-true open-two ≡ 6
accepted = refl

refused : tested 3 2 either-true open-two ≡ by-proofs open-two
refused = refl
