{-# OPTIONS --safe --cubical-compatible #-}

-- The hidden bit is 1 in one block and 0 in the other. Under one name that is a contradiction, and no tuple is left. Under two names both blocks show 0 and 1.
-- expect: UnequalTerms
-- because: 0 != 2 of type Nat
module CA27F.SharedNames where

open import Kics.Base
open import CA13H.Language using (_is_)
open import CA27F.Controls using (x ; h ; one-of ; unrenamed)
open import CA27F.Union

accepted : unrenamed 2 (tt , x) (tt , x) (h is true ∷ []) (h is true ∷ []) ≡ in-both (one-of (h is true ∷ [])) (one-of (h is true ∷ []))
accepted = refl

refused : unrenamed 2 (tt , x) (tt , x) (h is true ∷ []) (h is false ∷ []) ≡ in-both (one-of (h is true ∷ [])) (one-of (h is false ∷ []))
refused = refl
