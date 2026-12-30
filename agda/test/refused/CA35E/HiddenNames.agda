{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA35E: h is 1 in one block and 0 in the other. The two hidden names are different
-- ones, so the two conditions make no closed walk in CA27F's joint block. In one block they do, which is
-- `neighbour`.
-- expect: UnequalTerms
-- because: false != true of type Bool
module CA35E.HiddenNames where

open import Kics.Base
open import CA13H.Language using (_is_)
open import CA27F.Controls using (one-of ; h)
open import CA27F.Union using (joint)
open import CA35E.Cycle

neighbour : refutes (one-of (h is true ∷ h is false ∷ [])) (0 ∷ 1 ∷ []) ≡ true
neighbour = refl

refused : refutes (joint (one-of (h is true ∷ [])) (one-of (h is false ∷ []))) (1 ∷ 2 ∷ []) ≡ true
refused = refl
