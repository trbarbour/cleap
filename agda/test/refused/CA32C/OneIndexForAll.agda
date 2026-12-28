{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32C: one index for all parts of the line, as if it could be changed in place. The
-- side that was left open then has a decision that belongs to the other side.
-- expect: UnequalTerms
-- because: CA32C.Controls.no-path (CA32C.Controls.less 4 1) !=
module CA32C.OneIndexForAll where

open import Kics.Base
open import CA32C.Controls using (hunted; one-index; apart; twice; the-path)

neighbour : (hunted 4 [] apart 3 ≡ the-path (just false) (just false) (just true) 4) × (one-index 1 twice 2 ≡ the-path (just true) (just true) nothing 1)
neighbour = refl , refl

claim : one-index 4 apart 3 ≡ the-path (just false) (just false) (just true) 4
claim = refl
