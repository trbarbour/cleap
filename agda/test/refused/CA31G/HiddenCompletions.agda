{-# OPTIONS --safe --cubical-compatible #-}

-- Limits for two blocks of which one has a hidden name more. All weights are 1, but its tuples weigh 2.
-- expect: UnequalTerms
-- because: nothing != just
module CA31G.HiddenCompletions where

open import Kics.Base
open import CA31G.Controls
open import CA31G.OfBlocks

accepted : a-limit ((tt , plain 1 1) , with-hidden 1 0) ≡ just (from-to 2 2)
accepted = refl

refused : a-limit ((tt , plain 1 1) , with-hidden 1 1) ≡ just (from-to 4 4)
refused = refl
