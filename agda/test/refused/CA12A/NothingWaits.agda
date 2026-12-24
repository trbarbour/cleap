{-# OPTIONS --safe --cubical-compatible #-}

-- Every success has been returned, and two subtrees still wait.
-- expect: UnequalTerms
-- because: !=
module CA12A.NothingWaits where

open import Kics.Base
open import Kics.Runtime
open import CA12A.Layers
open import CA11E.Controls using (residue)

accepted : waiting (layers 2 (start [] residue)) ≡ []
accepted = refl

refused : waiting (layers 1 (start [] residue)) ≡ []
refused = refl
