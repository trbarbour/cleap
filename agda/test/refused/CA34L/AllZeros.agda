{-# OPTIONS --safe --cubical-compatible #-}

-- Session 1 gives up the side 1, which a path has told from the side 0. In normal form its sibling's places stay. With 0 written at every key, the side 0 goes, which session 1 still needs.
-- expect: UnequalTerms
-- because: 3 != 5 of type Nat
module CA34L.AllZeros where

open import Kics.Base
open import CA33L.Controls using (both-sides)
open import CA34L.Controls using (left-if ; normal-now)

accepted : left-if both-sides (false ∷ []) (normal-now both-sides (true ∷ [])) ≡ 5
accepted = refl

refused : left-if both-sides (false ∷ []) (false ∷ []) ≡ 5
refused = refl
