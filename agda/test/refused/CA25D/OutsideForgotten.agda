{-# OPTIONS --safe --cubical-compatible #-}

-- The caller asks for z as well, so each of the two solutions counts two assignments.
-- expect: UnequalTerms
-- because: 4 != 2 of type Nat
module CA25D.OutsideForgotten where

open import Kics.Base
open import CA14C.Program using (_≐_)
open import CA20C.Controls using (xyz)
open import CA25D.Direct
open import CA25D.Controls

accepted : winners 2 xy 2 [] xy (first ≐ second ∷ []) ≡ solutions 2 [] xy (first ≐ second ∷ [])
accepted = refl

refused : winners 3 xyz 2 [] xy (first ≐ second ∷ []) ≡ solutions 2 [] xy (first ≐ second ∷ [])
refused = refl
