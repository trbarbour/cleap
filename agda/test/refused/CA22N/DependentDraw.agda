{-# OPTIONS --safe --cubical-compatible #-}

-- The verdict isn't asked, and the second number depends on the first.
-- expect: UnequalTerms
-- because: 6 != 3 of type Nat
module CA22N.DependentDraw where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import CA20L.Controls using (size)
open import CA21N.Programs using (wideᴱ)
open import CA21N.Split using (split)
open import CA22N.Bridge
open import CA22N.Queries
open import CA22N.Controls

accepted : size (answers (client triangle 1 9)) ≡ 3
accepted = refl

refused : size (answers (source-pairs true 9 [] (value triangle 1))) ≡ 3
refused = refl
