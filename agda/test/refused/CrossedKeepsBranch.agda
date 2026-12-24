{-# OPTIONS --safe --cubical-compatible #-}

-- The crossed conversion passes both inverse laws, and fails the branch law.
-- expect: UnequalTerms
module CrossedKeepsBranch where

open import Kics.Base
open import Interface.Choice

inverse-laws-hold : (c : Code) → crossedTo (crossedFrom c) ≡ c
inverse-laws-hold c0 = refl
inverse-laws-hold c1 = refl

keeps : Keeps crossed
keeps left  l r = refl
keeps right l r = refl
