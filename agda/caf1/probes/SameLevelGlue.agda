{-# OPTIONS --safe --cubical #-}
-- Control for issues 9031 and 8974: a Glue type at one level, along which transport computes.
module SameLevelGlue where

open import Prelude
open import Univalence using (swap)

computes : transport swap true ≡ false
computes = refl
