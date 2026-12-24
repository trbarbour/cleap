{-# OPTIONS --safe --erased-cubical --erasure #-}
-- `flag`, which is defined to be true, is proved to be false.
module ClaimI9031 where

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Consequence using (flag)
open import From9031 using (flag-is-false)

claim : flag ≡ false
claim = flag-is-false
