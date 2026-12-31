{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36H: one triple has no answer. A sweep counts one. A glance stops at it and still keeps those behind it.
-- expect: UnequalTerms
-- because: !=
module CA36H.GlanceIsNoCount where

open import Kics.Base
open import CA36H.Carried
open import CA36H.Controls

accepted : owing (look-at sweep (every-pair ++ five) six-open) ≡ 1
accepted = refl

refused : owing (look-at glance (every-pair ++ five) six-open) ≡ 1
refused = refl
