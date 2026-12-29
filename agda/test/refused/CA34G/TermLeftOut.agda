{-# OPTIONS --safe --cubical-compatible #-}

-- The limits of one term, taken for those of two
-- expect: UnequalTerms
-- because: 1 != 3
module CA34G.TermLeftOut where

open import Kics.Base
open import CA33G.Controls using (by-first)
open import CA34G.Controls
open import CA34G.Forests

accepted : highest (separate 2 (known by-first triangle)) ≡ 3
accepted = refl

refused : highest (separate 1 (known by-first triangle)) ≡ 3
refused = refl
