{-# OPTIONS --safe --cubical-compatible #-}

-- Four chains side by side. A threshold of four keeps all of them. One less, and each later round goes through all four again.
-- expect: UnequalTerms
-- because: 217 != 55
module CA18G.BelowTheWidth where

open import Kics.Base
open import CA18G.Controls

accepted : transitions 4 ≡ 55
accepted = refl

refused : transitions 3 ≡ 55
refused = refl
