{-# OPTIONS --safe --cubical-compatible #-}

-- The last session that keeps a version goes. With the row as it is after the release, the three places go. With the row from before, they stay for ever.
-- expect: UnequalTerms
-- because: 3 != 0 of type Nat
module CA33S.RowBefore where

open import Kics.Base
open import CA33S.Controls using (at-release)

accepted : at-release (λ before now → now) ≡ 0
accepted = refl

refused : at-release (λ before now → before) ≡ 0
refused = refl
