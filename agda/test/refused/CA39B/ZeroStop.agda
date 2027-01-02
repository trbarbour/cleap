{-# OPTIONS --safe --cubical-compatible #-}

-- expect: UnequalTerms
-- because: false != true of type Bool
module CA39B.ZeroStop where

open import Kics.Base
open import CA39B.Controls using (sample)
open import CA39B.Stops using (early)

positive : early (sample true) 4 ≡ true
positive = refl

terminal : early (sample false) 4 ≡ true
terminal = refl
