{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22P: what a page's payments pay includes the fee. Two twos make four, and the
-- payment stands on the page for five.
-- expect: UnequalTerms
-- because: 5 != 4
module CA22P.PageWithoutFee where

open import Kics.Base
open import CA21O.Exact using (Pays)

accepted : Pays 5 4 2 0 2
accepted = tt , tt , refl

wrong : Pays 4 4 2 0 2
wrong = tt , tt , refl
