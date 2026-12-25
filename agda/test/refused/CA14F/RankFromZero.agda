{-# OPTIONS --safe --cubical-compatible #-}

-- Three payments have the ranks 0, 1 and 2. There is none at 3, whatever the budget is.
-- expect: UnequalTerms
-- because: no-such != got (CA14F.Ranked.occurrence 6 4 3 2) of type Said
module CA14F.RankFromZero where

open import Kics.Base
open import CA14F.Controls

accepted : ask 6 4 3 9 3 ≡ no-such
accepted = refl

refused : ask 6 4 3 9 3 ≡ ask 6 4 3 9 2
refused = refl
