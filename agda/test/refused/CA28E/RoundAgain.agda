{-# OPTIONS --safe --cubical-compatible #-}

-- Behind the last row there is no row. If the digits simply begin again at 0, the first row is served a second time. Before the end this makes no difference.
-- expect: UnequalTerms
-- because: after-by round-step 3 unlike-solved 3 ≡ row-of 3 unlike-solved 4
module CA28E.RoundAgain where

open import Kics.Base
open import CA26F.Block using (row-of)
open import CA26F.Controls using (unlike-solved)
open import CA28E.Controls

accepted : after-by round-step 3 unlike-solved 2 ≡ row-of 3 unlike-solved 3
accepted = refl

refused : after-by round-step 3 unlike-solved 3 ≡ row-of 3 unlike-solved 4
refused = refl
