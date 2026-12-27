{-# OPTIONS --safe --cubical-compatible #-}

-- When a carry moves x, the key y that must differ from it has to move too. With the old bit the row breaks the block's condition. As long as only z moves, the old bit is right.
-- expect: UnequalTerms
-- because: after-by stale 3 unlike-solved 1 ≡ row-of 3 unlike-solved 2
module CA28E.StaleCopy where

open import Kics.Base
open import CA26F.Block using (row-of)
open import CA26F.Controls using (unlike-solved)
open import CA28E.Controls

accepted : after-by stale 3 unlike-solved 0 ≡ row-of 3 unlike-solved 1
accepted = refl

refused : after-by stale 3 unlike-solved 1 ≡ row-of 3 unlike-solved 2
refused = refl
