{-# OPTIONS --safe --cubical-compatible #-}

-- Both sessions went on to the longer index. If the old row loses one reference only, three places are charged that nobody has.
-- expect: UnequalTerms
-- because: 8 != 5 of type Nat
module CA31S.OldRowStays where

open import Kics.Base
open import CA31S.Controls using (right-way ; old-row-stays)
open import CA31S.Counted

accepted : Table.total right-way ≡ 5
accepted = refl

refused : Table.total old-row-stays ≡ 5
refused = refl
