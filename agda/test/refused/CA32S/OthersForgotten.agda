{-# OPTIONS --safe --cubical-compatible #-}

-- Two sessions get a smaller index of one place. If its row doesn't count the other one, the first release takes the place off, though it is still there.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA32S.OthersForgotten where

open import Kics.Base
open import CA31S.Counted using (Table ; less)
open import CA32S.Controls using (after-part ; alone-in-row)

accepted : Table.total (less (just 1) after-part) ≡ 1
accepted = refl

refused : Table.total (less (just 1) (alone-in-row after-part)) ≡ 1
refused = refl
