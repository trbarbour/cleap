{-# OPTIONS --safe --cubical-compatible #-}

-- Two sessions share an entry. If the fork wasn't counted, the first release gives back three places that the other session still has.
-- expect: UnequalTerms
-- because: 0 != 3 of type Nat
module CA31K.ForkUncounted where

open import Kics.Base
open import CA31K.Controls using (shared-by-two ; uncounted)
open import CA31K.Table

left-after : Table → Nat
left-after t = Table.total (less (just 0) t)

accepted : left-after shared-by-two ≡ 3
accepted = refl

refused : left-after uncounted ≡ 3
refused = refl
