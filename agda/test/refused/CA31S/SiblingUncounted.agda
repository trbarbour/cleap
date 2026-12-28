{-# OPTIONS --safe --cubical-compatible #-}

-- A longer index goes to two sessions. If only the one that asked is counted, its release gives back five places that the other one still has.
-- expect: UnequalTerms
-- because: 0 != 5 of type Nat
module CA31S.SiblingUncounted where

open import Kics.Base
open import CA31S.Controls using (right-way ; sibling-uncounted)
open import CA31S.Counted

left-after : Table → Nat
left-after t = Table.total (less (just 1) t)

accepted : left-after right-way ≡ 5
accepted = refl

refused : left-after sibling-uncounted ≡ 5
refused = refl
