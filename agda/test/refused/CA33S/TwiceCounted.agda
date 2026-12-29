{-# OPTIONS --safe --cubical-compatible #-}

-- A session asks twice, and its sibling keeps the index of three places. Counted once, the places stay. Counted twice, they are taken from the sibling.
-- expect: UnequalTerms
-- because: 0 != 3 of type Nat
module CA33S.TwiceCounted where

open import Kics.Base
open import CA33S.Controls using (once ; twice)

accepted : once ≡ 3
accepted = refl

refused : twice ≡ 3
refused = refl
