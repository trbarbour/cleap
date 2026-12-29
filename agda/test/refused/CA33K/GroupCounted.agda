{-# OPTIONS --safe --cubical-compatible #-}

-- Two members of a family have indexes of their own. If a new row for one of them counts the whole group, a place stays charged after both have gone.
-- expect: UnequalTerms
-- because: 1 != 0 of type Nat
module CA33K.GroupCounted where

open import Kics.Base
open import CA33K.Controls using (after-both ; served-of-them ; in-the-family)

accepted : after-both served-of-them ≡ 0
accepted = refl

refused : after-both in-the-family ≡ 0
refused = refl
