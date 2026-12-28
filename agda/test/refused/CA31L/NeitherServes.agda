{-# OPTIONS --safe --cubical-compatible #-}

-- Two extensions of one index conflict: the first one needs two more places for the second one's number. Asked that number too, it needs none.
-- expect: UnequalTerms
-- because: 2 != 0 of type Nat
module CA31L.NeitherServes where

open import Kics.Base
open import CA28Q.Bounded using (Bounded ; adding)
open import CA31L.Controls using (with-0 ; rebuilt-of-both)

needs-for-5 : Bounded Nat 3 → Nat
needs-for-5 S = adding (Bounded.index S) 5

accepted : needs-for-5 rebuilt-of-both ≡ 0
accepted = refl

refused : needs-for-5 with-0 ≡ 0
refused = refl
