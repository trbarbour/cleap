{-# OPTIONS --safe --cubical-compatible #-}

-- Numbers are checked against the successes and not against the rows. With the 8 rows of the request as the count, number 6 reads three places though only six rows win. Number 8 is refused by both.
-- expect: UnequalTerms
-- because: 3 != 0 of type Nat
module CA28Q.CountsRows where

open import Kics.Base
open import CA28Q.Bounded
open import CA28Q.Controls using (at-limit)

all-rows : Bounded Nat 3
all-rows = record (at-limit 9) { size = 8 }

accepted : (Bounded.used (snd (request all-rows 8)) ≡ 0) × (Bounded.used (snd (request (at-limit 9) 6)) ≡ 0)
accepted = refl , refl

refused : Bounded.used (snd (request all-rows 6)) ≡ 0
refused = refl
