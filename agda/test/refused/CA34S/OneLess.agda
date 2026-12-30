{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34S: a solve less than the wheel needs, and the certificate claims no number.
-- expect: UnequalTerms
-- because: nothing != just 62
module CA34S.OneLess where

open import Kics.Base
open import CA34H.Controls using (wheel)
open import CA33R.Controls using (at-once)
open import CA34S.Controls

accepted : claimed (snd (now wheel (at-once 20))) ≡ just 62
accepted = refl

refused : claimed (snd (now wheel (at-once 19))) ≡ just 62
refused = refl
