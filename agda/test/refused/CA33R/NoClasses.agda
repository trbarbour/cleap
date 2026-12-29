{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33R: CA31D's family with 8 tuples has no such classes, so nothing is claimed after all solves, though the sum would be right.
-- expect: UnequalTerms
-- because: nothing != just 8
module CA33R.NoClasses where

open import Kics.Base
open import CA31D.Controls using (odd-sum)
open import CA33D.Classes using (first ; second ; third)
open import CA33R.Controls

accepted : claimed (snd (Run.now-with everything (at-once 11) its-classes)) ≡ just 8
accepted = refl

refused : claimed (snd (Run.now-with odd-sum (at-once 11) ((((tt , first) , second) , third) , first))) ≡ just 8
refused = refl
