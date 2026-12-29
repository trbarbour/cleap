{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33R: a solve less than it needs, and the certificate claims no number.
-- expect: UnequalTerms
-- because: nothing != just 8
module CA33R.OneLess where

open import Kics.Base
open import CA33R.Controls

accepted : claimed (snd (Run.now-with everything (at-once 8) its-classes)) ≡ just 8
accepted = refl

refused : claimed (snd (Run.now-with everything (at-once 7) its-classes)) ≡ just 8
refused = refl
