{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33R: one plane is in a wrong class. The limits meet, but the certificate is refused and claims nothing.
-- expect: UnequalTerms
-- because: nothing != just 58
module CA33R.WrongClasses where

open import Kics.Base
open import CA33D.Controls using (planes ; directions ; wrong-directions)
open import CA33R.Controls

accepted : claimed (snd (Run.now-with planes (at-once 35) directions)) ≡ just 58
accepted = refl

refused : claimed (snd (Run.now-with planes (at-once 35) wrong-directions)) ≡ just 58
refused = refl
