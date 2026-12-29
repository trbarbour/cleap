{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33C: the generator's program for a charge of 1, claimed to be the one written out for 2.
-- expect: UnequalTerms
-- because: !=
module CA33C.AnotherProgram where

open import Kics.Base
open import Kics.Runtime
open import CA31A.Stock using (joined-offer)
open import CA33C.Written
open import CA33C.Right

accepted : program-in joined-offer ≡ just (written 1)
accepted = refl

refused : program-in joined-offer ≡ just (written 2)
refused = refl
