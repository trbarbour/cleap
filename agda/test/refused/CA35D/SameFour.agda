{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35D: the same block four times. The formula would say 4, and 2 is right.
-- expect: UnequalTerms
-- because: nothing != just 4 of type Maybe Nat
module CA35D.SameFour where

open import Kics.Base
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA35D.Controls

accepted : number-of (said triangle (six-pairs ++ four-triples)) ≡ just 4
accepted = refl

refused : number-of (said four-times (six-pairs ++ four-triples)) ≡ just 4
refused = refl
