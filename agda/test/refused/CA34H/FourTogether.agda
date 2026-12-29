{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34H: four blocks share a tuple. No two are apart, so no answers of pairs and triples make the verdict a number.
-- expect: UnequalTerms
-- because: nothing != just 16 of type Maybe Nat
module CA34H.FourTogether where

open import Kics.Base
open import CA32D.Controls using (four-bits)
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA34H.Controls

accepted : number-of (said four-bits (six-pairs ++ four-triples)) ≡ nothing
accepted = refl

refused : number-of (said four-bits (six-pairs ++ four-triples)) ≡ just 16
refused = refl
