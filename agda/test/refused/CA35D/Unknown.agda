{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35D: the triple that shares nothing hasn't been solved. That isn't evidence, though the number would be right.
-- expect: UnequalTerms
-- because: nothing != just 4 of type Maybe Nat
module CA35D.Unknown where

open import Kics.Base
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA35D.Controls

accepted : number-of (said triangle (six-pairs ++ four-triples)) ≡ just 4
accepted = refl

refused : number-of (said triangle six-pairs) ≡ just 4
refused = refl
