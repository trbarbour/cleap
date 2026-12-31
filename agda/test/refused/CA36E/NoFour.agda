{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA36E: each three of these four blocks share a tuple. That all four share nothing must be answered, and isn't.
-- expect: UnequalTerms
-- because: nothing != just 8 of type Maybe Nat
module CA36E.NoFour where

open import Kics.Base
open import CA35D.Controls using (in-a-row)
open import CA36E.Controls using (in-full ; said ; number₅)

neighbour : number₅ (fst (in-full in-a-row)) ≡ just 8
neighbour = refl

refused : number₅ (fst (said in-a-row [])) ≡ just 8
refused = refl
