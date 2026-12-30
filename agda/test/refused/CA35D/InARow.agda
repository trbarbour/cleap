{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35D: 8 would be right for these four, but each three of them share something. So the ledger doesn't show it.
-- expect: UnequalTerms
-- because: nothing != just 8 of type Maybe Nat
module CA35D.InARow where

open import Kics.Base
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA35D.Controls

accepted : number-of (said triangle (six-pairs ++ four-triples)) ≡ just 4
accepted = refl

refused : number-of (said in-a-row (six-pairs ++ four-triples)) ≡ just 8
refused = refl
