{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34S: the wheel has 20 triples, and the client pays for no triple that lies in an empty pair.
-- expect: UnequalTerms
-- because: 5 != 20
module CA34S.EmptyTriple where

open import Kics.Base
open import CA34H.Controls using (wheel)
open import CA33R.Controls using (at-once)
open import CA34S.Controls

accepted : paid-for wheel (at-once 35) ≡ (15 , 5)
accepted = refl

refused : paid-for wheel (at-once 35) ≡ (15 , 20)
refused = refl
