{-# OPTIONS --safe --cubical-compatible #-}

-- A search that hands the first side's last state to the second doesn't agree with the
-- reference. The search with one path does.
-- expect: UnequalTerms
-- because: 2 != 3 of type Nat
module CA12I.LeakingSibling where

open import Kics.Base
open import Kics.Runtime
open import CA10D.Controls using (siblings)
open import CA10J.Searches using (strict)
open import CA12I.Descent
open import CA12I.Controls

path-agrees : search 2 [] siblings ≡ searchBy path strict 2 siblings
path-agrees = refl

leaking-agrees : search 2 [] siblings ≡ leaking 2 siblings
leaking-agrees = refl
