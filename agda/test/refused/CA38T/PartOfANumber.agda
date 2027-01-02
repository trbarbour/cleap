{-# OPTIONS --safe --cubical-compatible #-}

-- The number of a line that the stop has cut isn't taken. With the whole line the number is 40.
-- Without it, it is 25 (`CA38T.Controls.a-stop`).
-- expect: UnequalTerms
-- because: 25 != 4 of type Nat
module CA38T.PartOfANumber where

open import Kics.Base
open import CA38J.Lines using (Said)
open import CA38T.Controls using (of-1-4-1)
open import CA38T.Recover

number-in : Recovered → Nat
number-in (goes-on _ _ n) = n
number-in (stops-at _)    = 0

is-4 : number-in (of-1-4-1 "0,1 | 20 cut\n| 25 cut\n2,0 | 4") ≡ 4
is-4 = refl
