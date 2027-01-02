{-# OPTIONS --safe --cubical-compatible #-}

module CA39Q.Controls where

open import Kics.Base
open import CA35B.Language using (meant; holds; y-equals)
open import CA39B.Stops using (early)
open import CA39C.Controls using (needs-two; preferred)
open import CA39Q.Caller using (select; over)

-- The earlier sufficient test needs at least four rows above zero.
miss : early (holds (y-equals 1)) 3 ≡ false
miss = refl

caught : over (holds (y-equals 1)) 3 ≡ true
caught = refl

refuses : select (holds (y-equals 1)) 3 ≡ nothing
refuses = refl

two-ok : over (meant needs-two) 2 ≡ false
two-ok = refl

tie : select (meant needs-two) 2 ≡ just preferred
tie = refl
