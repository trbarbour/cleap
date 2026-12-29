{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33E: the interval is 0 to 4. There are sets with these numbers that share 3 tuples, and none
-- that share 5: a member would need 20 and not 16.
-- expect: UnequalTerms
-- because: 20 != 16 of type Nat
module CA33E.TooMany where

open import Kics.Base
open import CA33E.Controls
open import CA33E.Interval
open import CA33E.Tight

accepted : Proper.w (counted (regions with-two-more 3)) ≡ 16
accepted = refl

refused : Proper.w (counted (regions with-two-more 5)) ≡ 16
refused = refl
