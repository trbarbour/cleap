{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38P: both exclusions of the request could be the guard, and the landed selection is said to take the second one.
-- expect: UnequalTerms
-- because: of type Nat
module CA38P.LaterExclusion where

open import Kics.Base
open import CA36A.Select using (select)
open import CA38P.Statements
open import CA38P.Blocked

accepted : guard-of (planned (select two 2)) ≡ just 0
accepted = refl

refused : guard-of (planned (select two 2)) ≡ just 1
refused = refl
