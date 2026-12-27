{-# OPTIONS --safe --cubical-compatible #-}

-- The second call is said to have the whole allowance again.
-- expect: UnequalTerms
-- because: 2 != 8 of type Nat
module CA26R.AllowanceAgain where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA23R.Routes using (going-on)
open import CA25N.Purse
open import CA25N.Series using (whole ; job)
open import CA25O.Controls using (from-odd)
open import CA25O.Delay using (always ; only)
open import CA26R.Client
open import CA26R.Controls
open import CA26R.Waits

accepted : bills (Running.calls (going-on from-odd) always whole scoped (purse 16 9) (large ∷ large ∷ [])) ≡ purse 8 0 ∷ purse 8 0 ∷ []
accepted = refl

refused : bills (Running.calls (going-on from-odd) always whole scoped (purse 10 9) (large ∷ large ∷ [])) ≡ purse 8 0 ∷ purse 8 0 ∷ []
refused = refl
