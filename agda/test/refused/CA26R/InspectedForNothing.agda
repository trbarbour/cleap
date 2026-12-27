{-# OPTIONS --safe --cubical-compatible #-}

-- The answer comes from the last success, and an inspection is said to come after it.
-- expect: UnequalTerms
-- because: [] != purse 4 0 ∷ [] of type List Purse
module CA26R.InspectedForNothing where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA23R.Routes using (going-on)
open import CA25N.Purse
open import CA25N.Series using (whole ; job)
open import CA25O.Controls using (from-one ; from-odd)
open import CA25O.Delay using (always ; only)
open import CA26R.Client
open import CA26R.Controls
open import CA26R.Waits

accepted : bills (Running.calls (going-on from-odd) always whole scoped plenty (large ∷ [])) ≡ purse 8 0 ∷ []
accepted = refl

refused : bills (Running.calls (going-on from-one) always whole scoped plenty (small ∷ [])) ≡ purse 4 0 ∷ []
refused = refl
