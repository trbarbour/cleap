{-# OPTIONS --safe --cubical-compatible #-}

-- With a patience of one this client is said to inspect nothing before its first answer.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA26R.CalmTooEarly where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA23R.Routes using (going-on)
open import CA25N.Purse
open import CA25N.Series using (whole ; job)
open import CA25O.Controls using (from-one)
open import CA25O.Delay using (always ; only)
open import CA26R.Client
open import CA26R.Controls
open import CA26R.Waits

accepted : Calm false (Running.calls (going-on from-one) always whole scoped plenty (small ∷ []))
accepted = tt

refused : Calm false (Running.calls (going-on from-one) (only 1) whole scoped plenty (small ∷ []))
refused = tt
