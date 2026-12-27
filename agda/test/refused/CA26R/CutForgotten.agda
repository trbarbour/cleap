{-# OPTIONS --safe --cubical-compatible #-}

-- The only success is cut without an answer, and its call is called complete.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA26R.CutForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA23R.Routes using (going-on)
open import CA25N.Purse
open import CA25N.Series using (whole ; job)
open import CA25O.Controls using (from-zero ; zero-one ; five)
open import CA25O.Delay using (always ; only)
open import CA26R.Client
open import CA26R.Controls
open import CA26R.Waits

accepted : Running.calls (going-on from-zero) always whole scoped plenty (job zero-one five 1 [] ∷ []) ≡ yield (over cut) (done exhausted)
accepted = refl

refused : Running.calls (going-on from-zero) always whole scoped plenty (job zero-one five 1 [] ∷ []) ≡ yield (over exhausted) (done exhausted)
refused = refl
