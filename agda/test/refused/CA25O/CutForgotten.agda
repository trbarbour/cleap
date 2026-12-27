{-# OPTIONS --safe --cubical-compatible #-}

-- The only success is cut without an answer, and the end is called complete.
-- expect: UnequalTerms
-- because: cut != exhausted of type Status
module CA25O.CutForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA23R.Routes using (one-check ; going-on)
open import CA25O.Client
open import CA25O.Controls
open import CA25O.Delay

accepted : Delayed.unknown (going-on from-zero) always one-check 1 [] zero-one five ≡ done cut
accepted = refl

refused : Delayed.unknown (going-on from-zero) always one-check 1 [] zero-one five ≡ done exhausted
refused = refl
