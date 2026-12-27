{-# OPTIONS --safe --cubical-compatible #-}

-- CA23R's client is said to ask for nothing before its first answer.
-- expect: UnequalTerms
-- because: asks != answer 6 of type Event Nat
module CA25O.AskedTooEarly where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA23R.Routes using (one-check ; going-on)
open import CA25O.Client
open import CA25O.Controls
open import CA25O.Delay

accepted : Delayed.noted (going-on from-one) always (λ _ → true) 3 [] zero-one five five ≡ yield (answer 6) (done exhausted)
accepted = refl

refused : Delayed.noted-first (going-on from-one) (λ _ → true) 3 [] zero-one five five ≡ yield (answer 6) (done exhausted)
refused = refl
