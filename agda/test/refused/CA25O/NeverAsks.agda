{-# OPTIONS --safe --cubical-compatible #-}

-- After the first answer the client is said to ask no more, as if it went on searching.
-- expect: UnequalTerms
-- because: asks != answer 8 of type Event Nat
module CA25O.NeverAsks where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA23R.Routes using (one-check ; going-on)
open import CA25O.Client
open import CA25O.Controls
open import CA25O.Delay

accepted : Delayed.noted (going-on from-one) always (λ _ → true) 3 [] zero-one five five ≡ yield (answer 6) (done exhausted)
accepted = refl

refused : Delayed.noted (going-on from-odd) always (λ _ → true) 3 [] up-to-three five five ≡ yield (answer 6) (yield (answer 8) (done exhausted))
refused = refl
