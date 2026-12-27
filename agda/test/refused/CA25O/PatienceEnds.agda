{-# OPTIONS --safe --cubical-compatible #-}

-- Two successes without an answer are all that this client waits for, and the third one is said to be waited for too.
-- expect: UnequalTerms
-- because: asks != answer 7 of type Event Nat
module CA25O.PatienceEnds where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA23R.Routes using (one-check ; going-on)
open import CA25O.Client
open import CA25O.Controls
open import CA25O.Delay

accepted : Delayed.noted (going-on third-only) (only 3) (λ _ → true) 3 [] up-to-three five five ≡ yield (answer 7) (yield asks (yield uses (done exhausted)))
accepted = refl

refused : Delayed.noted (going-on third-only) (only 2) (λ _ → true) 3 [] up-to-three five five ≡ yield (answer 7) (yield asks (yield uses (done exhausted)))
refused = refl
