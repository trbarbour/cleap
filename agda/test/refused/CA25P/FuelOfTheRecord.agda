{-# OPTIONS --safe --cubical-compatible #-}

-- The second success costs a unit more than the first. It gets the spare fuel of the record.
-- expect: UnequalTerms
-- because: 0 != 1 of type Nat
module CA25P.FuelOfTheRecord where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA13I.Replay using (trace)
open import CA23R.Routes using (tracing ; going-on)
open import CA25P.Controls
open import CA25P.Scoped

accepted : Joining.in-scope tracing 2 [] dear-last (ret 5) ≡ yield (trace (1 , 5) ((a , false) ∷ []) 1) (yield (trace (2 , 5) ((c , false) ∷ (a , true) ∷ []) 0) (yield (trace (3 , 5) ((c , true) ∷ (a , true) ∷ []) 0) (done exhausted)))
accepted = refl

refused : Joining.in-scope tracing 2 [] dear-last (ret 5) ≡ yield (trace (1 , 5) ((a , false) ∷ []) 1) (yield (trace (2 , 5) ((c , false) ∷ (a , true) ∷ []) 1) (yield (trace (3 , 5) ((c , true) ∷ (a , true) ∷ []) 1) (done exhausted)))
refused = refl
