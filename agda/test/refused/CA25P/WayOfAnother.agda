{-# OPTIONS --safe --cubical-compatible #-}

-- The second success gets the way of the first one, for which the record was made.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA25P.WayOfAnother where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA13I.Replay using (trace)
open import CA23R.Routes using (tracing ; going-on)
open import CA25P.Controls
open import CA25P.Scoped

accepted : Joining.in-scope tracing 1 [] one-two (ret 5) ≡ yield (trace (1 , 5) ((a , false) ∷ []) 0) (yield (trace (2 , 5) ((a , true) ∷ []) 0) (done exhausted))
accepted = refl

refused : Joining.in-scope tracing 1 [] one-two (ret 5) ≡ yield (trace (1 , 5) ((a , false) ∷ []) 0) (yield (trace (2 , 5) ((a , false) ∷ []) 0) (done exhausted))
refused = refl
