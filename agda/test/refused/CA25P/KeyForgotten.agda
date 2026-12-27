{-# OPTIONS --safe --cubical-compatible #-}

-- Without notes the record forgets a decision on a shared key. The pair (2 , 5) contradicts it.
-- expect: UnequalTerms
-- because: 5 != 6 of type Nat
module CA25P.KeyForgotten where

open import Kics.Base
open import Kics.Runtime
open import CA13A.Stream using (yield ; done)
open import CA13I.Replay using (trace)
open import CA23R.Routes using (tracing ; going-on)
open import CA25P.Controls
open import CA25P.Scoped

accepted : Joining.in-scope (going-on ret) 3 [] reads-b five-six ≡ yield (1 , 5) (yield (2 , 6) (done exhausted))
accepted = refl

refused : Joining.joining (going-on ret) nothing-noted 3 [] reads-b five-six ≡ yield (1 , 5) (yield (2 , 6) (done exhausted))
refused = refl
