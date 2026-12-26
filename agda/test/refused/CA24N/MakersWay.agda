{-# OPTIONS --safe --cubical-compatible #-}

-- A pair gets the way of the success that had the record made.
-- expect: UnequalTerms
-- because: true != false of type Bool
module CA24N.MakersWay where

open import Kics.Base
open import Kics.Runtime
open import CA13I.Replay using (trace)
open import CA24N.Reuse
open import CA24N.Controls

accepted : Traces.by-store (its-keys five-six) same-fuel plenty 3 [] one-two (ret 5) (λ o _ → o) ≡ outcome (trace (1 , 5) ((a , false) ∷ []) 2 ∷ trace (2 , 5) ((a , true) ∷ []) 2 ∷ []) exhausted
accepted = refl

refused : Traces.by-store (its-keys five-six) same-fuel plenty 3 [] one-two (ret 5) (λ o _ → o) ≡ outcome (trace (1 , 5) ((a , false) ∷ []) 2 ∷ trace (2 , 5) ((a , false) ∷ []) 2 ∷ []) exhausted
refused = refl
