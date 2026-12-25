{-# OPTIONS --safe --cubical-compatible #-}

-- With one coin allowed, taking it costs a choice, though b + c - t + y is 0.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA12D.ZeroBoundPrice where

open import Kics.Base
open import Kics.Bag using (from)
open import Kics.Runtime
open import CA12D.Replay

accepted : (1 , 0) ∈ answers (reference 1 1 0 1)
accepted = from (returned≅ 1 1 0 1 {1 , 0}) ((tt , tt , refl) , tt)

refused : (1 , 0) ∈ answers (reference 1 1 0 0)
refused = from (returned≅ 1 1 0 0 {1 , 0}) ((tt , tt , refl) , tt)
