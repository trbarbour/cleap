{-# OPTIONS --safe --cubical-compatible #-}

-- All answers were found, and still a cut is no evidence for that.
-- expect: UnequalTerms
-- because: Exhausted (status (search 1 [] program))
module CA13G.CutAsFinished where

open import Kics.Base
open import Kics.Runtime
open import Kics.Bag using (_≅_)
open import CA13G.Source
open import CA13G.Observe
open import CA13G.Correspond
open import CA13G.Cases
open Program constructor-of Cut.only-failure

control : empty ∈ answers (search 2 [] program) ≅ (Cut.only-failure ⇓ˡ constructorᵖ empty)
control = finished 2 empty tt

wrong : empty ∈ answers (search 1 [] program) ≅ (Cut.only-failure ⇓ˡ constructorᵖ empty)
wrong = finished 1 empty tt
