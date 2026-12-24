{-# OPTIONS --safe --cubical-compatible #-}

-- The link is for observers that ask for a result. A demand for nothing isn't one.
-- expect: UnequalTerms
-- because: ⊤ !=< ⊥
module CA11G.AsksNothing where

open import Kics.Base
open import Meaning.Demand using (nat; ⊥ᵖ; sucᵖ)
open import Link.Read using (demand)
open import CA11G.Match using (Asks; demand-asks)

control : Asks nat (λ t → demand nat t (sucᵖ ⊥ᵖ))
control = demand-asks nat (sucᵖ ⊥ᵖ) tt

wrong : Asks nat (λ t → demand nat t ⊥ᵖ)
wrong = demand-asks nat ⊥ᵖ tt
