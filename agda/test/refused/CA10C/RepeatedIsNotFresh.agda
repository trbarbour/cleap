{-# OPTIONS --safe --cubical-compatible #-}

-- Chains are compared by CA10C.Fresh.same-outcome, which asks that no identifier is met
-- twice. For a chain that repeats one the premise can't be given.
-- expect: UnequalTerms
-- because: just true != nothing
module CA10C.RepeatedIsNotFresh where

open import Kics.Base
open import Kics.Runtime
open import CA10C.Chains
open import CA10C.Fresh

i j : ID
i = false ∷ []
j = true ∷ []

apart : search 2 [] (chain (i ∷ j ∷ [])) ≡ countdown 2 2
apart = same-outcome 2 [] (i ∷ j ∷ []) (refl , refl , tt)

again : search 2 [] (chain (i ∷ i ∷ [])) ≡ countdown 2 2
again = same-outcome 2 [] (i ∷ i ∷ []) (refl , refl , tt)
