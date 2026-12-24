{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E: the program of `ending` with its recursive call at another place than the
-- generator's. The producer computes the place from the source term. Accepted at the right
-- one: CA12E.Neighbours.endsᵗ.
-- expect: UnequalTerms
-- because: z != false ∷ [] ++ z of type List Bool
module CA12E.StrayCall where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import Kics.Examples using (coinᴸ; coinᴱ)
open import Link.Places using (Translates)
open import CA12E.Produce
open import CA12E.Programs using (endingᴱ)
open import CA12E.Derived using (coinᵗ)

strayᴸ : Supply → Natᴸ → Natᴸ → Natᴸ
strayᴸ s a zeroᴸ           = choiceᴺ (ident s) (coinᴸ (left (left s))) a
strayᴸ s a (sucᴸ n)        = sucᴸ (strayᴸ (left s) a n)
strayᴸ s a (choiceᴺ i l r) = choiceᴺ i (strayᴸ s a l) (strayᴸ s a r)
strayᴸ s a failᴺ           = failᴺ

stray : Translates endingᴱ strayᴸ
stray = stepwise-for [] ((quote coinᴱ , quote coinᵗ) ∷ []) strayᴸ endingᴱ
