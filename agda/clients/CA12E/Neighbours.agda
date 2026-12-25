{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12E, the accepted neighbours of the files in test/refused/CA12E, where Derived has
-- none. Here the program, the source term or both are written by hand, and `quietly-for`
-- takes them past the registry. So what refuses their altered copies is the checker, by the
-- equations of the program, and not the registry's comparison with the generator.
module CA12E.Neighbours where

open import Kics.Base
open import Kics.Runtime
open import Kics.Types
open import Kics.Examples using (weighᴱ; coinᴸ; coinᴱ)
open import Meaning.Demand using (Exp; ∅; _▸_; nat; var; here; there; failᵉ; rec)
open import CA12E.Quiet
open import CA12E.Produce
open import CA12E.Programs using (belowᴸ; endingᴱ)
open import CA12E.Derived using (coinᵗ)
open import Link.Places using (Translates)

-- `below` once more. The step returns the predecessor, the newest variable but one. For
-- WrongPredecessor.
predecessorᴱ : Exp (∅ ▸ nat) nat
predecessorᴱ = rec (var here) failᵉ (var (there here))

predecessor° : Quiet predecessorᴱ belowᴸ
predecessor° = quietly-for [] belowᴸ predecessorᴱ

-- The program of `weigh`. For AlteredStep.
weighsᴸ : Supply → Natᴸ → Natᴸ → Natᴸ
weighsᴸ s a zeroᴸ           = sucᴸ a
weighsᴸ s a (sucᴸ n)        = sucᴸ (sucᴸ (weighsᴸ (left (left (left s))) a n))
weighsᴸ s a (choiceᴺ i l r) = choiceᴺ i (weighsᴸ s a l) (weighsᴸ s a r)
weighsᴸ s a failᴺ           = failᴺ

weighs° : Quiet weighᴱ weighsᴸ
weighs° = quietly-for [] weighsᴸ weighᴱ

-- The same with the recursive call at another place than the generator's. This too is
-- accepted, and rightly: no part of the function reads its supply, and Agda sees that, so
-- the two calls are equal by definition. The place matters only where something chooses.
elsewhereᴸ : Supply → Natᴸ → Natᴸ → Natᴸ
elsewhereᴸ s a zeroᴸ           = sucᴸ a
elsewhereᴸ s a (sucᴸ n)        = sucᴸ (sucᴸ (elsewhereᴸ (left s) a n))
elsewhereᴸ s a (choiceᴺ i l r) = choiceᴺ i (elsewhereᴸ s a l) (elsewhereᴸ s a r)
elsewhereᴸ s a failᴺ           = failᴺ

elsewhere° : Quiet weighᴱ elsewhereᴸ
elsewhere° = quietly-for [] elsewhereᴸ weighᴱ

-- The program of `ending`, whose arm for zero chooses. For StrayCall, where the call is at
-- another place and is refused.
endsᴸ : Supply → Natᴸ → Natᴸ → Natᴸ
endsᴸ s a zeroᴸ           = choiceᴺ (ident s) (coinᴸ (left (left s))) a
endsᴸ s a (sucᴸ n)        = sucᴸ (endsᴸ (left (left s)) a n)
endsᴸ s a (choiceᴺ i l r) = choiceᴺ i (endsᴸ s a l) (endsᴸ s a r)
endsᴸ s a failᴺ           = failᴺ

endsᵗ : Translates endingᴱ endsᴸ
endsᵗ = stepwise-for [] ((quote coinᴱ , quote coinᵗ) ∷ []) endsᴸ endingᴱ
