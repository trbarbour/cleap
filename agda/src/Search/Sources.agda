{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA8, the source side: the closed source expression for each query of
-- Search.Programs. No proof is needed to say what it is.
module Search.Sources where

open import Kics.Base
open import Kics.Examples hiding (one)
open import Meaning.Demand hiding (join)
open import Search.Programs

numᴱ : {Γ : Ctx} → Nat → Exp Γ nat
numᴱ zero    = zeroᵉ
numᴱ (suc n) = sucᵉ (numᴱ n)

upToCall : Nat → Exp ∅ nat
upToCall n = call upToᴱ (ε ▹ numᴱ n)

source-of : (q : Query) → Exp ∅ (type q)
source-of (up-to n) = upToCall n
source-of two-zeros = twoWayPairᴱ
