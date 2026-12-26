{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21O, the link to the source for CA18B's query with the fee, as step CA11H made it
-- for the query without one. The source term, the lifted program and the tree are CA18B's
-- and were generated there. The four functions that the query calls have their translations
-- from the study and from CA11H. Only the query itself and its three numbers are new.
module CA21O.Source where

open import Kics.Base
open import Kics.Runtime
open import Kics.Supplies using (sides; within; below-left)
open import Kics.Examples using (upToᴱ; +ᴱ)
open import Kics.Types using (Pairᴸ; observePair)
open import Link.Places
open import Link.Translate
open import Link.Correct using (closed-correct)
open import Link.Derive using (derive; Certificates)
open import Meaning.Demand hiding (join)
open import Search.Certificate
open import Search.Programs using (numᴸ)
open import Search.Sources using (numᴱ)
open import Search.UpTo using (numᵗ)
open import Translated using (upToᵗ; +ᵗ)
open import CA11H.Workload using (minusᴱ; settledᴱ)
open import CA11H.Linked using (minusᵗ; settledᵗ)
open import CA18B.Fee using (withFee; R-withFee; withFeeᴸ; withFeeᴱ; tree-of)

-- For any lifted arguments
withFeeᵗ : TranslatesFor R-withFee withFee
withFeeᵗ = derive ((quote upToᴱ , quote upToᵗ) ∷ (quote +ᴱ , quote +ᵗ) ∷ (quote minusᴱ , quote minusᵗ) ∷ (quote settledᴱ , quote settledᵗ) ∷ []) R-withFee withFee

private
  Three : Ctx
  Three = ∅ ▸ nat ▸ nat ▸ nat

  given : (t b c : Nat) → Args ∅ Three
  given t b c = ε ▹ numᴱ t ▹ numᴱ b ▹ numᴱ c

  -- Three numerals at the places that the generator would take. CA11H's own is private.
  three-numbers : (t b c : Nat) (s : Supply) → Tr* ∅ Three (given t b c) (λ _ → ((tt , numᴸ t) , numᴸ b) , numᴸ c) (below s)
  three-numbers t b c s = in* all
    (_▹ᵗ_ {apart = third} (_▹ᵗ_ {apart = second} (_▹ᵗ_ {apart = λ i ()} εᵗ (numᵗ t (left s))) (numᵗ b (left (right s)))) (numᵗ c (left (right (right s)))))
    where
    all : ((nowhere ∪ below (left s)) ∪ below (left (right s))) ∪ below (left (right (right s))) ⊆ below s
    all i (inl (inl (inr p))) = below-left s p
    all i (inl (inr p))       = within (false ∷ true ∷ []) s i p
    all i (inr p)             = within (false ∷ true ∷ true ∷ []) s i p
    second : Apart (nowhere ∪ below (left s)) (below (left (right s)))
    second i (inr p) q = sides [] (false ∷ []) s i p q
    third : Apart ((nowhere ∪ below (left s)) ∪ below (left (right s))) (below (left (right (right s))))
    third i (inl (inr p)) q = sides [] (false ∷ true ∷ []) s i p q
    third i (inr p)       q = sides [] (false ∷ []) (right s) i p q

-- The call of the generated term with a target and two bounds
source-of : (t b c : Nat) → Exp ∅ (nat ⊗ nat)
source-of t b c = call withFeeᴱ (given t b c)

program : (t b c : Nat) → Supply → Pairᴸ
program t b c s = withFeeᴸ (left s) (numᴸ t) (numᴸ b) (numᴸ c)

translated : (t b c : Nat) → Translates {∅} {nat ⊗ nat} (source-of t b c) (program t b c)
translated t b c s = call⁺ s (three-numbers t b c (right s)) (withFeeᵗ (left s))

-- `tree-of` is what CA18B searches.
translation-of : (t b c : Nat) → Translation {nat ⊗ nat} (source-of t b c) (tree-of t b c)
translation-of t b c = closed-correct (program t b c) (translated t b c [])

result : (t b c fuel : Nat) → Outcome (Nat × Nat)
result t b c fuel = search fuel [] (tree-of t b c)

certified : (t b c fuel : Nat) → Certificate {nat ⊗ nat} (source-of t b c) (tree-of t b c) fuel (result t b c fuel)
certified t b c = certificate (tree-of t b c) (translation-of t b c)
