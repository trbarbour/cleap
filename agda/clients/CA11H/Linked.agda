{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11H, the link to the source: a translation of both queries, for a target and
-- two bounds that are variables, and CA8's certificate at every fuel. The source side
-- starts at the terms that `certify` generated from the declarations.
module CA11H.Linked where

open import Kics.Base
open import Kics.Runtime
open import Kics.Supplies using (sides; within; below-left)
open import Kics.Examples using (upToᴱ; +ᴱ; _+ᴸ_)
open import Kics.Types
open import Link.Places
open import Link.Read using (Envᴸ)
open import Link.Translate
open import Link.Correct using (closed-correct)
open import Link.Derive using (derive; Certificates)
open import Meaning.Demand hiding (join)
open import Search.Certificate
open import Search.Sources using (numᴱ)
open import Search.Programs using (numᴸ)
open import Search.UpTo using (numᵗ)
open import Translated using (upToᵗ; +ᵗ)
open import CA11H.Workload

------------------------------------------------------------------------
-- The functions that match on an argument, by hand: `derive` doesn't cover them. None
-- of their steps chooses, and the two that don't recur name any place for a next one.

lessᵗ : TranslatesFor coin-links less
lessᵗ s = rec⁺ s (λ s n _ → lessᴸ s n) here (false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → fail⁺ s λ _ → refl) (λ s → varᵗ (there here) λ _ → refl) (λ s i ()) (λ s i _ ())

-- One step hands the result of the step below to `less`.
minusᵗ : TranslatesFor coin-links minus
minusᵗ s = rec⁺ s (λ { s n ((_ , m) , _) → minusᴸ s m n }) here (false ∷ false ∷ true ∷ []) (λ s → below (left s))
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → var⁺ s (there here))
  (λ s → inᵗ (λ { i (inl (inl ())) ; i (inl (inr ())) ; i (inr b) → b })
    (callᵗ (λ _ → refl) (_▹ᵗ_ {apart = λ i ()} εᵗ (varᵗ here λ _ → refl)) (lessᵗ (left s)) λ { i (inl ()) ; i (inr ()) }))
  (λ s i → below-left s) (λ s i a b → sides [] (false ∷ false ∷ []) s i b a)

settledᵗ : TranslatesFor coin-links settled
settledᵗ s = rec⁺ s (λ { s n (_ , p) → settledᴸ s n p }) (there here) (false ∷ []) (λ _ → nowhere)
  record { at-zero = λ _ _ → refl ; at-suc = λ _ _ _ → refl ; at-choice = λ _ _ _ _ _ → refl ; at-fail = λ _ _ → refl }
  (λ s → var⁺ s here)
  (λ s → inᵗ (λ { i (inl ()) ; i (inr ()) }) (pairᵗ (λ _ → refl) (failᵗ λ _ → refl) (failᵗ λ _ → refl) λ i ()))
  (λ s i ()) (λ s i _ ())

------------------------------------------------------------------------
-- The two queries, for any lifted arguments

changeᵗ : TranslatesFor coin-links change
changeᵗ = derive ((quote upToᴱ , quote upToᵗ) ∷ (quote +ᴱ , quote +ᵗ) ∷ (quote minusᴱ , quote minusᵗ) ∷ (quote settledᴱ , quote settledᵗ) ∷ []) coin-links change

redrawnᵗ : TranslatesFor coin-links redrawn
redrawnᵗ = derive ((quote upToᴱ , quote upToᵗ) ∷ (quote +ᴱ , quote +ᵗ) ∷ (quote minusᴱ , quote minusᵗ) ∷ (quote settledᴱ , quote settledᵗ) ∷ []) coin-links redrawn

------------------------------------------------------------------------
-- The calls with three numbers

private
  Three : Ctx
  Three = ∅ ▸ nat ▸ nat ▸ nat

  definition : Query → Exp Three (nat ⊗ nat)
  definition tied  = changeᴱ
  definition loose = redrawnᴱ

  given : (t b c : Nat) → Args ∅ Three
  given t b c = ε ▹ numᴱ t ▹ numᴱ b ▹ numᴱ c

  -- The study has rules for calls with one and with two arguments. This is the one for three
  -- numerals, at the places that the generator would take.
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

source-of : Query → (t b c : Nat) → Exp ∅ (nat ⊗ nat)
source-of q t b c = call (definition q) (given t b c)

translated : (q : Query) (t b c : Nat) → Translates {∅} {nat ⊗ nat} (source-of q t b c) (program q t b c)
translated tied  t b c s = call⁺ s (three-numbers t b c (right s)) (changeᵗ (left s))
translated loose t b c s = call⁺ s (three-numbers t b c (right s)) (redrawnᵗ (left s))

translation-of : (q : Query) (t b c : Nat) → Translation {nat ⊗ nat} (source-of q t b c) (tree q t b c)
translation-of q t b c = closed-correct (program q t b c) (translated q t b c [])

certified : (q : Query) (t b c fuel : Nat) → Certificate {nat ⊗ nat} (source-of q t b c) (tree q t b c) fuel (result q t b c fuel)
certified q t b c = certificate (tree q t b c) (translation-of q t b c)
