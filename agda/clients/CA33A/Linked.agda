{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33A, the link from the guide's DECLARATION `joined` to the tree that its `ask`
-- searches. It says nothing about x + 4 * y, and no equation is a premise. Four links:
--
--   1. `joined` to its source term `joinedᴱ` and its program `joinedᴸ`: made by `certify`,
--      from the declaration's own clauses. That is a computation of the host and no theorem.
--      `TranslatesFor R-joined joined` computes both again and refuses an entry that differs.
--   2. `joinedᴱ` to `joinedᴸ`, for any arguments at any supply: `joinedᵗ`, a theorem.
--   3. With three numbers, observed: `translation-of`, the relation of CA11H and CA8.
--   4. What a search with some fuel shows of that tree: `certified`.
module CA33A.Linked where

open import Kics.Base
open import Kics.Runtime
open import Kics.Supplies using (sides; within; below-left)
open import Kics.Examples using (upToᴱ; +ᴱ)
open import Kics.Types using (Pairᴸ; observePair)
open import Link.Places
open import Link.Translate
open import Link.Correct using (closed-correct)
open import Link.Derive using (derive)
open import Meaning.Demand hiding (join)
open import Search.Certificate
open import Search.Sources using (numᴱ)
open import Search.Programs using (numᴸ)
open import Search.UpTo using (numᵗ)
open import Translated using (upToᵗ; +ᵗ)
open import CA11H.Workload using (minusᴱ; settledᴱ)
open import CA11H.Linked using (minusᵗ; settledᵗ)
open import CA31A.Stock using (joined; joinedᴸ; joinedᴱ; R-joined; ask)
open import CA31A.Same using (guide)

------------------------------------------------------------------------
-- 1 and 2. The declaration, for any lifted arguments

joinedᵗ : TranslatesFor R-joined joined
joinedᵗ = derive ((quote upToᴱ , quote upToᵗ) ∷ (quote +ᴱ , quote +ᵗ) ∷ (quote minusᴱ , quote minusᵗ) ∷ (quote settledᴱ , quote settledᵗ) ∷ []) R-joined joined

------------------------------------------------------------------------
-- 3. The call with three numbers

private
  Three : Ctx
  Three = ∅ ▸ nat ▸ nat ▸ nat

  given : (t b c : Nat) → Args ∅ Three
  given t b c = ε ▹ numᴱ t ▹ numᴱ b ▹ numᴱ c

  -- CA11H.Linked has this rule for its own two queries, and keeps it private.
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

-- The source: the declaration's own term, called with three numerals
source-of : (t b c : Nat) → Exp ∅ (nat ⊗ nat)
source-of t b c = call joinedᴱ (given t b c)

-- The program, at any supply. The callee is at the left, as the generator does it.
program : (t b c : Nat) → Supply → Pairᴸ
program t b c s = joinedᴸ (left s) (numᴸ t) (numᴸ b) (numᴸ c)

translated : (t b c : Nat) → Translates {∅} {nat ⊗ nat} (source-of t b c) (program t b c)
translated t b c s = call⁺ s (three-numbers t b c (right s)) (joinedᵗ (left s))

-- The guide's `ask` starts at `left []`, and that is this program at `[]`.
at-the-guide's-supply : (t b c fuel : Nat) → (observePair (program t b c []) ≡ guide joinedᴸ t b c) × (ask joinedᴸ t b c fuel ≡ search fuel [] (guide joinedᴸ t b c))
at-the-guide's-supply t b c fuel = refl , refl

translation-of : (t b c : Nat) → Translation {nat ⊗ nat} (source-of t b c) (guide joinedᴸ t b c)
translation-of t b c = closed-correct (program t b c) (translated t b c [])

------------------------------------------------------------------------
-- 4. The guide's search, with any fuel

certified : (t b c fuel : Nat) → Certificate {nat ⊗ nat} (source-of t b c) (guide joinedᴸ t b c) fuel (ask joinedᴸ t b c fuel)
certified t b c = certificate (guide joinedᴸ t b c) (translation-of t b c)
