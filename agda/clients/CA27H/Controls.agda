{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27H, closed cases with results written by hand, and refuted claims. The plan has two
-- blocks, 0 and 1, and the fuel pays for both.
module CA27H.Controls where

open import Kics.Base
open import Kics.Bag using (trans ; cong)
open import Kics.Runtime using (Status ; exhausted ; cut ; _≤_)
open import CA13D.Arithmetic using (_*_)
open import CA13D.General using (size)
open import CA19B.Controls using (a ; b ; c ; sevens)
open import CA19B.Plan hiding (none)
open import CA24I.Session
open import CA25G.Marked
open import CA25G.Right using (occurs)
open import CA27H.Forks
open import CA27H.Bound

start : Marked {Nat} {Nat}
start = open-marked (sevens a b)

cost : Forks → List Nat
cost fs = charges 2 [] fs start

first status all : Request
first  = a-page 1
status = the-status
all    = a-page 5

-- One line: each block once.
one-line : cost (line (first ∷ status ∷ all ∷ status ∷ [])) ≡ 0 ∷ 1 ∷ []
one-line = refl

-- Two requests to the first session. Each prices from block 0 on.
two-lines : (cost (ask status none (ask status none none)) ≡ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) × (cost (ask first none (ask status none none)) ≡ 0 ∷ 0 ∷ 1 ∷ [])
two-lines = refl , refl

-- Forked after the first answer: block 0 is shared, and block 1 is priced on both lines.
later-fork : cost (ask first (ask status none (ask all none none)) none) ≡ 0 ∷ 1 ∷ 1 ∷ []
later-fork = refl

-- A line that needs no block more doesn't count, though the bound counts it.
quiet-line : (cost (ask first (ask (a-page 0) none (ask status none none)) none) ≡ 0 ∷ 1 ∷ []) × (ends (ask first (ask (a-page 0) none (ask status none none)) none) ≡ 2)
quiet-line = refl , refl

-- Any number of lines from a cold session: all of them price block 0.
cold : (k : Nat) → size (cost (fan k (line (status ∷ [])) none)) ≡ k * 2
cold k = fan-exact 2 [] all-of k (line (status ∷ [])) start

-- After one question for the status they are free, whatever they ask for.
warmed : (fs : Forks) → size (cost (ask status fs none)) ≡ 2
warmed fs = warm-first 2 [] status fs start refl

hundred : (size (cost (fan 100 (line (status ∷ [])) none)) ≡ 200) × (size (cost (ask status (fan 100 (line (all ∷ [])) none) none)) ≡ 2)
hundred = refl , refl

------------------------------------------------------------------------
-- 1. No number is enough for all trees.

no-limit : (n : Nat) → ((fs : Forks) → size (cost fs) ≤ n) → ⊥
no-limit n h = too-many n (Kics.Bag.subst (_≤ n) (cold (suc n)) (h (fan (suc n) (line (status ∷ [])) none)))
  where
  open import CA10E.Budgets using (≤-trans)
  open import CA13D.Arithmetic using (never)
  import Kics.Bag
  double : (n : Nat) → n ≤ n * 2
  double zero    = tt
  double (suc n) = ≤-trans n (n * 2) (suc (n * 2)) (double n) (step (n * 2))
    where
    step : (n : Nat) → n ≤ suc n
    step zero    = tt
    step (suc n) = step n
  too-many : (n : Nat) → suc n * 2 ≤ n → ⊥
  too-many n l = never n (≤-trans (suc n) (suc n * 2) n (double (suc n)) l)

-- 2. A status that says `cut` doesn't warm. With fuel for no block it stops at the first one,
-- and each page prices the other.
cold-status : (charges 1 [] (ask status (fan 3 (line (all ∷ [])) none) none) (open-marked (split a (block 1 (b , tt) [] λ _ → 7) (block 0 tt [] λ _ → 8))) ≡ 0 ∷ 1 ∷ 1 ∷ 1 ∷ [])
            × (charges 1 [] (ask all (fan 3 (line (all ∷ [])) none) none) (open-marked (split a (block 1 (b , tt) [] λ _ → 7) (block 0 tt [] λ _ → 8))) ≡ 0 ∷ 1 ∷ [])
cold-status = refl , refl
