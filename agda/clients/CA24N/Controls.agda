{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24N, closed cases with results written by hand, and keys that are too short.
module CA24N.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA13I.Replay using (trace)
open import CA20L.Product using (pair)
open import CA24N.Reuse

private variable
  A : Set

-- Which records may serve
Enough′ : (Nat → Nat → Bool) → Set
Enough′ serves = (m n : Nat) → serves m n ≡ true → m ≤ n

a b c : ID
a = false ∷ []
b = true ∷ []
c = true ∷ true ∷ []

size : List A → Nat
size []       = 0
size (_ ∷ xs) = suc (size xs)

nothing-noted : ID → Bool
nothing-noted _ = false

always : Nat → Nat → Bool
always _ _ = true

plenty : Nat
plenty = 9

-- The pairs and the number of records at the end
stored : (ID → Bool) → (Nat → Nat → Bool) → Nat → Tree Nat → Tree Nat → Outcome (Nat × Nat) × Nat
stored relevant serves n t u = Pairs.by-store relevant serves plenty n [] t u λ o s → o , size s

------------------------------------------------------------------------
-- 1. The same answer twice, after different decisions on `b`. Both have the same fuel left.

twice-zero five-six : Tree Nat
twice-zero = choice b (ret 0) (ret 0)
five-six   = choice b (ret 5) (ret 6)

right-one : (stored (its-keys five-six) same-fuel 3 twice-zero five-six ≡ (outcome ((0 , 5) ∷ (0 , 6) ∷ []) exhausted , 2))
          × (Pairs.by-scope (its-keys five-six) 3 [] twice-zero five-six ≡ outcome ((0 , 5) ∷ (0 , 6) ∷ []) exhausted)
right-one = refl , refl

-- Wrong: the answer and the fuel are the same, so the record is taken. It knows nothing of `b`,
-- so both successes get both numbers.
by-answer-and-fuel : stored nothing-noted same-fuel 3 twice-zero five-six ≡ (outcome ((0 , 5) ∷ (0 , 6) ∷ (0 , 5) ∷ (0 , 6) ∷ []) exhausted , 1)
by-answer-and-fuel = refl

FuelIsEnough : Set
FuelIsEnough = (t u : Tree Nat) (n : Nat) → Pairs.by-store nothing-noted same-fuel plenty n [] t u (λ o _ → o) ≡ search n [] (pair t u)
decisions-needed : FuelIsEnough → ⊥
decisions-needed h with cong (λ o → size (answers o)) (h twice-zero five-six 3)
... | ()

------------------------------------------------------------------------
-- 2. A key that the second tree hasn't got is no part of the key. One record serves both.

one-two : Tree Nat
one-two = choice a (ret 1) (ret 2)

shared-by-both : stored (its-keys five-six) same-fuel 3 one-two five-six ≡ (outcome ((1 , 5) ∷ (1 , 6) ∷ (2 , 5) ∷ (2 , 6) ∷ []) exhausted , 1)
shared-by-both = refl
-- Noted down all the same, it makes two records. That is right and saves nothing.
exact-state : stored everything same-fuel 3 one-two five-six ≡ (outcome ((1 , 5) ∷ (1 , 6) ∷ (2 , 5) ∷ (2 , 6) ∷ []) exhausted , 2)
exact-state = refl

-- Each pair has the way of its own success, not that of the one that had the record made.
own-ways : Traces.by-store (its-keys five-six) same-fuel plenty 3 [] one-two five-six (λ o _ → o) ≡
  outcome (trace (1 , 5) ((b , false) ∷ (a , false) ∷ []) 1 ∷ trace (1 , 6) ((b , true) ∷ (a , false) ∷ []) 1
         ∷ trace (2 , 5) ((b , false) ∷ (a , true) ∷ []) 1 ∷ trace (2 , 6) ((b , true) ∷ (a , true) ∷ []) 1 ∷ []) exhausted
own-ways = refl

------------------------------------------------------------------------
-- 3. Unequal fuel. The number 1 costs one unit, and 2 and 3 cost two. In `dear-first` they come first.

dear-last dear-first : Tree Nat
dear-last  = choice a (ret 1) (choice c (ret 2) (ret 3))
dear-first = choice a (choice c (ret 2) (ret 3)) (ret 1)

-- A record with more fuel serves less. The other way round a second one is made.
one-record : (stored (its-keys five-six) less-fuel 2 dear-last five-six ≡ (outcome ((1 , 5) ∷ (1 , 6) ∷ []) cut , 1))
           × (stored (its-keys five-six) same-fuel 2 dear-last five-six ≡ (outcome ((1 , 5) ∷ (1 , 6) ∷ []) cut , 2))
one-record = refl , refl
two-records : stored (its-keys five-six) less-fuel 2 dear-first five-six ≡ (outcome ((1 , 5) ∷ (1 , 6) ∷ []) cut , 2)
two-records = refl

-- Wrong: a record is taken whatever its fuel was. It was made with none, and `1` has one unit.
AnyFuel : Set
AnyFuel = (t u : Tree Nat) (n : Nat) → Pairs.by-store (its-keys u) always plenty n [] t u (λ o _ → o) ≡ search n [] (pair t u)
fuel-needed : AnyFuel → ⊥
fuel-needed h with cong (λ o → size (answers o)) (h dear-first five-six 2)
... | ()
not-enough : Enough′ always → ⊥
not-enough h = h 1 0 refl

------------------------------------------------------------------------
-- 4. The common key last. A record in scope begins below it, so none is shared. The store finds them.

common-late : Tree Nat
common-late = choice a (choice b (ret 1) (ret 2)) (choice b (ret 3) (ret 4))
late-records : stored (its-keys five-six) same-fuel 3 common-late five-six ≡ (outcome ((1 , 5) ∷ (2 , 6) ∷ (3 , 5) ∷ (4 , 6) ∷ []) exhausted , 2)
late-records = refl
-- With room for one record only the newest is there, and each success has made its own.
one-place : Pairs.by-store (its-keys five-six) same-fuel 1 3 [] common-late five-six (λ o s → o , size s) ≡ (outcome ((1 , 5) ∷ (2 , 6) ∷ (3 , 5) ∷ (4 , 6) ∷ []) exhausted , 1)
one-place = refl
