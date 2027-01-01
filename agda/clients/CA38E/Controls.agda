{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38E, closed cases.
--
-- * One tuple shown six times. Each of the six fives shares it, and the sum misses it five times: a pivot gives 5, all six entries 6.
-- * Two tuples, each shown five times. No pivot is in both fives, so the best pivot gives 1 of 2.
-- * A five in two orders, and a better number for it: one entry, and a total of the better number.
module CA38E.Controls where

open import Kics.Base
open import Kics.Bag using (trans ; cong)
open import Kics.Runtime using (_≤_)
open import CA13H.Language using (Var ; _is_)
open import CA27F.Union using (Block ; block ; tuples)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (everyone)
open import CA30R.Ledger using (larger)
open import CA34H.Cliques using (names)
open import CA36E.Quads using (Five ; five)
open import CA37E.Blocks using (singles ; pairs ; triples ; fours ; missed ; of-five)
open import CA38E.Blocks
open import CA38E.Evidence

------------------------------------------------------------------------
-- 1. One tuple six times

point : Bool → Block 1
point b = block 1 (tt , inl tt) (inl tt is b ∷ [])

six : Family (Block 1) 6
six = (((((tt , point false) , point false) , point false) , point false) , point false) , point false

p₀ p₁ p₂ p₃ p₄ p₅ : Var 6
p₀ = inl tt
p₁ = inr (inl tt)
p₂ = inr (inr (inl tt))
p₃ = inr (inr (inr (inl tt)))
p₄ = inr (inr (inr (inr (inl tt))))
p₅ = inr (inr (inr (inr (inr (inl tt)))))

the-fives : List (Five 6)
the-fives = five p₁ p₂ p₃ p₄ p₅ ∷ five p₀ p₂ p₃ p₄ p₅ ∷ five p₀ p₁ p₃ p₄ p₅ ∷ five p₀ p₁ p₂ p₄ p₅ ∷ five p₀ p₁ p₂ p₃ p₅ ∷ five p₀ p₁ p₂ p₃ p₄ ∷ []

counted : {n : Nat} → Family (Block 1) n → List (Five n) → List (Entry n)
counted as []       = []
counted as (f ∷ fs) = (key f , tuples (of-five as f)) ∷ counted as fs

full : Book 6
full = take-in (counted six the-fives) []

-- One entry, the best pivot, what the sum misses, and all entries
one-tuple : (single full ≡ 1) × ((best full ≡ 5) × ((missed six ((tt , false) ∷ []) ≡ 5) × (total full ≡ 6)))
one-tuple = refl , refl , refl , refl

-- The sum with fours and these five are the union: 6 - 15 + 20 - 15 + 5 = 1.
the-union : (singles six + triples six) + best full ≡ (1 + pairs six) + fours six
the-union = refl

------------------------------------------------------------------------
-- 2. Two tuples, each five times

ten : Family (Block 1) 10
ten = ((((((((((tt , point false) , point false) , point false) , point false) , point false) , point true) , point true) , point true) , point true) , point true)

older : Var 6 → Var 10
older i = inr (inr (inr (inr i)))

news olds : Five 10
news = five (inl tt) (inr (inl tt)) (inr (inr (inl tt))) (inr (inr (inr (inl tt)))) (older p₀)
olds = five (older p₁) (older p₂) (older p₃) (older p₄) (older p₅)

two : Book 10
two = take-in (counted ten (news ∷ olds ∷ [])) []

two-tuples : (single two ≡ 1) × ((best two ≡ 1) × (missed ten ((tt , false) ∷ (tt , true) ∷ []) ≡ 2))
two-tuples = refl , refl , refl

------------------------------------------------------------------------
-- 3. The same five again

turned : key (five p₁ p₂ p₃ p₄ p₅) ≡ key (five p₄ p₁ p₅ p₃ p₂)
turned = refl

twice : List (Entry 6)
twice = (key (five p₁ p₂ p₃ p₄ p₅) , 1) ∷ (key (five p₄ p₁ p₅ p₃ p₂) , 3) ∷ (key (five p₅ p₄ p₃ p₂ p₁) , 2) ∷ []

one-entry : take-in twice [] ≡ (key (five p₁ p₂ p₃ p₄ p₅) , 3) ∷ []
one-entry = refl

------------------------------------------------------------------------
-- 4. Fewer than five blocks, and no evidence

private
  none-is-largest : {n : Nat} (ms : List (Var n)) → greatest (λ i → pivot i []) ms ≡ 0
  none-is-largest []       = refl
  none-is-largest (_ ∷ ms) = help (none-is-largest ms)
    where
    help : {a : Nat} → a ≡ 0 → larger 0 a ≡ 0
    help refl = refl

nothing-known : (n : Nat) → best {n} [] ≡ 0
nothing-known n = none-is-largest (names (everyone n))

-- So for up to four blocks any good book gives 0, and the sum with fours is the union anyway.
up-to-four : {j n : Nat} → n ≤ 4 → (as : Family (Block j) n) (b : Book n) → Good j as b → best b ≡ 0
up-to-four {n = n} h as b g = trans (cong best (too-few h as b g)) (nothing-known n)
