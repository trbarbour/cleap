{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35F, closed cases with numbers written by hand.
module CA35F.Controls where

open import Kics.Base
open import CA13H.Language using (Problem ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA31D.Controls using (even-sum ; odd-sum)
open import CA33E.Controls using (forced-one)
open import CA35F.Fourth
open import CA35F.Solved

private variable
  j : Nat

pattern n₀ = inl tt
pattern n₁ = inr (inl tt)
pattern n₂ = inr (inr (inl tt))
pattern n₃ = inr (inr (inr (inl tt)))

-- Four names, of which the newest is hidden. The three positions show the other names, the oldest first.
with-hidden : Problem 4 → Block 3
with-hidden = block 4 (((tt , n₃) , n₂) , n₁)

-- One name in all three positions, and another one that is hidden
repeated : Problem 2 → Block 3
repeated = block 2 (((tt , n₁) , n₁) , n₁)

anything : Block 3
anything = with-hidden []

-- The first two positions differ, by way of the hidden name.
opposite : Block 3
opposite = with-hidden (n₀ ≐ n₃ ∷ n₀ ≢ n₂ ∷ [])

third-is : Bool → Block 3
third-is b = with-hidden (n₁ is b ∷ [])

three-of : (a b c : Block j) → Maybe (Solved j)
three-of a b c = solve-block (joint (joint a b) c)

------------------------------------------------------------------------
-- 1. What is kept: a free bit, the same one turned round, and a fixed bit. The hidden names are gone.

kept-of-three : three-of anything opposite (third-is true) ≡ just (solved 1 (((tt , (false , just (inl tt))) , (true , just (inl tt))) , (true , nothing)))
kept-of-three = refl

-- Two free bits, though the three blocks have twelve names
two-free : (number-of (three-of anything opposite anything) ≡ 4) × (tuples (joint (joint anything opposite) anything) ≡ 4)
two-free = refl , refl

-- One name in all three positions is one free bit.
one-name : three-of (repeated []) anything anything ≡ just (solved 1 (((tt , (false , just (inl tt))) , (false , just (inl tt))) , (false , just (inl tt))))
one-name = refl

------------------------------------------------------------------------
-- 2. A fourth block

private
  both-ways : Maybe (Solved 3) → Block 3 → Block 3 → Nat × Nat
  both-ways S abc e = with-solved S e , tuples (joint abc e)

-- It fits, or it says that two positions are equal which are opposite, or it wants another bit at the third one.
fits : both-ways (three-of anything opposite anything) (joint (joint anything opposite) anything) (third-is true) ≡ (2 , 2)
fits = refl

conflicting : (with-solved (three-of anything opposite anything) (with-hidden (n₂ ≐ n₃ ∷ [])) ≡ 0) × (with-solved (three-of anything opposite anything) (with-hidden (n₂ ≢ n₃ ∷ [])) ≡ 4)
conflicting = refl , refl

other-bit : (with-solved (three-of anything opposite (third-is true)) (third-is false) ≡ 0) × (with-solved (three-of anything opposite (third-is true)) (third-is true) ≡ 2)
other-bit = refl , refl

-- The fourth block says its condition by way of its own hidden name.
by-hidden : (with-solved (three-of anything anything anything) opposite ≡ 4) × (with-solved (three-of anything anything anything) (with-hidden (n₀ ≐ n₃ ∷ n₀ ≐ n₂ ∷ n₀ is true ∷ [])) ≡ 2)
by-hidden = refl , refl

-- One name of the fourth block in all positions doesn't fit opposite ones.
repeated-positions : (with-solved (three-of anything opposite anything) (repeated []) ≡ 0) × ((with-solved (three-of anything anything anything) (repeated []) ≡ 2) × (with-solved (three-of anything anything anything) (repeated (n₀ is true ∷ n₁ ≐ n₀ ∷ [])) ≡ 1))
repeated-positions = refl , refl , refl

-- An empty triple keeps nothing, and the fourth block isn't looked at.
empty-triple : (three-of (repeated []) opposite anything ≡ nothing) × ((with-solved (three-of (repeated []) opposite anything) anything ≡ 0) × (number-of (three-of (repeated []) opposite anything) ≡ 0))
empty-triple = refl , refl , refl

------------------------------------------------------------------------
-- 3. Four blocks. CA33E's planes need no question for all four, and CA31D's two families do.

of-four : (Block 3 → Block 3 → Block 3 → Block 3 → Answer) → Family (Block 3) 4 → Answer
of-four f ((((_ , a) , b) , c) , e) = f a b c e

private
  each-use : Family (Block 3) 4 → Answer × (Answer × (Answer × (Answer × Answer)))
  each-use as = of-four afresh as , (of-four (λ a b c e → reusing a b c e first-three) as , (of-four (λ a b c e → reusing a b c e fewest) as , (of-four (λ a b c e → reusing a b c e most) as , of-four (λ a b c e → reusing a b c e least-work) as)))

planes : (by-table forced-one ≡ 8) × (each-use forced-one ≡ (answer 8 false , (answer 8 false , (answer 8 false , (answer 8 false , answer 8 false)))))
planes = refl , refl

even : (by-table even-sum ≡ 7) × (each-use even-sum ≡ (answer 7 true , (answer 7 true , (answer 7 true , (answer 7 true , answer 7 true)))))
even = refl , refl

odd : (by-table odd-sum ≡ 8) × (each-use odd-sum ≡ (answer 8 true , (answer 8 true , (answer 8 true , (answer 8 true , answer 8 true)))))
odd = refl , refl

-- The triple with the fewest free bits, and the one with the most
private
  one two none : Part 3
  one  = part (three-of anything opposite (third-is true)) anything
  two  = part (three-of anything opposite anything) anything
  none = part (three-of (repeated []) opposite anything) anything

the-lightest : (weight (three (among fewest one two none two)) ≡ 0) × ((weight (three (among most one two none two)) ≡ 3) × (weight (three (among first-three one two none two)) ≡ 2))
the-lightest = refl , refl , refl

-- The least is left to do by a triple that leaves out the block with few names and conditions, though all of them show the same.
private
  long short : Part 3
  long  = part (three-of anything opposite anything) opposite
  short = part (three-of anything opposite anything) (repeated [])

the-shortest : (among least-work long long short long ≡ short) × ((work long ≡ 19) × (work short ≡ 5))
the-shortest = refl , refl , refl
