{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37E, a closed case that takes seconds, so nothing imports it: family 311 of CA36R's held-out families, eight blocks that show five bits.
-- CA36E's verdict names five blocks, but no tuple is in five of them, and singles - pairs + triples - fours is the number of the union.
module CA37E.Family311 where

open import Kics.Base
open import CA13H.Language using (Var ; Problem ; _is_ ; _≐_ ; _≢_)
open import CA27F.Union using (Block ; block ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA36E.Controls using (in-full)
open import CA36E.Quads
open import CA37E.Blocks using (of-five)

private
  a b c d e : Var 5
  a = inr (inr (inr (inr (inl tt))))
  b = inr (inr (inr (inl tt)))
  c = inr (inr (inl tt))
  d = inr (inl tt)
  e = inl tt

  showing : Problem 5 → Block 5
  showing = block 5 (((((tt , a) , b) , c) , d) , e)

family-311 : Family (Block 5) 8
family-311 = (((((((tt , showing (c is false ∷ a ≐ e ∷ [])) , showing (b ≢ a ∷ [])) , showing (b is true ∷ d ≢ b ∷ b ≐ a ∷ [])) , showing (b ≢ c ∷ e is true ∷ []))
           , showing (c ≐ d ∷ [])) , showing (a is false ∷ [])) , showing (b ≐ d ∷ [])) , showing (c is true ∷ d is false ∷ c ≢ a ∷ [])

-- The first two blocks, and the fifth, sixth and seventh
these : Five 8
these = five (inr (inr (inr (inr (inr (inr (inr (inl tt)))))))) (inr (inr (inr (inr (inr (inr (inl tt))))))) (inr (inr (inr (inl tt)))) (inr (inr (inl tt))) (inr (inl tt))

named : (in-full family-311 ≡ (five-share these [] , 32)) × ((by-table family-311 ≡ 32) × (tuples (of-five family-311 these) ≡ 0))
named = refl , refl , refl
