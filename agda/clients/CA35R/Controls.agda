{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35R, closed cases with numbers written by hand: four in a row, where only a certificate gives the number, the
-- neighbour with the same pairs and triples, where nothing does, certificates that don't fit, and what is lacking.
module CA35R.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; _is_ ; _≐_)
open import CA27F.Union using (Block ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (from-to)
open import CA30R.Spend using (Question ; triple)
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA33D.Controls using (known-with ; unchecked)
open import CA35D.Controls using (in-a-row ; four-times ; triangle) renaming (said to said-before)
open import CA35E.Controls using (three ; x ; y ; z)
open import CA35R.Quadruples

private variable
  j n : Nat

said : Family (Block j) n → List (Entry n) → List (Question n) → Verdict n
said as es qs = verdict as es (each tuples as) (known-with as qs)

made : (as : Family (Block j) n) → List (Question n) → Made as
made as qs = prepare as (each tuples as) (known-with as qs)

private
  p₁ p₂ p₃ p₄ : Var 4
  p₄ = inl tt
  p₃ = inr (inl tt)
  p₂ = inr (inr (inl tt))
  p₁ = inr (inr (inr (inl tt)))

  answers : List (Question 4)
  answers = six-pairs ++ four-triples

------------------------------------------------------------------------
-- 1. x is 0, x and y agree, y and z agree, z is 1. Each three share one tuple. CA35D stops at the four. The certificate is CA35E's
-- walk through all four conditions and five equations.

the-walk : List (Entry 4)
the-walk = (four p₁ p₂ p₃ p₄ , 9 ∷ 8 ∷ 10 ∷ 7 ∷ 4 ∷ 11 ∷ 3 ∷ 0 ∷ 12 ∷ []) ∷ []

number-now : (said-before in-a-row answers ≡ uncovered (four p₁ p₂ p₃ p₄) []) × ((made in-a-row answers ≡ certificate the-walk) × ((said in-a-row the-walk answers ≡ number-is 8) × (by-table in-a-row ≡ 8)))
number-now = refl , refl , refl , refl

-- Then safe limits close, and without the certificate they stay.
limits : (closed-by (said in-a-row the-walk answers) (from-to 7 9) ≡ from-to 8 8) × (closed-by (said in-a-row [] answers) (from-to 7 9) ≡ from-to 7 9)
limits = refl , refl

------------------------------------------------------------------------
-- 2. The same with z is 0. All pairs and triples have the same numbers, but now 000 is in all four blocks. The formula says 8, and there
-- are 7. The search gives the tuple, and the certificate from before isn't accepted.

in-a-ring : Family (Block 3) 4
in-a-ring = (((tt , three (x is false ∷ [])) , three (x ≐ y ∷ [])) , three (y ≐ z ∷ [])) , three (z is false ∷ [])

blocked : (made in-a-ring answers ≡ all-four (four p₁ p₂ p₃ p₄) (((tt , false) , false) , false)) × ((said in-a-ring the-walk answers ≡ uncovered (four p₁ p₂ p₃ p₄) []) × ((by-table in-a-ring ≡ 7) × (unchecked in-a-ring ≡ 8)))
blocked = refl , refl , refl , refl

------------------------------------------------------------------------
-- 3. Certificates that don't fit: for the same four in another order, none at all, one condition less, and one that comes after an
-- entry for the same four that isn't accepted. An entry for four others does no harm.

refused : (said in-a-row ((four p₄ p₃ p₂ p₁ , 9 ∷ 8 ∷ 10 ∷ 7 ∷ 4 ∷ 11 ∷ 3 ∷ 0 ∷ 12 ∷ []) ∷ []) answers ≡ uncovered (four p₁ p₂ p₃ p₄) [])
        × ((said in-a-row ((four p₁ p₂ p₃ p₄ , []) ∷ []) answers ≡ uncovered (four p₁ p₂ p₃ p₄) [])
        × ((said in-a-row ((four p₁ p₂ p₃ p₄ , 9 ∷ 8 ∷ 10 ∷ 7 ∷ 4 ∷ 11 ∷ 3 ∷ 0 ∷ []) ∷ []) answers ≡ uncovered (four p₁ p₂ p₃ p₄) [])
        × (said in-a-row ((four p₁ p₂ p₃ p₄ , []) ∷ the-walk) answers ≡ uncovered (four p₁ p₂ p₃ p₄) [])))
refused = refl , refl , refl , refl

harmless : said in-a-row ((four p₁ p₁ p₁ p₁ , []) ∷ the-walk) answers ≡ number-is 8
harmless = refl

------------------------------------------------------------------------
-- 4. A certificate for all four is no answer to a question about three.

one-lacking : said in-a-row the-walk (six-pairs ++ (triple p₁ p₂ p₃ ∷ triple p₁ p₂ p₄ ∷ triple p₁ p₃ p₄ ∷ [])) ≡ lacking (triple p₂ p₃ p₄) []
one-lacking = refl

------------------------------------------------------------------------
-- 5. Where CA35D has the number, nothing needs an entry. The same block four times stays without one.

as-before : (made triangle answers ≡ certificate []) × (said triangle [] answers ≡ number-is 4)
as-before = refl , refl

the-same : (made four-times answers ≡ all-four (four p₁ p₂ p₃ p₄) ((tt , false) , false)) × (said four-times [] answers ≡ uncovered (four p₁ p₂ p₃ p₄) [])
the-same = refl , refl
