{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35D, closed cases with numbers written by hand: three blocks of which each two share something but not all three, beside
-- one that shows everything, four blocks that are the same, four in a row that share nothing though each three do, and
-- what is lacking.
module CA35D.Controls where

open import Kics.Base
open import CA13H.Language using (Var ; _is_ ; _≐_ ; _≢_ ; Problem)
open import CA27F.Union using (Block ; block ; joint ; tuples)
open import CA29D.Controls using (by-table)
open import CA29D.Forest using (Family)
open import CA30E.Grow using (each)
open import CA30R.Ledger using (Limits ; from-to)
open import CA30R.Spend using (Question ; pair ; triple)
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA33D.Controls using (known-with ; unchecked)
open import CA34H.Controls using (needed ; wheel) renaming (said to said-before)
open import CA35D.Triples

private variable
  j n : Nat

-- The verdict with these answers, and with a zero for each pair that is apart by position
said : Family (Block j) n → List (Question n) → Verdict n
said as qs = verdict (each tuples as) (known-with as qs)

number-of : Verdict n → Maybe Nat
number-of (number-is u)   = just u
number-of (uncovered _ _) = nothing
number-of (lacking _ _)   = nothing

private
  p₁ p₂ p₃ p₄ : Var 4
  p₄ = inl tt
  p₃ = inr (inl tt)
  p₂ = inr (inr (inl tt))
  p₁ = inr (inr (inr (inl tt)))

------------------------------------------------------------------------
-- 1. x is 0, y is 0, and x and y differ: each two share a tuple, and all three nothing. The fourth block shows all four tuples. CA34H's
-- test stops here, since no two are apart. The sum is 10 + 3 - 9.

private
  two-bits : Problem 2 → Block 2
  two-bits = block 2 ((tt , inr (inl tt)) , inl tt)

triangle : Family (Block 2) 4
triangle = (((tt , two-bits (inr (inl tt) is false ∷ [])) , two-bits (inl tt is false ∷ [])) , two-bits (inr (inl tt) ≢ inl tt ∷ [])) , two-bits []

counted : (by-table triangle ≡ 4) × ((number-of (said triangle (six-pairs ++ four-triples)) ≡ just 4) × (said-before triangle (six-pairs ++ four-triples) ≡ uncovered (four p₁ p₂ p₃ p₄) []))
counted = refl , refl , refl

-- The three may have been solved with their members in another order.
any-order : number-of (said triangle (six-pairs ++ (triple p₃ p₁ p₂ ∷ triple p₄ p₂ p₁ ∷ triple p₁ p₃ p₄ ∷ triple p₂ p₄ p₃ ∷ []))) ≡ just 4
any-order = refl

------------------------------------------------------------------------
-- 2. With the pairs only, the three triples with the fourth block are known: a block shares all that it has with one that shows
-- everything. The triple that shares nothing isn't known, and that is no evidence.

unknown-is-no-evidence : said triangle six-pairs ≡ lacking (triple p₁ p₂ p₃) []
unknown-is-no-evidence = refl

one-solve-more : number-of (said triangle (six-pairs ++ (triple p₁ p₂ p₃ ∷ []))) ≡ just 4
one-solve-more = refl

then-the-limits-stay : (closed-by (said triangle six-pairs) (from-to 3 7) ≡ from-to 3 7) × (closed-by (said triangle (six-pairs ++ four-triples)) (from-to 3 7) ≡ from-to 4 4)
then-the-limits-stay = refl , refl

------------------------------------------------------------------------
-- 3. The same block four times: the formula says 2 · 4 + 2 · 4 - 2 · 6, and that is 4 and not 2.

four-times : Family (Block 2) 4
four-times = (((tt , b) , b) , b) , b
  where
  b = two-bits (inl tt is false ∷ [])

the-same : (said four-times (six-pairs ++ four-triples) ≡ uncovered (four p₁ p₂ p₃ p₄) []) × ((by-table four-times ≡ 2) × (unchecked four-times ≡ 4))
the-same = refl , refl , refl

------------------------------------------------------------------------
-- 4. x is 0, x and y agree, y and z agree, z is 1. Each three share one tuple, and all four nothing. So the formula would be right, but
-- pairs and triples don't show it.

private
  x y z : Var 3
  z = inl tt
  y = inr (inl tt)
  x = inr (inr (inl tt))

  three-bits : Problem 3 → Block 3
  three-bits = block 3 (((tt , x) , y) , z)

in-a-row : Family (Block 3) 4
in-a-row = (((tt , three-bits (x is false ∷ [])) , three-bits (x ≐ y ∷ [])) , three-bits (y ≐ z ∷ [])) , three-bits (z is true ∷ [])

not-shown : (said in-a-row (six-pairs ++ four-triples) ≡ uncovered (four p₁ p₂ p₃ p₄) []) × ((by-table in-a-row ≡ 8) × (unchecked in-a-row ≡ 8))
not-shown = refl , refl , refl

-- They are only named once all four triples are answered.
named-late : said in-a-row (six-pairs ++ (triple p₁ p₂ p₃ ∷ triple p₁ p₂ p₄ ∷ triple p₁ p₃ p₄ ∷ [])) ≡ lacking (triple p₂ p₃ p₄) []
named-late = refl

------------------------------------------------------------------------
-- 5. Where CA34H has a number, it is the same one: its wheel.

as-before : number-of (said wheel (needed wheel)) ≡ just 62
as-before = refl
