{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34F, closed cases with numbers written by hand: four blocks with which all six inequalities are equations,
-- a number that is refused, sets that aren't closed and break the inequality, and what 0 needs.
module CA34F.Controls where

open import Kics.Base
open import Agda.Builtin.Nat using (_*_)
open import CA13H.Language using (Val ; Var ; Problem ; _is_)
open import CA27F.Union using (Block ; block ; tuples)
open import CA30R.Ledger using (from-to)
open import CA33E.Controls using (with-two-more ; each-three)
open import CA33E.Interval
open import CA33E.Tight using (Regions ; counted)
open import CA34F.Filter
open import CA34F.Right
open import CA34F.Third

------------------------------------------------------------------------
-- 1. Each of four blocks says that one bit is 1. With a fifth bit that nobody speaks of, each two share 8 tuples,
-- each three 4, and all four 2. 4 times 4 is 8 times 2, for each pair.

private
  five : Problem 5 → Block 5
  five = block 5 (((((tt , inr (inr (inr (inr (inl tt))))) , inr (inr (inr (inl tt)))) , inr (inr (inl tt))) , inr (inl tt)) , inl tt)

  says : Var 5 → Block 5
  says x = five (x is true ∷ [])

one-bit-each : Proper
one-bit-each = OfBlocks.numbers (says (inl tt)) (says (inr (inl tt))) (says (inr (inr (inl tt)))) (says (inr (inr (inr (inl tt)))))

tight : (one-bit-each ≡ proper 16 16 16 16 8 8 8 8 8 8 4 4 4 4) × ((4 * 4 ≡ 8 * 2) × ((allows one-bit-each 2 ≡ true) × (allows one-bit-each 1 ≡ false)))
tight = refl , refl , refl , refl

-- 1 is taken out of the interval. Both ends stay: 0, and the triple.
removed : (four-limits one-bit-each ≡ from-to 0 4) × (candidates one-bit-each ≡ 0 ∷ 2 ∷ 3 ∷ 4 ∷ [])
removed = refl , refl

-- CA33E's even sums with two more bits have the same ten numbers, and all four share nothing. So 0 has to stay.
same-numbers : one-bit-each ≡ with-two-more
same-numbers = refl

------------------------------------------------------------------------
-- 2. Sets that aren't closed. A pair with 3 tuples has two triples with 2, and all four share 1. That is 4 and
-- not at most 3. The numbers are those of four sets, and the tests would refuse the right one.

open-pair : Regions
open-pair = record { w = 0 ; x = 0 ; y = 0 ; z = 0 ; wx = 0 ; wy = 0 ; wz = 0 ; xy = 0 ; xz = 0 ; yz = 0 ; wxy = 1 ; wxz = 1 ; wyz = 0 ; xyz = 0 ; all = 1 }

wrongly-refused : (counted open-pair ≡ proper 3 3 2 2 3 2 2 2 2 1 2 2 1 1) × ((four-limits (counted open-pair) ≡ from-to 1 1) × (allows (counted open-pair) 1 ≡ false))
wrongly-refused = refl , refl , refl

-- The smallest such pair: 00, 01 and 10. The sum of the three is 11.
Three : Val 2 → Set
Three ((_ , true)  , true) = ⊥
Three _                    = ⊤

not-closed : Closed 2 Three → ⊥
not-closed c = c ((tt , false) , true) ((tt , false) , false) ((tt , true) , false) tt tt tt

-- With the fourth tuple in the pair it is an equation: 2 times 2 is 4 times 1.
closed-pair : Regions
closed-pair = record { w = 0 ; x = 0 ; y = 0 ; z = 0 ; wx = 1 ; wy = 0 ; wz = 0 ; xy = 0 ; xz = 0 ; yz = 0 ; wxy = 1 ; wxz = 1 ; wyz = 0 ; xyz = 0 ; all = 1 }

then-allowed : (Proper.wx (counted closed-pair) ≡ 4) × (allows (counted closed-pair) 1 ≡ true)
then-allowed = refl , refl

------------------------------------------------------------------------
-- 3. For 0 the inequality is false: with nothing in common, 1 times 1 isn't at most 2 times 0. Even so 0 passes.

none-shared : (four-limits (counted each-three) ≡ from-to 0 0) × ((pass 0 (tests (counted each-three)) ≡ false) × (candidates (counted each-three) ≡ 0 ∷ []))
none-shared = refl , refl , refl
