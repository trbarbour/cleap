{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34R, closed cases with numbers written by hand: two families with the same ten numbers that the tests must not tell apart,
-- an interval that loses a number inside but no end, a 0 that is ruled out where it was already, and sets that aren't closed.
module CA34R.Controls where

open import Kics.Base
open import CA13H.Language using (_is_)
open import CA27F.Union using (Block ; block)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (from-to)
open import CA31D.Controls using (even-sum ; odd-sum)
open import CA33E.Controls using (with-two-more)
open import CA33E.Interval
open import CA33E.Tight using (Regions ; counted)
open import CA34E.Right using (numbers-of)
open import CA34F.Filter using (candidates)
open import CA34R.Zero

------------------------------------------------------------------------
-- 1. CA31D's even and odd sums: all four share nothing in one family and a tuple in the other. Nothing is taken out.

parity : (left-over (numbers-of even-sum) ≡ 0 ∷ 1 ∷ []) × (left-over (numbers-of odd-sum) ≡ 0 ∷ 1 ∷ [])
parity = refl , refl

-- With two more bits the interval goes from 0 to 4. The products take out 1, and both ends stay.
inside : (four-limits with-two-more ≡ from-to 0 4) × (left-over with-two-more ≡ 0 ∷ 2 ∷ 3 ∷ 4 ∷ [])
inside = refl , refl

------------------------------------------------------------------------
-- 2. The test for 0 isn't empty. One block of one bit says that it is 1, and three say nothing: the first has one tuple, and the other
-- three share two. So 0 is ruled out, but the interval had only 1.

private
  is-one says-nothing : Block 1
  is-one       = block 1 (tt , inl tt) (inl tt is true ∷ [])
  says-nothing = block 1 (tt , inl tt) []

one-in-two : Family (Block 1) 4
one-in-two = (((tt , is-one) , says-nothing) , says-nothing) , says-nothing

already-out : (zero-open? (numbers-of one-in-two) ≡ false) × ((four-limits (numbers-of one-in-two) ≡ from-to 1 1) × (left-over (numbers-of one-in-two) ≡ 1 ∷ []))
already-out = refl , refl , refl

------------------------------------------------------------------------
-- 3. Sets that aren't closed. The interval is 0 to 1, and the test takes 0 out. A client would save its question and say 1. That is
-- wrong for the first of two families with these numbers: nothing is in all four.

none-shared one-shared : Regions
none-shared = record { w = 1 ; x = 1 ; y = 1 ; z = 1 ; wx = 0 ; wy = 0 ; wz = 0 ; xy = 0 ; xz = 0 ; yz = 0 ; wxy = 1 ; wxz = 1 ; wyz = 1 ; xyz = 2 ; all = 0 }
one-shared  = record { w = 0 ; x = 0 ; y = 0 ; z = 0 ; wx = 1 ; wy = 1 ; wz = 1 ; xy = 1 ; xz = 1 ; yz = 1 ; wxy = 0 ; wxz = 0 ; wyz = 0 ; xyz = 1 ; all = 1 }

wrongly-out : (counted none-shared ≡ counted one-shared)
            × ((four-limits (counted none-shared) ≡ from-to 0 1) × ((candidates (counted none-shared) ≡ 0 ∷ 1 ∷ []) × (left-over (counted none-shared) ≡ 1 ∷ [])))
wrongly-out = refl , refl , refl , refl

-- With one more tuple for each of the last three members alone, 0 stays.
one-more : left-over (counted (record none-shared { x = 2 ; y = 2 ; z = 2 })) ≡ 0 ∷ 1 ∷ []
one-more = refl
