{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38O, small cases for the check, on character codes: 101 is an e, 32 a blank, 48 to 57 are the digits, and 120
-- is an x. All expected results are written by hand. CA38O.Lines has the whole client on text. No other module of the
-- step imports this one.
module CA38O.Controls where

open import Kics.Base
open import CA21D.Reading using (number ; read)
import CA21D.Reading as Reading
open import CA38O.Check
open import CA38O.Means using (all-made)
open import CA38O.Right using (value ; numerals ; plainly)

-- e 12 007
line : List Nat
line = 101 ∷ 32 ∷ 49 ∷ 50 ∷ 32 ∷ 48 ∷ 48 ∷ 55 ∷ []
its-numerals : numerals line ≡ (49 ∷ 50 ∷ []) ∷ (48 ∷ 48 ∷ 55 ∷ []) ∷ []
its-numerals = refl

-- Eight characters, and 12 has two digits. The zeros of 007 are none.
eight-and-two : (check 8 2 line ≡ fine) × ((check 7 2 line ≡ too-long) × (check 8 1 line ≡ too-many-digits))
eight-and-two = refl , (refl , refl)
plain-too : (plainly 8 2 line ≡ fine) × ((plainly 7 2 line ≡ too-long) × (plainly 8 1 line ≡ too-many-digits))
plain-too = refl , (refl , refl)
-- CA21D's reader with a limit of two counts the zeros, and the value doesn't.
value-of-it : (read 2 (48 ∷ 48 ∷ 55 ∷ []) ≡ Reading.too-long) × (value (48 ∷ 48 ∷ 55 ∷ []) ≡ number 7)
value-of-it = refl , refl
-- The numbers that are made: 1 and 12, and 0, 0 and 7
numbers-made : all-made line ≡ 1 ∷ 12 ∷ 0 ∷ 0 ∷ 7 ∷ []
numbers-made = refl

-- No digit at all is allowed for 0.
no-digits : (check 9 0 (101 ∷ 32 ∷ 48 ∷ 48 ∷ []) ≡ fine) × (check 9 0 (101 ∷ 32 ∷ 48 ∷ 49 ∷ []) ≡ too-many-digits)
no-digits = refl , refl

-- e 12x: a wrong numeral comes before one that is too large, also if it stands behind it.
wrong-first : (check 9 1 (101 ∷ 32 ∷ 49 ∷ 50 ∷ 120 ∷ []) ≡ malformed) × ((check 9 1 (101 ∷ 32 ∷ 49 ∷ 50 ∷ 32 ∷ 120 ∷ []) ≡ malformed) × (check 9 9 (101 ∷ 32 ∷ 49 ∷ 50 ∷ 32 ∷ []) ≡ malformed))
wrong-first = refl , (refl , refl)
-- But not before the length
length-first : check 4 9 (101 ∷ 32 ∷ 120 ∷ 32 ∷ 49 ∷ []) ≡ too-long
length-first = refl

-- A word alone, and nothing
no-numerals : (check 1 0 (101 ∷ []) ≡ fine) × ((check 0 0 [] ≡ fine) × (check 0 0 (101 ∷ []) ≡ too-long))
no-numerals = refl , (refl , refl)
