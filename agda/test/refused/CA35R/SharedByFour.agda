{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA35R: x is 0, x and y agree, y and z agree, z is 0. All pairs and triples have the numbers of the neighbour,
-- where z is 1. But 000 is in all four blocks, and the neighbour's certificate gives no number here.
-- expect: UnequalTerms
-- because: != number-is 8 of type
module CA35R.SharedByFour where

open import Kics.Base
open import CA35D.Controls using (in-a-row)
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA35R.Controls using (said ; the-walk ; in-a-ring)
open import CA35R.Quadruples using (number-is)

neighbour : said in-a-row the-walk (six-pairs ++ four-triples) ≡ number-is 8
neighbour = refl

refused : said in-a-ring the-walk (six-pairs ++ four-triples) ≡ number-is 8
refused = refl
