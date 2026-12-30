{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA35R: the certificate says that all four blocks share nothing. The number still needs the four triples, and here
-- only the pairs are solved.
-- expect: UnequalTerms
-- because: != number-is 8 of type
module CA35R.NoTriple where

open import Kics.Base
open import CA35D.Controls using (in-a-row)
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA35R.Controls using (said ; the-walk)
open import CA35R.Quadruples using (number-is)

neighbour : said in-a-row the-walk (six-pairs ++ four-triples) ≡ number-is 8
neighbour = refl

refused : said in-a-row the-walk six-pairs ≡ number-is 8
refused = refl
