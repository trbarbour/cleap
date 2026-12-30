{-# OPTIONS --safe --cubical-compatible #-}

-- Must be refused. Step CA35R: the certificate says that all four blocks share nothing. The number still needs the four triples, and here
-- only the pairs are solved.
-- expect: UnequalTerms
-- because: nothing != just 8 of type Maybe Nat
module CA35R.NoTriple where

open import Kics.Base
open import CA35D.Controls using (in-a-row ; number-of)
open import CA32P.Escape using (six-pairs ; four-triples)
open import CA35R.Controls using (said ; the-walk)

neighbour : number-of (said in-a-row the-walk (six-pairs ++ four-triples)) ≡ just 8
neighbour = refl

refused : number-of (said in-a-row the-walk six-pairs) ≡ just 8
refused = refl
