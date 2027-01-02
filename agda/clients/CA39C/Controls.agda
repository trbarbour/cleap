{-# OPTIONS --safe --cubical-compatible #-}

module CA39C.Controls where

open import Kics.Base
open import CA31A.Stock using (yes; no)
open import CA34A.Asked using (x-is; y-below-x; Said)
open import CA35B.Language using (Request; x-differs; not-both; meant)
open import CA37A.Select using (guard; no-route)
open import CA37Q.Wide using (wide)
open import CA38B.Fast using (Two; two; quick-two)
open import CA39C.Order using (routes)

-- The review's three points. Written guards take priority even
-- though the longer draw could leave zero instead.
review reverse-order needs-two : Request
review = not-both 2 1 ∷ not-both 2 0 ∷ x-differs 0 ∷ []
reverse-order = not-both 2 0 ∷ not-both 2 1 ∷ x-differs 0 ∷ []
needs-two = not-both 1 1 ∷ review

zero-last one-last : Said
zero-last = (x-is 1 , yes) ∷ (y-below-x 1 , no) ∷ []
one-last = (x-is 1 , yes) ∷ (y-below-x 1 , yes) ∷ []

written : wide review 2 ≡ guard 2 1 one-last
written = refl

reversed : wide reverse-order 2 ≡ guard 2 0 zero-last
reversed = refl

unavailable : wide needs-two 2 ≡ no-route
unavailable = refl

preferred other : Two
preferred = two 1 1 2 0 zero-last
other = two 1 1 2 1 one-last

all-tied : routes (meant needs-two) 2 ≡ preferred ∷ other ∷ []
all-tied = refl

selected : quick-two (meant needs-two) 2 ≡ just preferred
selected = refl
