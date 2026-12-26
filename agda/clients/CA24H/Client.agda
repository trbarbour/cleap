{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24H: the arithmetic and what it is compared with, for the first answer, all of
-- them, or the first and the last one. Every reply has the status of the whole search.
module CA24H.Client where

open import Kics.Base
open import Kics.Runtime using (Outcome; answers; status)
open import CA19H.Rule using (rule)
open import CA23M.Client using (Reply; reply; plain)
open import CA23N.Query using (tree-of; result)
open import CA24H.Even

data Demand : Set where
  first all two-ends : Demand

some : Demand → List (Nat × Nat) → List (Nat × Nat)
some first    []       = []
some first    (v ∷ vs) = v ∷ []
some all      vs       = vs
some two-ends vs       = outer vs

by-arithmetic : Demand → (t b c m : Nat) → Reply
by-arithmetic two-ends t b c m = reply (outer-pairs t b c m) (rule b c m)
by-arithmetic d        t b c m = reply (some d (listed (paid t b c m) t b c)) (rule b c m)

-- CA23M's lazy search, one answer after the other, on CA23N's generated tree
one-by-one : Demand → (t b c m : Nat) → Reply
one-by-one d t b c m = reply (some d (plain m [] (tree-of t b c))) (rule b c m)

-- The reference gives a record. This is opaque, so that Agda doesn't write the search once
-- for each part.
opaque
  read-from : Demand → Outcome (Nat × Nat) → Reply
  read-from d o = reply (some d (answers o)) (status o)

reference : Demand → (t b c m : Nat) → Reply
reference d t b c m = read-from d (result t b c m)
