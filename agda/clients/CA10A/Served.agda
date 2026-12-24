{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA10A, the program: the client of CA10A.Consumer with its providers. A request
-- is a route and one of CA8's requests, `u <n> <fuel>` or `z <fuel>`:
--
--   s  the search, placed in the reference        r  the reference, placed in the search
--   b  the search, placed in the reversed list    f  the search, placed in one with more fuel
--   e  the empty cut, placed in the reference     x  the swapped certificate of the pair of zeros, in the reference
--
-- The answer is the first outcome and then the place of each of its answers.
module CA10A.Served where

open import Kics.Base
open import Kics.Runtime using (outcome; exhausted; cut)
open import Search.Programs using (Query; up-to; two-zeros; type; result)
open import Search.Sources using (source-of)
open import Asking using (request; showOutcome; _&_)
open import CA10A.Answers using (Answers)
open import CA10A.Consumer renaming (result to returned)
open import CA10A.FromSearch using (searched)
open import CA10A.FromSource using (reference; backwards)
open import CA10A.Controls using (empty-cut; swapped)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String

Offer : Query → Set
Offer q = Provided {type q} (source-of q)

by-search : (q : Query) → Nat → Offer q
by-search q fuel = provided _ (searched q fuel)

by-reference by-reversal by-nothing : (q : Query) → Offer q
by-reference q = provided _ (reference (source-of q))
by-reversal  q = provided _ (backwards (source-of q))
by-nothing   q = provided _ (empty-cut (source-of q))

pick : Char → (q : Query) → Nat → Maybe (Offer q × Offer q)
pick 's' q         fuel = just (by-search q fuel , by-reference q)
pick 'r' q         fuel = just (by-reference q , by-search q fuel)
pick 'b' q         fuel = just (by-search q fuel , by-reversal q)
pick 'f' q         fuel = just (by-search q fuel , by-search q (fuel + 3))
pick 'e' q         fuel = just (by-nothing q , by-reference q)
pick 'x' two-zeros fuel = just (provided _ swapped , by-reference two-zeros)
pick _   _         _    = nothing

showPlaces : Maybe (List Nat) → String
showPlaces nothing         = "no places: the second is cut\n"
showPlaces (just [])       = "at\n"
showPlaces (just (n ∷ ns)) = "at " & primShowNat n & rest ns
  where
  rest : List Nat → String
  rest []       = "\n"
  rest (n ∷ ns) = " " & primShowNat n & rest ns

serve : (q : Query) → Maybe (Offer q × Offer q) → String
serve q nothing        = "not a request\n"
serve q (just (a , b)) = showOutcome (type q) (returned a) & showPlaces (places a b)

program : String → String
program input = go (primStringToList input)
  where
  go : List Char → String
  go (route ∷ ' ' ∷ cs) with request cs
  ... | just (q , fuel) = serve q (pick route q fuel)
  ... | nothing         = "not a request\n"
  go _ = "not a request\n"
