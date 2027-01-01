{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37N, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't
-- import it. A line is as in CA36N.Program, whose requests are all answered here too: CA34T's reader `v k R T` and `x k R T`, and CA36N's strict one `H k R T`. New are:
--   qv k R T, qx k R T     as `v` and `x`, but each reference is followed in the tree
--   qH k R T               as `H`, with the tree
--   ar m r IS, qr m r IS   following references alone, along the list (ar) and in the tree (qr): r times, each time with m other places, which are numbers. The
--                          references IS are written as in a text. What is printed is the sum of all that was found, or the first reference to no place.
module CA37N.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA22B.Text using (Symbol)
open import CA31I.Place using (slip)
open import CA32I.Codec using (_then_ ; listed)
open import CA32I.Program using (parts ; texts ; number)
open import CA32I.Saved using (saved) renaming (decode to decode-one)
open import CA32T.Program using (all-in)
open import CA34T.Once using (Reference ; reference ; Refusal ; unfit ; dangling ; resolved)
open import CA34T.Program using (Shown ; all-numbers ; first-number ; told ; from-place)
open import CA35T.Program using (judged)
open import CA36N.OnePass using (indexed)
open import CA36N.Program using () renaming (line to earlier-line)
open import CA37N.Quick
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

module _ (follow : List Nat → List Reference → Refusal ⊎ List (Maybe Nat)) (m : Nat) (is : List Reference) where

  -- m numbers from n on
  from : Nat → Nat → List Nat
  from zero    n = []
  from (suc m) n = n ∷ from m (suc n)

  sum : List (Maybe Nat) → Nat → Nat
  sum []             s = s
  sum (nothing ∷ xs) s = sum xs s
  sum (just x ∷ xs)  s = x + sum xs s

  again : (times : Nat) → Nat ⊎ Nat
  again zero    = inr 0
  again (suc r) = by (follow (from m r) is) (again r)
    where
    by : Refusal ⊎ List (Maybe Nat) → Nat ⊎ Nat → Nat ⊎ Nat
    by (inl (dangling i)) (inl _) = inl i
    by (inl (dangling i)) (inr _) = inl i
    by (inl (unfit _))    x       = x
    by (inr xs)           (inl i) = inl i
    by (inr xs)           (inr s) = inr (sum xs s)

told-sum : Nat ⊎ Nat → String
told-sum (inl i) = "no place " & (primShowNat i & "\n")
told-sum (inr s) = primShowNat s & "\n"

line : List Char → String
line cs = by (parts cs)
  where
  said : Maybe String → String
  said nothing  = "not a request\n"
  said (just s) = s
  read : (Shown → Shown) → List Symbol → List Symbol → List Symbol → String
  read wanted k r t = said (number k then λ k → decode-one r then λ (saved _ c (slip f δ _ _)) → just (told wanted (seen-quickly c f δ (from-place c f δ k) t)))
  strict : List Symbol → List Symbol → List Symbol → String
  strict k r t = said (number k then λ k → decode-one r then λ (saved _ c (slip f δ _ _)) → just (judged (strictly-quickly c f δ (from-place c f δ k) indexed t)))
  alone : (List Nat → List Reference → Refusal ⊎ List (Maybe Nat)) → List Symbol → List Symbol → List Symbol → String
  alone follow m r is = said (number m then λ m → number r then λ r → all-in (listed reference) is then λ is → just (told-sum (again follow m is r)))
  answer : List Char → Maybe (List (List Symbol)) → String
  answer ('q' ∷ 'v' ∷ []) (just (k ∷ r ∷ t ∷ []))  = read all-numbers k r t
  answer ('q' ∷ 'x' ∷ []) (just (k ∷ r ∷ t ∷ []))  = read first-number k r t
  answer ('q' ∷ 'H' ∷ []) (just (k ∷ r ∷ t ∷ []))  = strict k r t
  answer ('q' ∷ 'r' ∷ []) (just (m ∷ r ∷ is ∷ [])) = alone resolved-quickly m r is
  answer ('a' ∷ 'r' ∷ []) (just (m ∷ r ∷ is ∷ [])) = alone resolved m r is
  answer _                _                        = earlier-line cs
  by : List (List Char) → String
  by []       = earlier-line cs
  by (e ∷ ws) = answer e (texts ws)

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
