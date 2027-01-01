{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38N, EXECUTABLE SUPPORT: the requests of agda/ca38n/run.py, one on a line. CA37N's letters are answered by CA37N's program, which reads with
-- CA34T's decoder: `qv` is the lenient reader and `qH` the strict one. New here, with r a request and t a shared text as they write them:
--   fv k r t     what `qv` says, with the faster decoder       fx k r t     the same, and of each answer only its first number
--   fH k r t     what `qH` says, with the faster decoder
--   st s k r t   a reader stopped after stage s, with k passes over what that stage made (`CA38N.Stages`): 0 the text, 1 read as numbers, 2 the value,
--                3 its numbers made again, 4 these written as a text, 5 compared, 6 CA34T's decoder alone, 7 and the header; and of the faster one
--                8 the spelling, 9 the header's numbers made again and compared, 10 the faster decoder alone
module CA38N.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA22B.Text using (Symbol)
open import CA31I.Place using (slip)
open import CA32I.Codec using (_then_)
open import CA32I.Program using (parts ; texts ; number)
open import CA32I.Saved using (saved) renaming (decode to decode-one)
open import CA37N.Program using () renaming (line to earlier-line)
open import CA34T.Program using (Shown ; all-numbers ; first-number ; told ; from-place)
open import CA35T.Program using (judged)
open import CA36N.OnePass using (indexed)
open import CA38N.Quick using (seen-faster ; strictly-faster)
open import CA38N.Stages
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

line : List Char → String
line cs = by (parts cs)
  where
  said : Maybe Nat → String
  said nothing  = "not a request\n"
  said (just n) = primShowNat n & "\n"
  else-not : Maybe String → String
  else-not nothing  = "not a request\n"
  else-not (just s) = s
  stage : Nat → Nat → List Symbol → List Symbol → Maybe Nat
  stage s k r t = decode-one r then λ (saved _ c (slip f δ _ _)) → at c f δ s
    where
    at : _ → _ → _ → Nat → Maybe Nat
    at c f δ 0 = just (the-text c f δ k t)
    at c f δ 1 = just (the-numbers c f δ k t)
    at c f δ 2 = just (the-value c f δ k t)
    at c f δ 3 = just (numbers-again c f δ k t)
    at c f δ 4 = just (written-again c f δ k t)
    at c f δ 5 = just (all-compared c f δ k t)
    at c f δ 6 = just (decoded-alone c f δ k t)
    at c f δ 7 = just (and-the-header c f δ k t)
    at c f δ 8 = just (spelling-seen c f δ k t)
    at c f δ 9 = just (header-tested c f δ k t)
    at c f δ 10 = just (faster-alone c f δ k t)
    at _ _ _ _ = nothing
  lenient : (Shown → Shown) → List Symbol → List Symbol → List Symbol → String
  lenient wanted k r t = else-not (number k then λ k → decode-one r then λ (saved _ c (slip f δ _ _)) → just (told wanted (seen-faster c f δ (from-place c f δ k) t)))
  strict : List Symbol → List Symbol → List Symbol → String
  strict k r t = else-not (number k then λ k → decode-one r then λ (saved _ c (slip f δ _ _)) → just (judged (strictly-faster c f δ (from-place c f δ k) indexed t)))
  answer : List Char → Maybe (List (List Symbol)) → String
  answer ('s' ∷ 't' ∷ []) (just (s ∷ k ∷ r ∷ t ∷ [])) = said (number s then λ s → number k then λ k → stage s k r t)
  answer ('f' ∷ 'v' ∷ []) (just (k ∷ r ∷ t ∷ []))     = lenient all-numbers k r t
  answer ('f' ∷ 'x' ∷ []) (just (k ∷ r ∷ t ∷ []))     = lenient first-number k r t
  answer ('f' ∷ 'H' ∷ []) (just (k ∷ r ∷ t ∷ []))     = strict k r t
  answer _                _                           = earlier-line cs
  by : List (List Char) → String
  by []       = earlier-line cs
  by (e ∷ ws) = answer e (texts ws)

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
