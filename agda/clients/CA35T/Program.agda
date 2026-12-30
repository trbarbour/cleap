{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35T, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't
-- import it. A line is as in CA35N.Program, whose requests are all answered here too, CA34T's `v k R T` among them. New are, with T a text:
--   c T                    T in the one form
--   h k R T                as `v`, but by the strict reader. "other form" if T is read and doesn't have the one form
module CA35T.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA22B.Text using (Symbol)
open import CA31I.Place using (slip)
open import CA32I.Codec using (_then_)
open import CA32I.Program using (parts ; texts ; number)
open import CA32I.Saved using (saved) renaming (decode to decode-one)
open import CA32T.Program using () renaming (written to symbols)
open import CA34T.Program using (Shown ; all-numbers ; told ; from-place)
open import CA35N.Program using () renaming (line to earlier-line)
open import CA35T.Canonical
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

judged : Fault ⊎ Shown → String
judged (inl (refused r)) = told all-numbers (inl r)
judged (inl other-form)  = "other form\n"
judged (inr xs)          = told all-numbers (inr xs)

line : List Char → String
line cs = by (parts cs)
  where
  said : Maybe String → String
  said nothing  = "not a request\n"
  said (just s) = s
  answer : List Char → Maybe (List (List Symbol)) → String
  answer ('c' ∷ []) (just (t ∷ []))         = symbols (normalised t) & "\n"
  answer ('h' ∷ []) (just (k ∷ r ∷ t ∷ [])) = said (number k then λ k → decode-one r then λ (saved _ c (slip f δ _ _)) → just (judged (strictly c f δ (from-place c f δ k) t)))
  answer _          _                       = earlier-line cs
  by : List (List Char) → String
  by []       = earlier-line cs
  by (e ∷ ws) = answer e (texts ws)

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
