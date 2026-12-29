{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33T, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't
-- import it. A line is as in CA33I.Program, whose requests are all answered here too. New are, with KS keys, NS row numbers and
-- R a request, `s` the size of a chunk less one, `d` how many levels may be kept, `w` how many earlier chunks count, and `u` how
-- many of their numbers a half needs:
--   t s d w u KS NS R      one text for the rows with these numbers
--   l s d w u KS NS R      for each number which place of that text is its own, counted from 0, or a dash
module CA33T.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA22B.Text using (Symbol)
open import CA31I.Place using (slip)
open import CA32I.Codec using (_then_ ; listed ; name) renaming (number to a-number)
open import CA32I.Program using (parts ; texts ; number)
open import CA32I.Saved
open import CA32T.Program using (all-in ; Request ; requested) renaming (written to symbols)
open import CA33I.Program using () renaming (line to earlier-line)
open import CA33T.Many
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

line : List Char → String
line cs = by (parts cs)
  where
  Rows : Set
  Rows = Rule × Request × List Nat
  read-rows : List Symbol → List Symbol → List Symbol → List Symbol → List Symbol → List Symbol → Maybe Rows
  read-rows s d w u ws ks = number s then λ s → number d then λ d → number w then λ w → number u then λ u → all-in (listed name) ws then λ ws → all-in (listed a-number) ks then λ ks →
    just (rule d w u s , requested ws , ks)
  result : Rows → Saved → Written
  result (r , (m , ws) , ks) (saved _ c (slip f δ _ _)) = write-rows c f δ m ws r ks
  places-text : List (Maybe Nat) → String
  places-text []             = "\n"
  places-text (nothing ∷ is) = "- " & places-text is
  places-text (just i ∷ is)  = primShowNat i & " " & places-text is
  said : Maybe String → String
  said nothing  = "not a request\n"
  said (just s) = s
  answer : List Char → Maybe (List (List Symbol)) → String
  answer ('t' ∷ []) (just (s ∷ d ∷ w ∷ u ∷ ws ∷ ks ∷ r ∷ [])) = said (read-rows s d w u ws ks then λ x → decode r then λ r → just (symbols (text (result x r)) & "\n"))
  answer ('l' ∷ []) (just (s ∷ d ∷ w ∷ u ∷ ws ∷ ks ∷ r ∷ [])) = said (read-rows s d w u ws ks then λ x → decode r then λ r → just (places-text (places (result x r))))
  answer _          _                                         = earlier-line cs
  by : List (List Char) → String
  by []       = earlier-line cs
  by (e ∷ ws) = answer e (texts ws)

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
