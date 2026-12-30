{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34T, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't
-- import it. A line is as in CA33T.Program, whose requests are all answered here too. New are, with KS keys, NS row numbers, R a
-- request, T a text, and `s d w u` as there:
--   w s d w u KS NS R      one text for the rows with these numbers, each place once
--   v k R T                another process: for each number its status and k answers from its place on, a dash for a miss, a question
--                          mark for a place that isn't there, and a semicolon behind each; or what is wrong with T
--   x k R T                the same for the first number alone
module CA34T.Program where

open import Kics.Base
open import Kics.Runtime using (Decisions)
open import CA12D.Program using (lines)
open import CA22B.Text using (Symbol)
open import CA31I.Place using (slip)
open import CA32I.Codec using (_then_ ; listed ; name) renaming (number to a-number)
open import CA32I.Program using (parts ; texts ; number)
open import CA32I.Saved using (Code ; Here ; Saved ; saved) renaming (decode to decode-one)
open import CA32T.Program using (all-in ; requested ; answers) renaming (written to symbols)
import CA33I.Program as Several
open import CA33T.Many using (rule)
open import CA33T.Program using () renaming (line to earlier-line)
open import CA34T.Once
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

Shown : Set
Shown = List (Maybe String)

each : Shown → String
each []             = "\n"
each (nothing ∷ xs) = "-;" & each xs
each (just t ∷ xs)  = t & each xs

all-numbers first-number : Shown → Shown
all-numbers xs       = xs
first-number []      = []
first-number (x ∷ _) = x ∷ []

told : (Shown → Shown) → Refusal ⊎ Shown → String
told wanted (inl (unfit r))    = Several.unfit r & "\n"
told wanted (inl (dangling i)) = "no place " & (primShowNat i & "\n")
told wanted (inr xs)           = each (wanted xs)

module _ (c : Code) (f : Nat) (δ : Decisions) (k : Nat) where

  -- What is printed for a place. It is made once for all numbers that refer to it.
  from-place : Maybe (Here c f δ) → String
  from-place nothing  = "?;"
  from-place (just s) = answers c f δ k s ";"

line : List Char → String
line cs = by (parts cs)
  where
  said : Maybe String → String
  said nothing  = "not a request\n"
  said (just s) = s
  reading : (Shown → Shown) → List Symbol → List Symbol → List Symbol → Maybe String
  reading wanted k r t = number k then λ k → decode-one r then λ (saved _ c (slip f δ _ _)) → just (told wanted (seen c f δ (from-place c f δ k) t))
  answer : List Char → Maybe (List (List Symbol)) → String
  answer ('w' ∷ []) (just (s ∷ d ∷ w ∷ u ∷ ws ∷ ks ∷ r ∷ [])) = said (number s then λ s → number d then λ d → number w then λ w → number u then λ u →
    all-in (listed name) ws then λ ws → all-in (listed a-number) ks then λ ks → decode-one r then λ (saved _ c (slip f δ _ _)) →
    just (symbols (write-once c f δ (fst (requested ws)) (snd (requested ws)) (rule d w u s) ks) & "\n"))
  answer ('v' ∷ []) (just (k ∷ r ∷ t ∷ []))                   = said (reading all-numbers k r t)
  answer ('x' ∷ []) (just (k ∷ r ∷ t ∷ []))                   = said (reading first-number k r t)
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
