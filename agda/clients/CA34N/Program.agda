{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA34N, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core
-- doesn't import it. A line is as in CA32I.Program and CA33I.Program: K is a number, R a request, T a text.
--   r K R T    CA32I's way back from the text of one place, and K answers      n K R T    the same with this step's
--   m K R T    CA33I's from the text of several places                         o K R T    the same with this step's
--   d T        only reads the text of one place                                e T        only reads that of several
--   s K R T    WRONG ON PURPOSE, for the times: as r and n, but nothing is compared
--   u G F      the former comparison alone, unit by unit                       b G F      `_==_` alone
module CA34N.Program where

open import Agda.Builtin.Nat using (_==_)
open import Kics.Base
open import CA12D.Program using (lines)
open import CA22B.Text using (Symbol)
open import CA31I.Place using (place ; slip)
open import CA32I.Codec using (_then_)
open import CA32I.Program using (parts ; texts ; number ; either)
import CA32I.Program as One
open import CA32I.Saved using (Saved ; saved ; decode ; meaning ; arrived)
import CA33I.Program as Several
import CA33I.Together as Together
open import CA34N.Before using (unit-by-unit)
open import CA34N.Restore using (restore ; opened)
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList)

no : String
no = "not a request\n"

said : Maybe String → String
said nothing  = no
said (just s) = s

yes : Bool → String
yes true  = "same\n"
yes false = "other\n"

was-read : {X : Set} → Maybe X → String
was-read nothing  = "malformed\n"
was-read (just _) = "read\n"

answer : Char → List (List Symbol) → Maybe String
answer 'n' (k ∷ r ∷ t ∷ []) = number k then λ k → decode r then λ (saved _ c (slip f δ _ _)) → just (either k c f δ (restore c f δ t))
answer 'o' (k ∷ r ∷ t ∷ []) = number k then λ k → decode r then λ (saved _ c (slip f δ _ _)) → just (Several.whole c f δ k (opened c f δ t))
answer 's' (k ∷ r ∷ t ∷ []) = number k then λ k → decode r then λ (saved _ c (slip f δ _ _)) → decode t then λ (saved _ _ (slip _ _ π bs)) →
  just (either k c f δ (arrived c f δ (just (place π bs))))
answer 'd' (t ∷ [])         = just (was-read (decode t))
answer 'e' (t ∷ [])         = just (was-read (Together.decode t))
answer 'u' (g ∷ f ∷ [])     = number g then λ g → number f then λ f → just (yes (unit-by-unit g f))
answer 'b' (g ∷ f ∷ [])     = number g then λ g → number f then λ f → just (yes (g == f))
answer _   _                = nothing

line : List Char → String
line []                 = ""
line cs@('r' ∷ ' ' ∷ _) = One.line cs
line cs@('m' ∷ ' ' ∷ _) = Several.line cs
line (e ∷ ' ' ∷ cs)     = said (texts (parts cs) then answer e)
line _                  = no

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go []       = ""
  go (l ∷ ls) = line l & go ls
