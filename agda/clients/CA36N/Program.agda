{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36N, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its input. The verified core doesn't
-- import it. A line is as in CA35T.Program, whose requests are all answered here too, CA35T's strict reader `h k R T` among them. New are:
--   H k R T, L k R T       as `h`, by one pass, where the places that were met are kept in the index (H) or in a list that is searched (L)
--   I T, S T               what the pass alone says of the text: in form, another form, or the first reference to no place
module CA36N.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA22B.Text using (Symbol)
open import CA31I.Place using (slip)
open import CA32I.Codec using (_then_)
open import CA32I.Program using (parts ; texts ; number)
open import CA32I.Saved using (saved) renaming (decode to decode-one)
import CA33I.Together as Several
open Several using (bundle)
open import CA34T.Once using (Shared ; decode)
open import CA34T.Program using (from-place)
open import CA35T.Program using (judged) renaming (line to earlier-line)
open import CA36N.OnePass
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

told-form : Form → String
told-form in-form     = "in form\n"
told-form another     = "another\n"
told-form (nowhere i) = "nowhere " & primShowNat i & "\n"

line : List Char → String
line cs = by (parts cs)
  where
  said : Maybe String → String
  said nothing  = "not a request\n"
  said (just s) = s
  pass : How → Maybe Shared → String
  pass how nothing                = "malformed\n"
  pass how (just (bundle _ zs , is)) = told-form (form-of how zs is)
  read : How → List Symbol → List Symbol → List Symbol → String
  read how k r t = said (number k then λ k → decode-one r then λ (saved _ c (slip f δ _ _)) → just (judged (strictly-once how c f δ (from-place c f δ k) t)))
  answer : List Char → Maybe (List (List Symbol)) → String
  answer ('I' ∷ []) (just (t ∷ []))         = pass indexed (decode t)
  answer ('S' ∷ []) (just (t ∷ []))         = pass scanned (decode t)
  answer ('H' ∷ []) (just (k ∷ r ∷ t ∷ [])) = read indexed k r t
  answer ('L' ∷ []) (just (k ∷ r ∷ t ∷ [])) = read scanned k r t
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
