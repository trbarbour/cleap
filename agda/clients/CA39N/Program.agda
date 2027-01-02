{-# OPTIONS --safe --cubical-compatible #-}

-- Private executable support. fH and st are the original CA38N requests.
module CA39N.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA22B.Text using (Symbol)
open import CA31I.Place using (slip)
open import CA32I.Codec using (_then_)
open import CA32I.Program using (number)
open import CA32I.Saved using (saved ; decode)
open import CA34T.Program using (from-place)
open import CA35T.Program using (judged)
open import CA36N.OnePass using (indexed)
open import CA38N.Quick using (strictly-faster)
open import CA38N.Stages using (the-text)
import CA38N.Program as Old
open import CA39N.Read
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

say : Maybe String → String
say nothing = "not a request\n"
say (just s) = s

answer : Bool → Maybe Request → String
answer _ nothing = "not a request\n"
answer false (just (k , r , t)) = say (number k then λ n → decode r then λ (saved _ c (slip f δ _ _)) →
  just (judged (strictly-faster c f δ (from-place c f δ n) indexed t)))
answer true (just (k , r , t)) = say (number k then λ n → decode r then λ (saved _ c (slip f δ _ _)) →
  just (primShowNat (the-text c f δ n t) & "\n"))

line : List Char → String
line ('n' ∷ 'H' ∷ ' ' ∷ cs) = answer false (parse cs)
line ('n' ∷ 't' ∷ ' ' ∷ cs) = answer true (parse cs)
line cs = Old.line cs

program : String → String
program input = go (lines (primStringToList input))
  where
  go : List (List Char) → String
  go [] = ""
  go (l ∷ ls) = line l & go ls
