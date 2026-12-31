{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37I, one landed client (CA35I.Program) through three releases. The adapter is made of
-- policies for CA36I.Program, and of one step for texts on the way back:
--
--   1  the landed client as it is. Its texts have no envelope;
--   2  the same rows, with an envelope. It answers for the texts of release 1;
--   3  new searches write z first. It goes on in the layout that a text names.
--
-- The releases `2-strict` and `3-strict` refuse other layouts, and the last one also refuses texts
-- without an envelope. `back` gives each text to release 1, if that is right, and `strip` always.
-- The first letter of the input says which of them it is. A process has one.
module CA37I.Adapter where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Asking using (_&_)
open import CA22B.Text using (Symbol)
import CA35I.Program as Release-1
open import CA36I.Layouts using (Layout; sum-first; z-first; bare; _in-notation_)
open import CA36I.Envelope
open import CA36I.Program using (each-of; bundle-app; why-unopened)
open import CA37I.Handing
open import Saved.Driver using (whole-form; each-line; Words; symbols; letters)

old new : Layout
old = sum-first in-notation bare
new = z-first in-notation bare

release-2 release-3 strict-2 strict-3 : Policy
release-2 = record { now = old ; if-other = keep-theirs  ; if-untagged = taken-as old }
release-3 = record { now = new ; if-other = keep-theirs  ; if-untagged = taken-as old }
strict-2  = record { now = old ; if-other = refuse-other ; if-untagged = taken-as old }
strict-3  = record { now = new ; if-other = refuse-other ; if-untagged = refuse-untagged }

------------------------------------------------------------------------
-- Texts on the way back, one on each line

for-each-text : (List Symbol → String) → String → String
for-each-text f input = each-line line [] (primStringToList input)
  where
  only : Maybe (List Symbol) → String
  only (just t) = f t
  only nothing  = "malformed\n"
  line : Words → String
  line (w ∷ []) = only (symbols w)
  line _        = "not a text\n"

as-text : List Symbol → String
as-text t = primStringFromList (letters t) & "\n"

told : Handed → String
told (handed t) = as-text t
told (held why) = why-unopened why

back : String → String
back = for-each-text λ t → told (hand-over old t)

------------------------------------------------------------------------

chosen : Char → String → String
chosen '1' = Release-1.program
chosen '2' = each-of whole-form (bundle-app release-2)
chosen '3' = each-of whole-form (bundle-app release-3)
chosen 's' = each-of whole-form (bundle-app strict-2)
chosen 't' = each-of whole-form (bundle-app strict-3)
chosen 'b' = back
chosen 'u' = for-each-text λ t → as-text (strip t)
chosen _   = λ _ → "no such release\n"

releases : String → String
releases input = by (primStringToList input)
  where
  by : List Char → String
  by (c ∷ '\n' ∷ rest) = chosen c (primStringFromList rest)
  by _                 = "no release is named\n"
