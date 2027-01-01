{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38J, the reader as a program. The first line says what follows:
--
--   r code      a transcript, in the layout with this code. What was read is written in another
--               form, with the sum first in any layout, and then what is left
--   c code      the same, and only the number of lines is written
--   e code      lines, each read for itself
--   s from n    tests the facts about strings of CA38J.Printed for n numbers
--
-- Input that begins with l or o is for CA37T.Desk.either.
module CA38J.Desk where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Nat using (_==_)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primShowNat)
open import Asking using (_&_)
open import CA10F.Program using (showStatus)
open import CA22M.Client using (Shown; answered; there; missing; no-such-number)
open import CA22M.Program using (words)
open import CA36I.Envelope using (layout-code; layouts)
open import CA36I.Layouts using (Layout; Row; row-as) renaming (letters to sign-letters)
open import CA37T.Desk as Before using ()
open import CA38J.Lines
open import Saved.Driver using (naturals; none; each-line) renaming (letters to text-letters)

layout-with : Nat → List Layout → Maybe Layout
layout-with n []       = nothing
layout-with n (l ∷ ls) = by (layout-code l == n)
  where
  by : Bool → Maybe Layout
  by true  = just l
  by false = layout-with n ls

told : Said → String
told (line (answered vs n w)) = "page " & primShowNat n & " " & showStatus w & rows vs
  where
  rows : List Row → String
  rows []             = "\n"
  rows ((a , c) ∷ vs) = " " & primShowNat a & "+" & primShowNat c & rows vs
told (line there)          = "reached\n"
told (line (missing n))    = "short of " & primShowNat n & "\n"
told (line no-such-number) = "none\n"
told (text t)              = "text " & primStringFromList (text-letters t) & "\n"
told (remark r)            = "remark " & primStringFromList (words-of r) & "\n"

all-told : Found → String
all-told (found [] (unfinished rest)) = "unfinished [" & primStringFromList rest & "]\n"
all-told (found [] (malformed w))     = "malformed [" & primStringFromList w & "]\n"
all-told (found (s ∷ ss) a)           = told s & all-told (found ss a)

counted : Nat → Found → String
counted n (found [] (unfinished _)) = primShowNat n & "\n"
counted n (found [] (malformed _))  = primShowNat n & ", and then a malformed line\n"
counted n (found (_ ∷ ss) a)        = counted (suc n) (found ss a)

each-told : Layout → List (List Char) → String
each-told l []       = ""
each-told l (w ∷ ws) = by (read-line l w) & each-told l ws
  where
  by : Maybe Said → String
  by (just s) = told s
  by nothing  = "malformed\n"

-- A number, a space after a row of it, and both after each other
strings-hold : Nat → Bool
strings-hold n = same-chars (primStringToList (primShowNat n)) (decimal n)
               && (same-chars (primStringToList (primStringFromList row)) row
               && same-chars (primStringToList (primShowNat n & primStringFromList row)) (decimal n ++ row))
  where row = sign-letters (row-as (Layouts.sum-first Layouts.in-notation Layouts.named) (n , n))
          where import CA36I.Layouts as Layouts

tested : Nat → Nat → String
tested n zero    = "all hold\n"
tested n (suc k) = by (strings-hold n)
  where
  by : Bool → String
  by true  = tested (suc n) k
  by false = "not for " & primShowNat n & "\n"

either : String → String
either input = by (in-lines (primStringToList input))
  where
  with-layout : Maybe Layout → (Layout → String) → String
  with-layout (just l) f = f l
  with-layout nothing  f = "no such layout\n"
  coded : Maybe (List Nat × _) → (Layout → String) → String
  coded (just (n ∷ [] , [])) f = with-layout (layout-with n layouts) f
  coded _                    f = none
  range : Maybe (List Nat × _) → String
  range (just (n ∷ k ∷ [] , [])) = tested n k
  range _                        = none
  by : Lines → String
  by (('r' ∷ ' ' ∷ w) ∷ ws , rest) = coded (naturals 1 (words w)) (λ l → all-told (read-lines l ws rest))
  by (('c' ∷ ' ' ∷ w) ∷ ws , rest) = coded (naturals 1 (words w)) (λ l → counted 0 (read-lines l ws rest))
  by (('e' ∷ ' ' ∷ w) ∷ ws , rest) = coded (naturals 1 (words w)) (λ l → each-told l ws)
  by (('s' ∷ ' ' ∷ w) ∷ _  , _)    = range (naturals 2 (words w))
  by _                             = Before.either input
