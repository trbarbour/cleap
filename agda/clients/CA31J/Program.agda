{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31J, EXECUTABLE SUPPORT: what the compiled comparison prints for each line of its
-- input. The verified core doesn't import it. There are two questions and a list of units. A ticket is made for the
-- first question without a unit, and the units are demanded from it with the code of the second one:
--   q    in one batch, with the short steps
--   c    in one batch, with CA30J's steps
--   e    one by one, each with the code
--   u    one by one with CA29J's continuation, without a ticket or a code
--   o    all in one demand
--   w    wrong on purpose: `u`, but the first question's reply goes on as the second question
-- For each demand: yes, no or the two bounds, and the units that are left. Then the last reply whole, as
-- CA30J's program prints it. The numbers: how many units there are, the units, how many numbers the first code
-- has, that code, and the second one.
module CA31J.Program where

open import Kics.Base
open import CA12D.Program using (lines)
open import CA23F.Program using (numbers ; one ; _>>=_)
open import CA14C.Project using (size)
open import CA29J.Ask
open import CA29J.Program using (verdict-shown)
open import CA30J.Exact using (sum)
open import CA30J.Program using (means ; parted ; reply-shown)
open import CA30J.Tied
open import CA31J.Batch
open import Asking using (_&_)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

open Desk means
open Batches means

printed : Question Nat → List (Reply Nat) → Reply Nat → String
printed q []       s = "| " & reply-shown q s
printed q (r ∷ rs) s = verdict-shown (says r) & " " & primShowNat (credit r) & " " & printed q rs s

served-shown : Maybe Served → String
served-shown nothing              = "another question\n"
served-shown (just (served rs T)) = printed (about T) rs (reply-of T)

untied : Question Nat → List Nat → Reply Nat → String
untied q []       r = "| " & reply-shown q r
untied q (k ∷ ks) r = go (onward q k r)
  where
  go : Reply Nat → String
  go r = verdict-shown (says r) & " " & primShowNat (credit r) & " " & untied q ks r

answer : Char → List Nat → Code → Code → Question Nat → Question Nat → String
answer 'q' ks c d q r = served-shown (issue c 0 >>= batch short d ks)
answer 'c' ks c d q r = served-shown (issue c 0 >>= batch more d ks)
answer 'e' ks c d q r = served-shown (issue c 0 >>= one-by-one d ks)
answer 'u' ks c d q r = untied r ks (demand r 0)
answer 'o' ks c d q r = served-shown (issue c 0 >>= batch short d (sum ks ∷ []))
answer 'w' ks c d q r = untied r ks (demand q 0)
answer _   ks c d q r = "not a request\n"

line : List Char → String
line []       = ""
line (e ∷ cs) = whole (numbers (suc (size cs)) cs >>= λ ns → one ns >>= λ (n , ns) → parted n ns >>= λ (ks , ns) → one ns >>= λ (n , ns) → parted n ns >>= λ (c , d) →
  means c >>= λ q → means d >>= λ r → just (answer e ks c d q r))
  where
  whole : Maybe String → String
  whole (just s) = s
  whole nothing  = "not a request\n"

program : String → String
program input = each (lines (primStringToList input))
  where
  each : List (List Char) → String
  each []       = ""
  each (l ∷ ls) = line l & each ls
