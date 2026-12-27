{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28K, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<task> <t> <b> <c> <fuel> <i> <x> <y>`, for coins of 1 and 2.
--
--   k  the verdict on (x , y) as the answer number i: ok, or the test that fails
--   a  the same by looking up number i in the arithmetic list of answers: ok or no
--   s  the same in the answers of the generated search
--   r  a whole reply from number i on, made by arithmetic and checked: ok or no, and how many rows
--   w  the same, but the row number x of the reply is there twice and replaces the next one,
--      and the answer names the first row that fails, and why
--   m  the same reply, only made and counted
module CA28K.Program where

open import Kics.Base
open import Kics.Runtime using (answers; Status)
open import Asking using (_&_)
open import CA11H.Workload using (tied; result)
open import CA12D.Program using (numbers)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA13D.Draws using (ended)
open import CA13D.General using (pays; size; answer)
open import CA13D.Threshold using (affordable)
open import CA25M.Updates using (new-coins)
open import CA28K.Check
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primShowNat)

named : Maybe Fault → String
named nothing             = "ok"
named (just wrong-rank)   = "rank"
named (just wrong-sum)    = "sum"
named (just out-of-range) = "range"
named (just too-dear)     = "dear"

yes-no : Bool → String
yes-no true  = "ok"
yes-no false = "no"

-- Is this pair number i of the list?
listed : Nat → Nat × Nat → List (Nat × Nat) → Bool
listed i       v       []             = false
listed zero    (x , y) ((u , w) ∷ vs) = equal x u && equal y w
listed (suc i) v       (_ ∷ vs)       = listed i v vs

rows-from : (t b c fuel i : Nat) → List (Nat × Nat)
rows-from t b c fuel i = pays 1 t (new-coins i (affordable 0 t b c fuel))

-- The row number n takes the place of the next one.
doubled : Nat → List (Nat × Nat) → List (Nat × Nat)
doubled n       []           = []
doubled n       (v ∷ [])     = v ∷ []
doubled zero    (v ∷ _ ∷ vs) = v ∷ v ∷ vs
doubled (suc n) (v ∷ w ∷ vs) = v ∷ doubled n (w ∷ vs)

first-fault : (t b c fuel i : Nat) → List (Nat × Nat) → String
first-fault t b c fuel i []       = "ok"
first-fault t b c fuel i (v ∷ vs) = by (fault 0 t b c fuel i v)
  where
  by : Maybe Fault → String
  by nothing  = first-fault t b c fuel (suc i) vs
  by (just f) = primShowNat i & " " & named (just f)

reply-checked : (t b c fuel i : Nat) → List (Nat × Nat) → String
reply-checked t b c fuel i vs = yes-no (check-reply 0 t b c fuel i vs (ended ((b + c) ≤ᵇ fuel))) & " " & primShowNat (size vs)

respond : Char → Maybe (List Nat) → String
respond 'k' (just (y ∷ x ∷ i ∷ fuel ∷ c ∷ b ∷ t ∷ [])) = named (fault 0 t b c fuel i (x , y)) & "\n"
respond 'a' (just (y ∷ x ∷ i ∷ fuel ∷ c ∷ b ∷ t ∷ [])) = yes-no (listed i (x , y) (answers (answer 0 t b c fuel))) & "\n"
respond 's' (just (y ∷ x ∷ i ∷ fuel ∷ c ∷ b ∷ t ∷ [])) = yes-no (listed i (x , y) (answers (result tied t b c fuel))) & "\n"
respond 'r' (just (y ∷ x ∷ i ∷ fuel ∷ c ∷ b ∷ t ∷ [])) = reply-checked t b c fuel i (rows-from t b c fuel i) & "\n"
respond 'w' (just (y ∷ x ∷ i ∷ fuel ∷ c ∷ b ∷ t ∷ [])) = first-fault t b c fuel i (doubled x (rows-from t b c fuel i)) & "\n"
respond 'm' (just (y ∷ x ∷ i ∷ fuel ∷ c ∷ b ∷ t ∷ [])) = primShowNat (size (rows-from t b c fuel i)) & "\n"
respond _   _                                          = "not a request\n"

-- The numbers arrive with the last one first.
program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (task ∷ cs) = respond task (numbers 7 cs [])
  read []          = "not a request\n"
