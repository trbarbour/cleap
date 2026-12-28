{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30O, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<task><first><second> <t> <b> <c> <fuel> <start> <most> <n> <k>`, for coins of 1 and 2: a
-- page of `most` rows, and then one of n rows.
--
--   task           i  each page checked, then put together      a  put together, then checked
--                  p  put together only, with every row
--   first, second  a page as in CA29O.Program. The second starts with the next number of the
--                  first one. And also, with its own label:
--                  u  one row later    b  one row earlier    w  one row more first, one less then
module CA30O.Program where

open import Kics.Base
open import Kics.Runtime using (cut ; exhausted)
open import Asking using (_&_)
open import CA12D.Program using (numbers)
open import CA13D.Arithmetic using (_-_)
open import CA13D.General using (size)
open import CA29O.Page
open import CA29O.Program using (want ; made ; given)
open import CA30O.Join
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

first-page second-page : Char → (t b c fuel start most k : Nat) → Page
first-page 'w' t b c fuel start most k = made t b c fuel start (suc most)
first-page g   t b c fuel start most k = given g t b c fuel start most k
second-page 'u' t b c fuel start most k = made t b c fuel (suc start) most
second-page 'b' t b c fuel start most k = made t b c fuel (start - 1) most
second-page 'w' t b c fuel start most k = made t b c fuel start (most - 1)
second-page g   t b c fuel start most k = given g t b c fuel start most k

next-of : Page → Nat
next-of (page _ _ next _ _) = next

named : Refusal → String
named other-question = "question\n"
named too-long       = "long\n"
named wrong-row      = "row\n"
named wrong-next     = "next\n"
named wrong-status   = "status\n"
named too-short      = "short\n"
named wrong-more     = "more\n"

rows-shown : List (Nat × Nat) → String
rows-shown []             = ""
rows-shown ((x , y) ∷ vs) = primShowNat x & "," & primShowNat y & " " & rows-shown vs

shown : Page → String
shown (page (asks _ _ _ _ _ start most) vs n m s) = primShowNat start & "+" & primShowNat most & ": " & rows-shown vs & primShowNat n & (following m & ending s)
  where
  following : Bool → String
  following true  = " more"
  following false = " none"
  ending : _ → String
  ending cut       = " cut\n"
  ending exhausted = " exhausted\n"

joined-shown : Joined → String
joined-shown (joined-as g) = shown g
joined-shown other-query   = "query\n"
joined-shown not-next      = "gap\n"

-- The number of rows makes the program go through the longer page in both ways.
said : Answer → String
said (right (page _ vs _ _ _)) = "ok " & primShowNat (size vs) & "\n"
said (first-wrong r)           = "first " & named r
said (second-wrong r)          = "second " & named r
said (whole-wrong r)           = "whole " & named r
said (not-joined j)            = joined-shown j

respond : Char → Char → Char → Maybe (List Nat) → String
respond task g h (just (k ∷ n ∷ most ∷ start ∷ fuel ∷ c ∷ b ∷ t ∷ [])) = with-first (first-page g t b c fuel start most k)
  where
  with-first : Page → String
  with-first one = by task (second-page h t b c fuel (next-of one) n k)
    where
    by : Char → Page → String
    by 'i' two = said (one-by-one (want t b c fuel start most) n one two)
    by 'a' two = said (all-at-once (want t b c fuel start most) n one two)
    by 'p' two = joined-shown (join one two)
    by _   two = "not a request\n"
respond _ _ _ _ = "not a request\n"

-- The numbers arrive with the last one first.
program : String → String
program line = read (primStringToList line)
  where
  read : List Char → String
  read (task ∷ g ∷ h ∷ cs) = respond task g h (numbers 8 cs [])
  read _                   = "not a request\n"
