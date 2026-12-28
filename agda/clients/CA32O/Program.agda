{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32O, EXECUTABLE SUPPORT: what is printed for one line of the input. A line is
-- `<task><page> <t> <b> <c> <fuel> <start> <at> <k> <grant> <grant> ...`, as in CA31O.Program, for coins of 1
-- and 2. The page tells what is wrong with the page that starts at number `at`.
--
--   task   a  the rows of each page, why it ends, what all pages say together, and the grants that are left
--          n  the same, but only the number of pages and rows, and of the grants that are left
--          z  as n, with all grants of 0 taken out first
--          c, f   those of CA31O.Program: a given sequence, and equal pages as long as there are rows
module CA32O.Program where

open import Kics.Base
open import Asking using (_&_)
open import CA13D.General using (size)
open import CA22M.Program using (words)
open import CA29O.Page
open import CA29O.Program using (made)
open import CA31O.Sequence
open import CA31O.Program using (Asked ; asked ; answer ; named ; rows-shown ; end-shown ; counts-shown ; all-numbers) renaming (respond to as-before)
open import CA32O.Schedule
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String ; primStringToList ; primShowNat)

grants-shown : List Nat → String
grants-shown []       = ""
grants-shown (n ∷ ns) = primShowNat n & " " & grants-shown ns

how-many : List Nat → String
how-many ns = primShowNat (size ns) & " "

ending : (List Nat → String) → Taken → String
ending f (_ then x)          = "not an end\n"
ending f (no-more-rows s ns) = "all [" & f ns & "] " & end-shown s
ending f (used-up s)         = "allowed [] " & end-shown s
ending f (no-grant s ns)     = "zero [" & f ns & "] " & end-shown s
ending f (wrong r s ns)      = "refused [" & f ns & "] " & named r & end-shown s

shown : Taken → String
shown (vs then x) = rows-shown vs & shown x
shown x           = ending grants-shown x

count : (pages rows : Nat) → Taken → String
count n m (vs then x) = with-more (size vs + m)
  where
  with-more : Nat → String
  with-more zero    = count (suc n) zero x
  with-more (suc m) = count (suc n) (suc m) x
count n m x           = counts-shown n m & ending how-many x

begun-shown : (Taken → String) → Begun → String
begun-shown f (begun x)     = f x
begun-shown f (not-begun r) = "at the start " & named r

taken : Asked → List Nat → Begun
taken a@(asked t b c fuel start _ _ _) ns = from-zero (first-right a) 0 t b c fuel start ns
  where
  -- The page of length 0 at the start is right.
  first-right : Asked → Question → Page
  first-right a q@(asks _ _ _ _ _ s zero)    = made t b c fuel s zero
  first-right a q@(asks _ _ _ _ _ _ (suc _)) = answer a q

respond : Char → Asked → List Nat → String
respond 'a' a ns = begun-shown shown (taken a ns)
respond 'n' a ns = begun-shown (count 0 0) (taken a ns)
respond 'z' a ns = begun-shown (count 0 0) (taken a (positives ns))
respond w   a ns = as-before w a ns

program : String → String
program line = by-words (words (primStringToList line))
  where
  by-words : List (List Char) → String
  by-words ((task ∷ g ∷ []) ∷ ws) with all-numbers ws
  ... | just (t ∷ b ∷ c ∷ fuel ∷ start ∷ from ∷ k ∷ ns) = respond task (asked t b c fuel start from k g) ns
  ... | _ = "not a request\n"
  by-words _ = "not a request\n"
