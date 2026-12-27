{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29K, the words of the desk as symbols. Each is a list of numbers, and the first says what
-- it is. After it stand as many numbers as it needs, or a length and what has that length. So one
-- frame can be told from the next. The numbers up to 9 are CA28R's.
--
--   2 T s n ...    a page, with 2 at the third place if the allowance ended it
--   3, 4 m, 5 m, 6, 7 T C    there, suspended, out of credit, no such number, declined
--   8              the notice
--   9 c            a refused text, with its reason
--   11, 12         out of input, no slot
--   13 T C         a text for T transitions, and C are free
--   14 n T         opened with the name n
--   15 l text      the text that was asked for, of l symbols
--   16, 17, 18     its number isn't reached, closed, nobody has that name
--   19, 20         no more commands, no more room. The last frames follow
--   21 n l text    the last frame of n
--   22 n, 23 n m   its number is wrong, or m transitions are missing
module CA29K.Frames where

open import Kics.Base
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol; write)
open import CA27I.Wire as W using (notice) public
open import CA26Q.Desk
open import CA27Q.Shared using (passed; out-of-pages; at-the-end; its-text; wrong-number; unpaid) renaming (Seen to Seen′)
open import CA28R.Frames using (number-for)
open import Saved.Opening using (Queries)

full : List Symbol
full = write (20 ∷ [])

module _ (Q : Queries) (numbers-of : Queries.Answer Q → List Nat) where

  frame : Seen′ Q → List Symbol
  frame (passed (refused why))          = write (9 ∷ number-for why ∷ [])
  frame (passed out-of-input)           = write (11 ∷ [])
  frame (passed no-slot)                = write (12 ∷ [])
  frame (passed (unfunded T C))         = write (13 ∷ T ∷ C ∷ [])
  frame (passed (opened n T))           = write (14 ∷ n ∷ T ∷ [])
  frame (passed (told o))               = write (W.as-numbers numbers-of o)
  frame (passed (its-text s))           = write (15 ∷ length s ∷ []) ++ s
  frame (passed no-text)                = write (16 ∷ [])
  frame (passed closed)                 = write (17 ∷ [])
  frame (passed nobody)                 = write (18 ∷ [])
  frame (passed out-of-commands)        = write (19 ∷ [])
  frame (out-of-pages vs T)             = write (2 ∷ T ∷ 2 ∷ length vs ∷ W.all-numbers numbers-of vs)
  frame (at-the-end n (its-text s))     = write (21 ∷ n ∷ length s ∷ []) ++ s
  frame (at-the-end n wrong-number)     = write (22 ∷ n ∷ [])
  frame (at-the-end n (unpaid m))       = write (23 ∷ n ∷ m ∷ [])
