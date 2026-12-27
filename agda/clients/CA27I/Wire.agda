{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27I, replies as symbols, in the digits and the end mark of the stored text (CA22B.Text).
-- A reply is a list of numbers, and the first one says which it is. A page then has its number, 1
-- if the search is over, how many answers there are, and the numbers of each. So a reader
-- knows where a reply ends. A text begins with 1, its format, and no reply does.
module CA27I.Wire where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted)
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol; write)
open import CA23D.Limited using (Shown; answered; there; suspended; out-of-credit; no-such-number)
open import CA24A.Declining using (Seen; passed; declined)

module _ {A : Set} (numbers-of : A → List Nat) where

  all-numbers : List A → List Nat
  all-numbers []       = []
  all-numbers (v ∷ vs) = numbers-of v ++ all-numbers vs

  over : Status → Nat
  over cut       = 0
  over exhausted = 1

  as-numbers : Seen A → List Nat
  as-numbers (passed (answered vs T st)) = 2 ∷ T ∷ over st ∷ length vs ∷ all-numbers vs
  as-numbers (passed there)              = 3 ∷ []
  as-numbers (passed (suspended m))      = 4 ∷ m ∷ []
  as-numbers (passed (out-of-credit m))  = 5 ∷ m ∷ []
  as-numbers (passed no-such-number)     = 6 ∷ []
  as-numbers (declined T C)              = 7 ∷ T ∷ C ∷ []

  wire : Seen A → List Symbol
  wire o = write (as-numbers o)

notice : List Symbol
notice = write (8 ∷ [])
