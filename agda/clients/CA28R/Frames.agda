{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28R, replies as symbols. They are CA27I's, a list of numbers of which the first says what
-- it is, and three more:
--
--   2 T 2 n ...   a page that the allowance ended. CA27I has 0 or 1 at the third place;
--   9 c           the text was refused, with a number for each of Saved's reasons;
--   10 n          the text was good, and needs n symbols itself, which is more than the room.
--
-- So a page and `out-of-pages` with the same answers are of one length. A stored text begins with
-- 1, and nothing here does.
module CA28R.Frames where

open import Kics.Base
open import CA11F.Machine using (length)
open import CA22B.Text using (Symbol; write)
import CA24A.Declining as D
open import CA26H.Paged using (passed; out-of-pages)
import CA27I.Wire as W
open import Saved.Header using (Refusal; too-long; malformed; other-format; damaged; other-counting; other-program; other-query; other-first)
open import Saved.Opening using (Queries)
open import CA28R.Session

module _ {A : Set} (numbers-of : A → List Nat) where

  as-numbers : Shows A → List Nat
  as-numbers (shown (passed o))          = W.as-numbers numbers-of (D.passed o)
  as-numbers (shown (out-of-pages vs T)) = 2 ∷ T ∷ 2 ∷ length vs ∷ W.all-numbers numbers-of vs
  as-numbers (declined T C)              = W.as-numbers numbers-of (D.declined T C)

  frame : Shows A → List Symbol
  frame o = write (as-numbers o)

number-for : Refusal → Nat
number-for too-long       = 0
number-for malformed      = 1
number-for other-format   = 2
number-for damaged        = 3
number-for other-counting = 4
number-for other-program  = 5
number-for other-query    = 6
number-for other-first    = 7

closing : (Q : Queries) → Closed Q → List Symbol
closing Q (refused why) = write (9 ∷ number-for why ∷ [])
closing Q (no-room n)   = write (10 ∷ n ∷ [])

open W using (notice) public
