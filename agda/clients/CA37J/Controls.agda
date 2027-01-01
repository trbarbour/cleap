{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37J, closed cases by computation: b = 1, t = 4 and c = 1, with the rows 0,1 and 2,0 after 20
-- and 40 transitions (CA35I.Controls). No other module but the refused files imports this one.
module CA37J.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Asking using (_&_)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Shown; answered; there; missing)
open import CA22M.Program using (words)
open import CA35I.Bundles using (bundle; bundles)
open import CA35I.Program using (bundle-client)
open import CA37J.Owner
open import CA37J.OwnerRight
open import CA37J.Desk using (with-owner)
open import Saved.Driver using (letters; whole-form) renaming (perform to landed)
open import Saved.Header using (save)
open import Saved.Opening using (owner-of)

at : Nat → List Symbol
at T = save (owner-of bundles (bundle 1 4 1)) 0 T

as-text : Nat → String
as-text T = primStringFromList (letters (at T)) & "\n"

------------------------------------------------------------------------
-- 1. One owner and eight commands, as text

opaque
  unfolding more-counted more-countedᶜ from-list

  a-day : with-owner ("1 4 1 0\n"
    & ("l 90 - - p1,99\n"                   -- the first row
    & ("c 90 - - p0,5\n"                    -- a page with no rows: the same number again
    & ("l 90 19 - p9,99\n"                  -- one call too few
    & ("l 9 - - p9,99\n"                    -- a limit that the text doesn't fit
    & ("l 90 - " & primStringFromList (letters (at 10)) & " p9,99\n"      -- a valid text of this search, but not the latest one
    & ("l 90 - -\n"                         -- no page asked for
    & ("l 90 - - p9,99\n"                   -- the other row
    & "l 90 - - p9,99\n"))))))))
    ≡ "0,1 | 20 cut\n" & as-text 20
    & "there\n| 20 cut\n" & as-text 20
    & "missing 1\nmissing 1\nno text\n"
    & "too long\n"
    & "not the latest text\n"
    & "there\n" & as-text 20
    & "there\n2,0 | 40 exhausted\n" & as-text 40
    & "there\n| 40 exhausted\n" & as-text 40
  a-day = refl

------------------------------------------------------------------------
-- 2. The same as data. All lines are seen, and only those of commands that gave a text are kept.

commands : List Command
commands = command list 90 as-needed nothing (1 answers-within 99 ∷ [])
         ∷ command compressed 90 as-needed nothing (0 answers-within 5 ∷ [])
         ∷ command list 90 (given (19 ∷ [])) nothing (9 answers-within 99 ∷ [])
         ∷ command list 90 as-needed (just (at 10)) (9 answers-within 99 ∷ [])
         ∷ command list 90 as-needed (just (at 20)) (9 answers-within 99 ∷ []) ∷ []

opaque
  unfolding more-counted more-countedᶜ from-list

  the-log : after-all bundles (bundle 1 4 1) 0 (nothing-done bundles (bundle 1 4 1) 0) commands
          ≡ log (holding (at 40) 40) (1 answers-within 99 ∷ 0 answers-within 5 ∷ 9 answers-within 99 ∷ [])
              (answered ((0 , 1) ∷ []) 20 cut ∷ there ∷ answered [] 20 cut ∷ there ∷ answered ((2 , 0) ∷ []) 40 exhausted ∷ [])
              (answered ((0 , 1) ∷ []) 20 cut ∷ there ∷ answered [] 20 cut ∷ missing 1 ∷ missing 1 ∷ there ∷ answered ((2 , 0) ∷ []) 40 exhausted ∷ [])
  the-log = refl

------------------------------------------------------------------------
-- 3. By hand. The text of 20 is used two times, and the second reply is the first one again.

  one-reply : landed whole-form bundle-client (words (primStringToList ("o l 90 - 1 4 1 " & primStringFromList (letters (at 20)) & " a20 p9,99"))) ≡ "there\n2,0 | 40 exhausted\n" & as-text 40
  one-reply = refl
