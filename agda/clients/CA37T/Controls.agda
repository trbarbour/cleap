{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37T, closed cases by computation: b = 1, t = 4 and c = 1, with the rows 0,1 and 2,0 after 20
-- and 40 transitions (CA35I.Controls). No other module but the refused files imports this one.
module CA37T.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Asking using (_&_)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (answered; there)
open import CA35I.Bundles using (bundle)
open import CA36I.Envelope using (seal; queries-of)
open import CA36I.Layouts using (shown)
open import CA36I.Program using (bundle-rows)
open import CA37I.Adapter using (old; new; release-2; release-3; strict-3)
open import CA37J.Owner using (Held; nothing-yet; holding; Command; command; as-needed)
open import CA37T.Owner
open import CA37T.OwnerRight
open import CA37T.Desk using (desk)
open import Saved.Driver using (letters)
open import Saved.Header using (save)
open import Saved.Opening using (owner-of)

at : Nat → List Symbol
at T = save (owner-of (queries-of bundle-rows) (bundle 1 4 1)) 0 T

in-new in-old : Nat → List Symbol
in-new T = seal new (at T)
in-old T = seal old (at T)

as-string as-text : List Symbol → String
as-string t = primStringFromList (letters t)
as-text t   = as-string t & "\n"

plain : Nat → Command
plain w = command list 90 as-needed nothing (w answers-within 99 ∷ [])

from : List Symbol → Nat → Maybe Held
from = restart bundle-rows (bundle 1 4 1) 0 old 90

a-process : String → String
a-process input = desk [] (primStringToList input)

opaque
  unfolding more-counted more-countedᶜ from-list

  ----------------------------------------------------------------------
  -- 1. A search that release 3 began, with z first. Release 1 and the strict release 2 don't go on
  --    with it. Nothing has changed after them, and release 2 goes on, with z first.

  rolled-back : a-process ("1 4 1 0\n"
    & ("3 l 90 - - p1,99\n"
    & ("1 l 90 - - p9,99\n"
    & ("s l 90 - - p9,99\n"
    & ("2 l 90 - " & as-string (at 20) & " p9,99\n" & "2 l 90 - - p9,99\n")))))
    ≡ "1,0 | 20 cut\n" & as-text (in-new 20)
    & "other layout: z first\n"
    & "other layout: z first\n"
    & "not the latest text\n"
    & "there\n0,2 | 40 exhausted\n" & as-text (in-new 40)
  rolled-back = refl

  -- A search of release 1. Release 3 goes on with it, with the sum first.
  brought-along : a-process ("1 4 1 0\n1 l 90 - - p1,99\nt l 90 - - p9,99\n3 l 90 - - p9,99\n")
    ≡ "0,1 | 20 cut\n" & as-text (at 20)
    & "no layout is stored with this text\n"
    & "there\n2,0 | 40 exhausted\n" & as-text (in-old 40)
  brought-along = refl

  -- The same as data
  the-log : after-all bundle-rows (bundle 1 4 1) 0 old (nothing-done bundle-rows (bundle 1 4 1) 0 old)
              ((the-old , plain 1) ∷ (later strict-3 , plain 9) ∷ (later release-3 , plain 9) ∷ [])
          ≡ log (holding (in-old 40) 40) (1 answers-within 99 ∷ 9 answers-within 99 ∷ [])
              (answered ((0 , 1) ∷ []) 20 cut ∷ there ∷ answered ((2 , 0) ∷ []) 40 exhausted ∷ [])
              (shown old ((0 , 1) ∷ (2 , 0) ∷ []))
  the-log = refl

  ----------------------------------------------------------------------
  -- 2. In another process. The number on the screen is 20, and the text may be that of 10, 20 or 40.

  older same newer : Maybe Held
  older = from (in-new 10) 20
  same  = from (in-new 20) 20
  newer = from (in-new 40) 20

  older-is : older ≡ just (holding (in-new 20) 20)
  older-is = refl

  same-is : same ≡ just (holding (in-new 20) 20)
  same-is = refl

  newer-is : newer ≡ just (holding (in-new 20) 20)
  newer-is = refl

  goes-on : a-process ("1 4 1 0 " & as-string (in-new 10) & " 20\n1 l 90 - - p9,99\n2 l 90 - - p9,99\n")
    ≡ "other layout: z first\n" & "there\n0,2 | 40 exhausted\n" & as-text (in-new 40)
  goes-on = refl

  ----------------------------------------------------------------------
  -- 3. What a restart can't notice. The user has to give the number that is on the screen, and a text
  --    of this search. With 10 in place of 20 the first row comes again.

  wrong-number : a-process ("1 4 1 0 " & as-string (at 20) & " 10\n1 l 90 - - p9,99\n") ≡ "there\n0,1 2,0 | 40 exhausted\n" & as-text (at 40)
  wrong-number = refl

  -- This search began with the sum first. Its user has given the text of another search of the same
  -- query, which began with z first. So the last row, 2,0, is written 0,2.
  another-layout : a-process ("1 4 1 0 " & as-string (in-new 20) & " 20\n3 l 90 - - p9,99\n") ≡ "there\n0,2 | 40 exhausted\n" & as-text (in-new 40)
  another-layout = refl
