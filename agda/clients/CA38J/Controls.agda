{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38J, closed cases by computation. No other module but the refused files imports this one.
module CA38J.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primStringAppend; primShowNat)
open import CA22B.Text using (Symbol; d1; end)
open import CA22M.Client using (answered; there; missing)
open import CA36I.Layouts using (sum-first; z-first; bare; named; _in-notation_; letters; row-as)
open import CA37I.Adapter using (old; new)
open import CA38J.Lines

chars : String → List Char
chars = primStringToList

first-page last-page : Said
first-page = line (answered ((0 , 1) ∷ []) 20 cut)
last-page  = line (answered ((2 , 0) ∷ []) 40 exhausted)

------------------------------------------------------------------------
-- 1. A transcript, and the same one without its last three characters

a-transcript : read-all old (chars "there\n0,1 | 20 cut\n| 20 cut\n1.1.\nnot the latest text\n2,0 | 40 exhausted\n")
             ≡ found (line there ∷ first-page ∷ line (answered [] 20 cut) ∷ text (d1 ∷ end ∷ d1 ∷ end ∷ []) ∷ remark not-latest ∷ last-page ∷ []) (unfinished [])
a-transcript = refl

cut-in-the-number : read-all old (chars "there\n0,1 | 20 cut\n2,0 | 4") ≡ found (line there ∷ first-page ∷ []) (unfinished (chars "2,0 | 4"))
cut-in-the-number = refl

-- Without its end a line isn't taken, even if only the end is missing.
cut-at-the-end : read-all old (chars "0,1 | 20 cut") ≡ found [] (unfinished (chars "0,1 | 20 cut"))
cut-at-the-end = refl

------------------------------------------------------------------------
-- 2. Complete lines that no reply has

refused-lines : (read-line old (chars "0,1 | 20 cu") ≡ nothing)
              × ((read-line old (chars "0,1 | 020 cut") ≡ nothing)
              × ((read-line old (chars "0,1 |  20 cut") ≡ nothing)
              × ((read-line old (chars "0,1| 20 cut") ≡ nothing)
              × ((read-line old (chars "0 | 20 cut") ≡ nothing)
              × ((read-line old (chars "0,1 | 20 cut ") ≡ nothing)
              × (read-line old (chars "x+y=0,z=1 | 20 cut") ≡ nothing))))))
refused-lines = refl , (refl , (refl , (refl , (refl , (refl , refl)))))

with-names : read-line (sum-first in-notation named) (chars "x+y=0,z=1 | 20 cut") ≡ just first-page
with-names = refl

-- What was read before such a line is kept.
earlier : read-all old (chars "0,1 | 20 cut\n2,0 | exhausted\nthere\n") ≡ found (first-page ∷ []) (malformed (chars "2,0 | exhausted"))
earlier = refl

------------------------------------------------------------------------
-- 3. What the reader can't know: a line that came twice, and another layout

two-times : read-all old (chars "0,1 | 20 cut\n0,1 | 20 cut\n") ≡ found (first-page ∷ first-page ∷ []) (unfinished [])
two-times = refl

in-new : read-line new (chars "0,1 | 20 cut") ≡ just (line (answered ((1 , 0) ∷ []) 20 cut))
in-new = refl

------------------------------------------------------------------------
-- 4. Instances of the three facts about strings (CA38J.Printed.Strings)

numbered : chars (primShowNat 1234567890) ≡ decimal 1234567890
numbered = refl

appended : chars (primStringAppend "0,1 " "| 20") ≡ chars "0,1 " ++ chars "| 20"
appended = refl

listed : chars (primStringFromList (letters (row-as new (12 , 3)))) ≡ chars "3,12"
listed = refl
