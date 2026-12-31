{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37I, closed cases by computation. With b = 1, t = 4 and c = 1 the rows are 0,1 and 2,0 after
-- 20 and 40 transitions. With b = 3, t = 9 and c = 2 they are 2,2 and 4,1 after 136 and 168, so the
-- first row looks the same in both layouts. No other module but the refused files imports this one.
module CA37I.Controls where

open import Kics.Base
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Asking using (_&_)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Shown)
open import CA22M.Program using (words)
open import Saved.Driver using (whole-form; perform; letters)
open import Saved.Header using (save)
open import Saved.Opening using (owner-of)
open import CA35I.Bundles using (bundle; bundles)
open import CA36I.Layouts using (Row; Sign; shown; understood)
open import CA36I.Envelope
open import CA36I.Program using (respond; bundle-app; bundle-rows)
open import CA35I.Program using (bundle-client)
open import CA37I.Handing
open import CA37I.Releases
open import CA37I.Adapter using (old; new; release-2; release-3; strict-2; strict-3)

at : Nat → List Symbol
at T = save (owner-of bundles (bundle 1 4 1)) 0 T

as-string : List Symbol → String
as-string s = primStringFromList (letters s)

first-release : String → String
first-release s = perform whole-form bundle-client (words (primStringToList s))

says : Policy → String → String
says P s = respond whole-form (bundle-app P) (words (primStringToList s))

go : List Symbol → String → String
go s events = "o l 90 - 1 4 1 " & as-string s & events

------------------------------------------------------------------------
-- 1. Forward, a failed process, back and forward again. All rows are in the old layout.

opaque
  unfolding more-counted more-countedᶜ from-list

  one-begins : first-release "n l 1 4 1 0 p9,10" ≡ "| 10 cut\n" & as-string (at 10) & "\n"
  one-begins = refl

  two-goes-on : says release-2 (go (at 10) " a10 p1,99") ≡ "there\n0,1 | 20 cut\n" & as-string (seal old (at 20)) & "\n"
  two-goes-on = refl

  -- Refused, then too few calls. Neither gives a text, and the last one still works.
  strict-refuses : says strict-3 (go (seal old (at 20)) " a20 p9,99") ≡ "other layout: sum first\n"
  strict-refuses = refl

  three-fails : says release-3 (go (seal old (at 20)) " a19 p9,99") ≡ "missing 1\nmissing 1\nno text\n"
  three-fails = refl

  one-needs-it-back : first-release (go (seal old (at 20)) " a20 p9,99") ≡ "other format\n"
  one-needs-it-back = refl

  one-ends : first-release (go (at 20) " a20 p9,99") ≡ "there\n2,0 | 40 exhausted\n" & as-string (at 40) & "\n"
  one-ends = refl

given-back : hand-over old (seal old (at 20)) ≡ handed (at 20)
given-back = refl

kept-back : hand-over old (seal new (at 20)) ≡ held (another-layout new)
kept-back = refl

------------------------------------------------------------------------
-- 2. The same as a `Life`, with its premises computed

opaque
  unfolding more-counted more-countedᶜ from-list

  there-and-back-again : Σ (List (Shown Row)) λ os → Life bundle-rows (bundle 1 4 1) 0 old
    (1 answers-within 99 ∷ 0 answers-within 5 ∷ 0 answers-within 7 ∷ 9 answers-within 99 ∷ []) os (shown old ((0 , 1) ∷ (2 , 0) ∷ [])) (seal old (at 40))
  there-and-back-again = _ , by-later (by-old (by-later (began-old list (1 answers-within 99 ∷ []) {at 20} refl)
    release-2 (declares refl) compressed 90 (20 ∷ []) (0 answers-within 5 ∷ []) {old} {text′ = seal old (at 20)} refl refl)
    {at 20} refl list 90 (20 ∷ []) (0 answers-within 7 ∷ []) {at 20} refl)
    release-3 (declares refl) list 90 (20 ∷ []) (9 answers-within 99 ∷ []) {old} refl refl

------------------------------------------------------------------------
-- 3. Without the check. Release 3 begins, its text is stripped, and release 1 goes on.

opaque
  unfolding more-counted more-countedᶜ from-list

  three-begins : says release-3 "n l 1 4 1 0 p1,99" ≡ "1,0 | 20 cut\n" & as-string (seal new (at 20)) & "\n"
  three-begins = refl

  one-goes-on : first-release (go (strip (seal new (at 20))) " a20 p9,99") ≡ "there\n2,0 | 40 exhausted\n" & as-string (at 40) & "\n"
  one-goes-on = refl

-- Now "1,0 2,0 " is on the screen, and the rows are (0 , 1) and (2 , 0). Each reader reads two rows, and none is right.
mixed : List Sign
mixed = shown new ((0 , 1) ∷ []) ++ shown old ((2 , 0) ∷ [])

read-wrong : (understood old mixed ≡ just ((1 , 0) ∷ (2 , 0) ∷ [])) × (understood new mixed ≡ just ((0 , 1) ∷ (0 , 2) ∷ []))
read-wrong = refl , refl

-- The row 2,2 hides the change. With the next row, 4,1, the screen is wrong for a reader who knows only the layout of the beginning.
hides : (shown new ((2 , 2) ∷ []) ≡ shown old ((2 , 2) ∷ []))
      × (understood new (shown new ((2 , 2) ∷ []) ++ shown old ((4 , 1) ∷ [])) ≡ just ((2 , 2) ∷ (1 , 4) ∷ []))
hides = refl , refl

------------------------------------------------------------------------
-- 4. What a release does with a text from before, one in the old layout and one in the new one

row-of-table : Policy → List Choice
row-of-table P = by (at 20) ∷ by (seal old (at 20)) ∷ by (seal new (at 20)) ∷ []
  where
  by : List Symbol → Choice
  by t = choose P t (look t)

for-2 : row-of-table release-2 ≡ open-as old (at 20) ∷ open-as old (at 20) ∷ open-as new (at 20) ∷ []
for-2 = refl

for-3 : row-of-table release-3 ≡ open-as old (at 20) ∷ open-as old (at 20) ∷ open-as new (at 20) ∷ []
for-3 = refl

for-strict-2 : row-of-table strict-2 ≡ open-as old (at 20) ∷ open-as old (at 20) ∷ not-opened (another-layout new) ∷ []
for-strict-2 = refl

for-strict-3 : row-of-table strict-3 ≡ not-opened no-envelope ∷ not-opened (another-layout old) ∷ open-as new (at 20) ∷ []
for-strict-3 = refl
