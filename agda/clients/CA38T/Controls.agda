{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38T, closed cases by computation: true transcripts, wrong ones that are refused, and wrong
-- ones that are accepted. No other module but the refused files imports this one.
module CA38T.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (String; primStringToList)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22M.Client using (Shown; answered)
open import CA35I.Bundles using (Bundle; bundle)
open import CA36I.Program using (bundle-rows)
open import CA37I.Adapter using (old; new)
open import CA37J.Owner using (nothing-yet; command; as-needed)
open import CA37T.Owner using (perform; the-old)
open import CA38I.Through using (lines-shown)
open import CA38J.Lines using (Said; line; printed-all)
open import CA38T.Desk using (either)
open import CA38T.Recover

chars : String → List Char
chars = primStringToList

page : List (Nat × Nat) → Nat → Said
page vs n = line (answered vs n cut)

as-said : List (Shown (Nat × Nat)) → List Said
as-said []       = []
as-said (o ∷ os) = line o ∷ as-said os

-- From the transcript of a search for b = 1, t = 4 and c = 1, in the old layout
of-1-4-1 : String → Recovered
of-1-4-1 s = recover bundle-rows (bundle 1 4 1) 0 old old (chars s)

opaque
  unfolding more-counted more-countedᶜ from-list

  ----------------------------------------------------------------------
  -- 1. A stop inside the third page. The second one has no row, and its number is the last one.

  a-stop : of-1-4-1 "0,1 | 20 cut\n| 25 cut\n2,0 | 4" ≡ goes-on (page ((0 , 1) ∷ []) 20 ∷ page [] 25 ∷ []) (chars "2,0 | 4") 25
  a-stop = refl

  then-on : either "t 1 4 1 0 85\n2 l 90 - - p9,99\n0,1 | 20 cut\n| 25 cut\n2,0 | 4" ≡ "there\n2,0 | 40 exhausted\n0.1.85.1.1.419428031564349179.1.4.1.0.40.14.\n"
  then-on = refl

  -- A text names the layout, here the one with z first.
  from-a-text : either "n 1 4 1 0 0\n1,0 | 20 cut\n0,2 | 40 exhausted\n0.1.183.1.1.419428031564349179.1.4.1.0.40.14.\nthe" ≡ "after 40, without the last 3 characters\n"
  from-a-text = refl

  ----------------------------------------------------------------------
  -- 2. Wrong transcripts that are refused

  two-times : of-1-4-1 "0,1 | 20 cut\n0,1 | 20 cut\n" ≡ stops-at (too-small 20 20)
  two-times = refl

  -- With a text: another query, another layout and a changed digit
  other-query : either "n 2 4 1 0 85\n0,1 | 20 cut\n2,0 | 40 exhausted\n0.1.85.1.1.419428031564349179.1.4.1.0.40.14.\n"
              ≡ "not the text of this search, layout and number 40: 0.1.85.1.1.419428031564349179.1.4.1.0.40.14.\n"
  other-query = refl

  other-layout : either "n 1 4 1 0 183\n0,1 | 20 cut\n2,0 | 40 exhausted\n0.1.85.1.1.419428031564349179.1.4.1.0.40.14.\n"
               ≡ "not the text of this search, layout and number 40: 0.1.85.1.1.419428031564349179.1.4.1.0.40.14.\n"
  other-layout = refl

  other-digit : either "n 1 4 1 0 85\n0,1 | 20 cut\n2,0 | 41 exhausted\n0.1.85.1.1.419428031564349179.1.4.1.0.40.14.\n"
              ≡ "not the text of this search, layout and number 41: 0.1.85.1.1.419428031564349179.1.4.1.0.40.14.\n"
  other-digit = refl

  ----------------------------------------------------------------------
  -- 3. Wrong transcripts that are accepted. None has a text after the mistake.

  -- The screen ends at 20, and not at 19. Then the row 0,1 comes a second time.
  changed-number : either "t 1 4 1 0 85\n2 l 90 - - p9,99\n0,1 | 19 cut\n" ≡ "there\n0,1 2,0 | 40 exhausted\n0.1.85.1.1.419428031564349179.1.4.1.0.40.14.\n"
  changed-number = refl

  -- The page with 0,1 is gone, and nobody can see it.
  lost-page : of-1-4-1 "2,0 | 34 cut\n" ≡ goes-on (page ((2 , 0) ∷ []) 34 ∷ []) [] 34
  lost-page = refl

  -- The part of a line that the stop left, and then the whole line from the next process. So the part
  -- has to be taken off before anything is added.
  glued : of-1-4-1 "0,1 0,1 | 20 cut\n" ≡ goes-on (page ((0 , 1) ∷ (0 , 1) ∷ []) 20 ∷ []) [] 20
  glued = refl

  -- The same characters in the two layouts are two different rows.
  in-old : of-1-4-1 "0,1 | 20 cut\n" ≡ goes-on (page ((0 , 1) ∷ []) 20 ∷ []) [] 20
  in-old = refl

  in-new : recover bundle-rows (bundle 1 4 1) 0 old new (chars "0,1 | 20 cut\n") ≡ goes-on (page ((1 , 0) ∷ []) 20 ∷ []) [] 20
  in-new = refl

  ----------------------------------------------------------------------
  -- 4. Two searches whose first page is the same, and the second one isn't

  first-page : Bundle → List (Shown (Nat × Nat))
  first-page q = lines-shown bundle-rows q 0 old (perform bundle-rows q 0 old nothing-yet the-old (command list 90 as-needed nothing (1 answers-within 99 ∷ [])))

  the-page : List Char
  the-page = chars "4,0 | 29 cut\n"

  of-one : printed-all old (as-said (first-page (bundle 2 7 1))) ≡ the-page
  of-one = refl

  of-another : printed-all old (as-said (first-page (bundle 3 7 0))) ≡ the-page
  of-another = refl

  one-goes-on : either "t 2 7 1 0 85\n1 l 90 - - p9,99\n4,0 | 29 cut\n" ≡ "there\n2,1 | 82 exhausted\n1.1.419428031564349179.2.7.1.0.82.41.\n"
  one-goes-on = refl

  another-goes-on : either "t 3 7 0 0 85\n1 l 90 - - p9,99\n4,0 | 29 cut\n" ≡ "there\n| 72 exhausted\n1.1.419428031564349179.3.7.0.0.72.89.\n"
  another-goes-on = refl

-- So whatever finds the query from the pages alone is wrong for one of them.
no-such-finder : (find : List Char → Bundle) → find the-page ≡ bundle 2 7 1 → find the-page ≡ bundle 3 7 0 → ⊥
no-such-finder find e f = differ (trans (sym e) f)
  where
  open import Kics.Bag using (sym; trans)
  differ : bundle 2 7 1 ≡ bundle 3 7 0 → ⊥
  differ ()
