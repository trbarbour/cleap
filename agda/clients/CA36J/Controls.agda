{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36J, one search in seven processes, as text and by computation. The query has b = 1, t = 4
-- and c = 1, with the rows 0,1 and 2,0 (worked out by hand in CA35I.Controls), after 20 and 40
-- transitions. No other module imports this one.
module CA36J.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Asking using (_&_)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (answered; there; missing)
open import CA22M.Program using (words)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (list; compressed)
open import Saved.Driver
open import Saved.Header using (save)
open import Saved.Opening using (owner-of)
open import CA35I.Bundles
open import CA35I.Program
open import CA36J.Stops

said : String → String
said s = perform whole-form bundle-client (words (primStringToList s))

as-text : List Symbol → String
as-text s = primStringFromList (letters s)

-- The text of a place of this query
at : Nat → List Symbol
at T = save (owner-of bundles (bundle 1 4 1)) 0 T

go : List Symbol → String → String
go s events = "o l 90 - 1 4 1 " & as-text s & events

------------------------------------------------------------------------
-- 1. Never stopped, and stopped six times

opaque
  unfolding more-counted more-countedᶜ from-list

  never : said "n l 1 4 1 0 p9,10 p1,99 p0,5 p9,99 p9,99" ≡ "| 10 cut\n0,1 | 20 cut\n| 20 cut\n2,0 | 40 exhausted\n| 40 exhausted\n" & as-text (at 40) & "\n"
  never = refl

  -- A quota cuts the first page before any row.
  first-stop : said "n l 1 4 1 0 p9,10" ≡ "| 10 cut\n" & as-text (at 10) & "\n"
  first-stop = refl

  -- No page at all: the text stays, and so does the number.
  no-page : said (go (at 10) " a10") ≡ "there\n" & as-text (at 10) & "\n"
  no-page = refl

  one-row : said (go (at 10) " a10 p1,99") ≡ "there\n0,1 | 20 cut\n" & as-text (at 20) & "\n"
  one-row = refl

  -- A page of no rows. The calls of each process start again from nothing, so now they have to allow 20.
  empty-page : said (go (at 20) " a20 p0,5") ≡ "there\n| 20 cut\n" & as-text (at 20) & "\n"
  empty-page = refl

  the-end : said (go (at 20) " a13 a7 p9,99") ≡ "missing 7\nthere\n2,0 | 40 exhausted\n" & as-text (at 40) & "\n"
  the-end = refl

  -- One more page after the end: no row again
  after-the-end : said (go (at 40) " a40 p9,99") ≡ "there\n| 40 exhausted\n" & as-text (at 40) & "\n"
  after-the-end = refl

------------------------------------------------------------------------
-- 2. What fails between two stops, and changes nothing. test/refused/CA36J/OneCallShort.agda claims more.

opaque
  unfolding more-counted more-countedᶜ from-list

  one-short : said (go (at 20) " a19 p9,99") ≡ "missing 1\nmissing 1\nno text\n"
  one-short = refl

malformed-text : (said "o l 90 - 1 4 1 1.1.12 a20 p9,99" ≡ "malformed\n") × (said "o l 90 - 1 4 1 1..1.12. a20 p9,99" ≡ "malformed\n")
malformed-text = refl , refl

------------------------------------------------------------------------
-- 3. The same history as CA36J.Stops.Kept has it. Each premise is computed.
-- test/refused/CA36J/OwnNumber.agda allows only what the process before had added.

opaque
  unfolding more-counted more-countedᶜ from-list

  history : Kept bundles (bundle 1 4 1) 0 (9 answers-within 10 ∷ 1 answers-within 99 ∷ 0 answers-within 5 ∷ 9 answers-within 99 ∷ [])
    (answered [] 10 cut ∷ there ∷ there ∷ answered ((0 , 1) ∷ []) 20 cut ∷ there ∷ answered [] 20 cut ∷ missing 7 ∷ there ∷ answered ((2 , 0) ∷ []) 40 exhausted ∷ []) (at 40)
  history = and-again (and-again (and-again (and-again (begun list (9 answers-within 10 ∷ []) {at 10} refl)
      compressed 90 (10 ∷ []) [] {at 10} refl tt refl)
      list 90 (10 ∷ []) (1 answers-within 99 ∷ []) {at 20} refl tt refl)
      compressed 90 (20 ∷ []) (0 answers-within 5 ∷ []) {at 20} refl tt refl)
      list 90 (13 ∷ 7 ∷ []) (9 answers-within 99 ∷ []) {at 40} refl tt refl

  its-stops : stops bundles (bundle 1 4 1) 0 history ≡ 4
  its-stops = refl
