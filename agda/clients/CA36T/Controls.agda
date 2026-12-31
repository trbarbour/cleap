{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36T, closed cases by computation: b = 1, t = 4 and c = 1, with the rows 0,1 and 2,0 after 20
-- and 40 transitions (CA35I.Controls). A changed program stands in the middle. No other module but the
-- refused files imports this one.
module CA36T.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Asking using (_&_)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Shown; answered; there)
open import CA22M.Program using (words)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (list; compressed)
open import Saved.Driver
open import Saved.Header using (save)
open import Saved.Opening using (owner-of)
open import CA35I.Bundles using (bundle; bundles)
open import CA36I.Layouts using (Layout; Row; sum-first; z-first; bare; _in-notation_; shown; understood)
open import CA36I.Envelope
open import CA36I.Program
open import CA36J.Stops using (Kept; begun)
open import CA36T.Histories

plain other : Layout
plain = sum-first in-notation bare
other = z-first in-notation bare

-- The original program, the changed one that refuses other layouts, the changed one that keeps them,
-- and the original one with an answer for texts from before
original strict keeper mover : Policy
original = strict-policy
strict   = record { now = other ; if-other = refuse-other ; if-untagged = refuse-untagged }
keeper   = record { now = other ; if-other = keep-theirs ; if-untagged = refuse-untagged }
mover    = record { now = other ; if-other = refuse-other ; if-untagged = taken-as plain }

says : Policy → String → String
says P s = respond whole-form (bundle-app P) (words (primStringToList s))

as-text : List Symbol → String
as-text s = primStringFromList (letters s)

at : Nat → List Symbol
at T = save (owner-of bundles (bundle 1 4 1)) 0 T

go : List Symbol → String → String
go s events = "o l 90 - 1 4 1 " & as-text s & events

------------------------------------------------------------------------
-- 1. Five processes as text. The second one refuses, and the text of the first one still works.

opaque
  unfolding more-counted more-countedᶜ from-list

  begins : says original "n l 1 4 1 0 p9,10" ≡ "| 10 cut\n" & as-text (seal plain (at 10)) & "\n"
  begins = refl

  in-the-middle : says strict (go (seal plain (at 10)) " a10 p1,99") ≡ "other layout: sum first\n"
  in-the-middle = refl

  original-again : says original (go (seal plain (at 10)) " a10 p1,99") ≡ "there\n0,1 | 20 cut\n" & as-text (seal plain (at 20)) & "\n"
  original-again = refl

  another-middle : says keeper (go (seal plain (at 20)) " a20 p0,5") ≡ "there\n| 20 cut\n" & as-text (seal plain (at 20)) & "\n"
  another-middle = refl

  ends : says original (go (seal plain (at 20)) " a20 p9,99") ≡ "there\n2,0 | 40 exhausted\n" & as-text (seal plain (at 40)) & "\n"
  ends = refl

------------------------------------------------------------------------
-- 2. A history with a changed program in the middle, and one that moves from a text without an
-- envelope. The files in test/refused/CA36T/ try steps that no history has.

lines : List (Shown Row)
lines = answered ((0 , 1) ∷ []) 20 cut ∷ there ∷ answered [] 20 cut ∷ there ∷ answered ((2 , 0) ∷ []) 40 exhausted ∷ []

opaque
  unfolding more-counted more-countedᶜ from-list

  history : History bundle-rows (bundle 1 4 1) 0 (1 answers-within 99 ∷ 0 answers-within 5 ∷ 9 answers-within 99 ∷ []) (plain ∷ plain ∷ plain ∷ [])
    lines (shown plain ((0 , 1) ∷ (2 , 0) ∷ [])) (seal plain (at 40))
  history = then-by (then-by (opened-by original list (1 answers-within 99 ∷ []) {plain} {text = seal plain (at 20)} refl refl)
    keeper compressed 90 (20 ∷ []) (0 answers-within 5 ∷ []) {plain} {text′ = seal plain (at 20)} refl refl)
    original list 90 (20 ∷ []) (9 answers-within 99 ∷ []) {plain} refl refl

  from-before : History bundle-rows (bundle 1 4 1) 0 (1 answers-within 99 ∷ 9 answers-within 99 ∷ []) (plain ∷ plain ∷ [])
    (answered ((0 , 1) ∷ []) 20 cut ∷ there ∷ answered ((2 , 0) ∷ []) 40 exhausted ∷ []) (shown plain ((0 , 1) ∷ (2 , 0) ∷ [])) (seal plain (at 40))
  from-before = moved (begun list (1 answers-within 99 ∷ []) {at 20} refl) plain mover refl list 90 (20 ∷ []) (9 answers-within 99 ∷ []) {plain} refl refl

-- The reader of the last text, and the reader of the other layout. Both read, and only one is right.
reads : (read-with bundle-rows (bundle 1 4 1) 0 (seal plain (at 40)) (shown plain ((0 , 1) ∷ (2 , 0) ∷ [])) ≡ just ((0 , 1) ∷ (2 , 0) ∷ []))
      × (understood other (shown plain ((0 , 1) ∷ (2 , 0) ∷ [])) ≡ just ((1 , 0) ∷ (0 , 2) ∷ []))
reads = refl , refl
