{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38I, closed cases by computation: b = 1, t = 4 and c = 1, with the rows 0,1 and 2,0 after 20
-- and 40 transitions (CA35I.Controls). No other module but the refused files imports this one.
module CA38I.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import Agda.Builtin.String using (String)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using (list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA22M.Client using (Shown; answered; there)
open import CA35I.Bundles using (bundle)
open import CA35I.Whole using (rows)
open import CA36I.Envelope using (seal; queries-of)
open import CA36I.Program using (bundle-rows)
open import CA37I.Adapter using (old; new; release-2; release-3)
open import CA37J.Owner using (Held; nothing-yet; holding; Command; command; as-needed)
open import CA37T.Owner
open import CA38I.Through
open import CA38I.Resume
open import CA38I.Desk using (either)
open import Saved.Header using (save)
open import Saved.Opening using (owner-of)

at : Nat → List Symbol
at T = save (owner-of (queries-of bundle-rows) (bundle 1 4 1)) 0 T

commanded : Maybe (List Symbol) → List Request → Command
commanded b rs = command list 90 as-needed b rs

Line = Shown (Nat × Nat)

lines : Held → Release → Command → List Line
lines h v c = lines-shown bundle-rows (bundle 1 4 1) 0 old (perform bundle-rows (bundle 1 4 1) 0 old h v c)

text : Held → Release → Command → Maybe (List Symbol)
text h v c = text-given bundle-rows (bundle 1 4 1) 0 old (perform bundle-rows (bundle 1 4 1) 0 old h v c)

from : Survivor → Nat → Maybe Held
from = resume bundle-rows (bundle 1 4 1) 0 old 90

-- Three pages from 10: the first row, no row, and the rest
pages-wanted : List Request
pages-wanted = 1 answers-within 99 ∷ 0 answers-within 5 ∷ 9 answers-within 99 ∷ []

from-10 : Held
from-10 = holding (at 10) 10

opaque
  unfolding more-counted more-countedᶜ from-list

  ----------------------------------------------------------------------
  -- 1. The whole command, and its first three lines: the second page has no row, and has the number 20.

  the-lines : lines from-10 the-old (commanded nothing pages-wanted)
            ≡ there ∷ answered ((0 , 1) ∷ []) 20 cut ∷ answered [] 20 cut ∷ answered ((2 , 0) ∷ []) 40 exhausted ∷ []
  the-lines = refl

  three-lines : lines from-10 the-old (shorter 3 from-10 (commanded nothing pages-wanted))
              ≡ there ∷ answered ((0 , 1) ∷ []) 20 cut ∷ answered [] 20 cut ∷ []
  three-lines = refl

  its-text : text from-10 the-old (shorter 3 from-10 (commanded nothing pages-wanted)) ≡ just (at 20)
  its-text = refl

  -- One line says only that the number 10 was reached.
  one-line : text from-10 the-old (shorter 1 from-10 (commanded nothing pages-wanted)) ≡ just (at 10)
  one-line = refl

  ----------------------------------------------------------------------
  -- 2. After 20 on the screen: an older text, a later one, or only the layout

  older : from (a-text (at 10)) 20 ≡ just (holding (at 20) 20)
  older = refl

  later-one : from (a-text (at 40)) 20 ≡ just (holding (at 20) 20)
  later-one = refl

  no-text : from (layout-is new) 20 ≡ just (holding (seal new (at 20)) 20)
  no-text = refl

  as-a-process : either "k 1 4 1 0 183 20\n3 l 90 - - p9,99\n" ≡ "there\n0,2 | 40 exhausted\n0.1.183.1.1.419428031564349179.1.4.1.0.40.14.\n"
  as-a-process = refl

  ----------------------------------------------------------------------
  -- 3. A mistyped number isn't safe. The screen shows 0,1 and 20. Any number is accepted.

  -- What is on the screen in the end, if the user goes on with this number
  in-the-end : Nat → List (Nat × Nat)
  in-the-end n = (0 , 1) ∷ rows (lines (holding (at n) n) the-old (commanded nothing (9 answers-within 99 ∷ [])))

  with-20 : in-the-end 20 ≡ (0 , 1) ∷ (2 , 0) ∷ []
  with-20 = refl

  with-19 : in-the-end 19 ≡ (0 , 1) ∷ (0 , 1) ∷ (2 , 0) ∷ []
  with-19 = refl

  with-40 : in-the-end 40 ≡ (0 , 1) ∷ []
  with-40 = refl

  accepted : from (a-text (at 20)) 19 ≡ just (holding (at 19) 19)
  accepted = refl

Safe : Set
Safe = (n : Nat) {h : Held} → from (a-text (at 20)) n ≡ just h → in-the-end n ≡ (0 , 1) ∷ (2 , 0) ∷ []

not-safe : Safe → ⊥
not-safe safe = three-aren't-two (number-of-rows (safe 19 accepted))
  where
  three-aren't-two : 3 ≡ 2 → ⊥
  three-aren't-two ()
  number-of-rows : in-the-end 19 ≡ (0 , 1) ∷ (2 , 0) ∷ [] → 3 ≡ 2
  number-of-rows e = trans (sym (cong length with-19)) (cong length e)
    where open import Kics.Bag using (trans; sym; cong)
