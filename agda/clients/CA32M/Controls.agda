{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32M, small cases with everything that is said written by hand. The search is that of
-- CA27I.Controls: 18 transitions, with answers after 6, 8, 15 and 17 of them. A first desk takes it from 8
-- to 15 and declines the next page, since only 8 are free. The text in its last frame goes to a second desk,
-- with several credits.
module CA32M.Controls where

open import Kics.Base
open import Kics.Runtime using (cut; exhausted)
open import CA11J.Rounds using (Request; _answers-within_)
open import CA11J.RoundsStores using () renaming (Keeping to Store)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Controls using (All-pairs)
open import CA23D.Limited using (work; answered; there)
open import CA24A.Declining as G using ()
open import CA25I.Desk using (tell; text-of)
open import CA26Q.Desk using (told; unfunded; refused)
open import CA27I.Controls using (wide; text; size; one)
open import CA27Q.Shared as S using ()
open import CA29K.Controls using (frame; opens; ok; free; remade; makes; in-place; no-more; last)
open import CA29K.Frames using (notice; full)
open import CA29K.Room using (Line; passed; says; Caller)
open import CA30M.Returning using (keep-it; refuse-it)
open import Saved.Controls using (Small; the-deep; the-twin)
open import Saved.Header using (Refusal)
open import CA32M.Moving
module Declines = Desks wide refuse-it frame notice full
module Keeps    = Desks wide keep-it frame notice full

-- Enough of everything but credit: 99 transitions, 999 symbols of room, 200 to read, one search, 9 commands.
with-credit : Nat → Budget
with-credit C = budget C 99 999 200 1 9

-- A page for one answer, and one for all.
some rest : Request
some = 1 answers-within 99
rest = 99 answers-within 99

-- Opened at 8 and replayed, one page to 15, and then a page that is declined. No command is left.
first-desk : Store → List (Line wide)
first-desk h = Declines.at-desk (budget 16 99 999 200 1 4) (says wide (opens h 8 ∷ tell 0 (work 9) ∷ tell 0 one ∷ tell 0 one ∷ text-of 0 ∷ []))

declined : (number free : Nat) → Line wide
declined T C = free (passed (S.passed (told (G.declined T C))))
read-and : S.Seen wide → (T : Nat) → Line wide
read-and o T = passed o , (0 , (0 , size T))

going : Small → Store → List Request → Caller wide
going q h rs = going-on wide 60 q h (text 15) rs

in-full : List (Line wide)
in-full = in-place 0 15 ∷ remade 15 (ok there) ∷ makes 3 (ok (answered (11 ∷ []) 18 exhausted)) ∷ []

opaque
  unfolding more-counted more-countedᶜ from-list

  -- The page is declined, and the last frame has the text at 15. It is ready, so nothing is replayed for it.
  stops : All-pairs λ h h′ → (first-desk h ≡ in-place 0 8 ∷ remade 8 (ok there) ∷ makes 7 (ok (answered (1 ∷ []) 15 cut)) ∷ declined 15 8 ∷ no-more ∷ last 0 0 15 ∷ [])
        × (frame-of wide 0 (first-desk h) ≡ just (text 15))
  stops = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- T - 1: the text isn't opened. T: it is, and all credit goes into the replay, so the page is declined again.
  below-T : All-pairs λ h h′ → Declines.at-desk (with-credit 14) (going the-deep h (rest ∷ [])) ≡ read-and (S.passed (unfunded 15 14)) 15 ∷ []
  below-T = (refl , refl) , (refl , refl)
  at-T : All-pairs λ h h′ → Declines.at-desk (with-credit 15) (going the-deep h (rest ∷ [])) ≡ in-place 0 15 ∷ remade 15 (ok there) ∷ declined 15 0 ∷ []
  at-T = (refl , refl) , (refl , refl)

  -- Asked three times at that desk, it is declined three times.
  in-vain : All-pairs λ h h′ → Declines.at-desk (with-credit 29) (says wide (opens h 15 ∷ tell 0 (work 15) ∷ tell 0 one ∷ tell 0 one ∷ tell 0 one ∷ []))
    ≡ in-place 0 15 ∷ remade 15 (ok there) ∷ declined 15 14 ∷ declined 15 14 ∷ declined 15 14 ∷ []
  in-vain = (refl , refl) , (refl , refl)

  -- T for the replay and T for the page: one less is too little, and with that all is there.
  one-less : All-pairs λ h h′ → Declines.at-desk (with-credit 29) (going the-deep h (rest ∷ [])) ≡ in-place 0 15 ∷ remade 15 (ok there) ∷ declined 15 14 ∷ []
  one-less = (refl , refl) , (refl , refl)
  enough : All-pairs λ h h′ → Declines.at-desk (with-credit 30) (going the-deep h (rest ∷ [])) ≡ in-full
  enough = (refl , refl) , (refl , refl)

  -- In two pages the second begins at 17, and that has to be free: 32.
  two-pages : All-pairs λ h h′ → (Declines.at-desk (with-credit 31) (going the-deep h (some ∷ some ∷ []))
                ≡ in-place 0 15 ∷ remade 15 (ok there) ∷ makes 2 (ok (answered (11 ∷ []) 17 cut)) ∷ declined 17 16 ∷ [])
              × (Declines.at-desk (with-credit 32) (going the-deep h (some ∷ some ∷ []))
                ≡ in-place 0 15 ∷ remade 15 (ok there) ∷ makes 2 (ok (answered (11 ∷ []) 17 cut)) ∷ makes 1 (ok (answered [] 18 exhausted)) ∷ [])
  two-pages = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- Where the old search is kept instead, T is enough.
  kept-with-T : All-pairs λ h h′ → Keeps.at-desk (with-credit 15) (going the-deep h (rest ∷ [])) ≡ in-full
  kept-with-T = (refl , refl) , (refl , refl)

  -- The text belongs to its query. Whoever comes with another gets nothing, with much credit too.
  changed-query : All-pairs λ h h′ → Declines.at-desk (with-credit 99) (going the-twin h (rest ∷ [])) ≡ read-and (S.passed (refused Refusal.other-query)) 15 ∷ []
  changed-query = (refl , refl) , (refl , refl)

  -- Three desks, one after another. The first two fail, and what they read and replayed is paid, too. The
  -- fourth isn't opened. The caller says how much each has; none is made because another refused.
  all-tries : All-pairs λ h h′ → Declines.attempts (λ _ → going the-deep h (rest ∷ [])) (with-credit 14 ∷ with-credit 15 ∷ with-credit 30 ∷ with-credit 99 ∷ [])
    ≡ (read-and (S.passed (unfunded 15 14)) 15 ∷ []) ∷ (in-place 0 15 ∷ remade 15 (ok there) ∷ declined 15 0 ∷ []) ∷ in-full ∷ []
  all-tries = (refl , refl) , (refl , refl)
  no-refill : All-pairs λ h h′ → Declines.attempts (λ _ → going the-deep h (rest ∷ [])) (with-credit 14 ∷ []) ≡ (read-and (S.passed (unfunded 15 14)) 15 ∷ []) ∷ []
  no-refill = (refl , refl) , (refl , refl)
