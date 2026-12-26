{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24O, small texts, with everything shown written by hand. The query `the-deep` of
-- Saved.Controls has 9 transitions, with the answers 2 and 1 after 3 and 8 of them, if the
-- first limit is 1. Beside what is shown stands the charge.
module CA24O.Controls where

open import Kics.Base
open import Kics.Runtime using (exhausted; cut)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA23D.Controls using (All-pairs; one)
open import CA23D.Limited hiding (refused)
open import Saved.Controls using (small; the-deep; mine; twins; from-number-of)
open import Saved.Header using (First; as-stored; exactly; Refusal; save; damaged; malformed; too-long; other-query; other-first)
open import CA24O.Opening
open import CA24O.Right using (shows; needs; after)

-- What the caller of `the-deep` sees: a refusal of the text, or each event with its charge.
data Told : Set where
  text-refused : Refusal → Told
  showed       : List (Shown Nat × Nat) → Told

told-by : Opened small the-deep → List Event → Told
told-by (refused why) es = text-refused why
told-by (opened r)    es = showed (shows small es r)

ask : (credit : Nat) → First → Keeping → List Symbol → List Event → Told
ask C w h text = told-by (open-funded small C 60 w the-deep h text)

-- Both policies for the first limit.
Both : (First → Set) → Set
Both P = P as-stored × P (exactly 1)

opaque
  unfolding more-counted more-countedᶜ from-list

  -- The nine steps: a text with the right check number and the number 10, one too many. Eight
  -- transitions and a move, twice, and nine. A credit of 25 is enough for the verdict.
  Nine : First → Keeping → Keeping → Set
  Nine w h h′ = ask 25 w h (save mine 1 10) (work 8 ∷ move-to h′ ∷ work 8 ∷ move-to h ∷ work 8 ∷ work 1 ∷ one ∷ [])
    ≡ showed ((suspended 2 , 8) ∷ (suspended 10 , 0) ∷ (suspended 2 , 8) ∷ (suspended 10 , 0) ∷ (suspended 2 , 8) ∷ (no-such-number , 1) ∷ (no-such-number , 0) ∷ [])
  nine : Both λ w → All-pairs (Nine w)
  nine = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- With 12 the second replay stops after four. That is no verdict, and no page comes.
  Twelve : First → Keeping → Keeping → Set
  Twelve w h h′ = ask 12 w h (save mine 1 10) (work 8 ∷ move-to h′ ∷ work 8 ∷ move-to h ∷ work 8 ∷ one ∷ [])
    ≡ showed ((suspended 2 , 8) ∷ (suspended 10 , 0) ∷ (out-of-credit 6 , 4) ∷ (out-of-credit 10 , 0) ∷ (out-of-credit 10 , 0) ∷ (out-of-credit 10 , 0) ∷ [])
  twelve : Both λ w → All-pairs (Twelve w)
  twelve = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- The number 9, which the search has, with the same credit and events, looks the same but
  -- for what is missing. Without the moves it is reached.
  its-neighbour : Both λ w → (ask 12 w list (save mine 1 9) (work 8 ∷ move-to list ∷ work 8 ∷ []) ≡ showed ((suspended 1 , 8) ∷ (suspended 9 , 0) ∷ (out-of-credit 5 , 4) ∷ []))
                           × (ask 12 w list (save mine 1 9) (work 8 ∷ work 8 ∷ one ∷ []) ≡ showed ((suspended 1 , 8) ∷ (there , 1) ∷ (answered [] 9 exhausted , 0) ∷ []))
  its-neighbour = (refl , refl) , (refl , refl)

  -- Four different things: refused by the text, still checked, no credit, no such number.
  four-verdicts : (ask 9 as-stored list (save mine 1 10 ++ save mine 1 10) [] ≡ text-refused too-long)
                × ((ask 9 as-stored list (save mine 1 10) (work 8 ∷ []) ≡ showed ((suspended 2 , 8) ∷ []))
                × ((ask 8 as-stored list (save mine 1 10) (work 8 ∷ []) ≡ showed ((out-of-credit 2 , 8) ∷ []))
                × (ask 9 as-stored list (save mine 1 10) (work 9 ∷ []) ≡ showed ((no-such-number , 9) ∷ []))))
  four-verdicts = refl , (refl , (refl , refl))

  -- Whatever the credit, the text is judged first, and by the caller's policy.
  by-the-text : (C : Nat) → (ask C as-stored list [] (work 9 ∷ []) ≡ text-refused malformed)
              × ((ask C as-stored list (save twins 1 3) (work 9 ∷ []) ≡ text-refused other-query)
              × (ask C (exactly 2) list (save mine 1 3) (work 9 ∷ []) ≡ text-refused other-first))
  by-the-text C = refl , (refl , refl)

  -- Moves in the middle of a check: 2, 3 and 3 transitions are replayed. A credit of 8 shows
  -- what Saved shows (Saved.Controls.moves), and one of 7 stops just before the page.
  moving : List Event
  moving = work 2 ∷ move-to compressed ∷ work 9 ∷ move-to list ∷ move-to compressed ∷ work 9 ∷ one ∷ []
  with-eight : Both λ w → ask 8 w list (save mine 1 3) moving
    ≡ showed ((suspended 1 , 2) ∷ (suspended 3 , 0) ∷ (there , 3) ∷ (suspended 3 , 0) ∷ (suspended 3 , 0) ∷ (there , 3) ∷ (answered (1 ∷ []) 8 cut , 0) ∷ [])
  with-eight = refl , refl
  with-seven : Both λ w → ask 7 w list (save mine 1 3) moving
    ≡ showed ((suspended 1 , 2) ∷ (suspended 3 , 0) ∷ (there , 3) ∷ (suspended 3 , 0) ∷ (suspended 3 , 0) ∷ (out-of-credit 1 , 2) ∷ (out-of-credit 1 , 0) ∷ [])
  with-seven = refl , refl
  eight-is-needed : needs small moving (from-number-of 3) ≡ 8
  eight-is-needed = refl

  -- Stored again after a page, from the number of then. Nothing during a replay.
  stored-again : Opened small the-deep → List Event → Maybe (List Symbol)
  stored-again (refused _) es = nothing
  stored-again (opened r)  es = text-of small (after small es r)
  again : (stored-again (open-funded small 3 60 as-stored the-deep compressed (save mine 1 3)) (work 3 ∷ one ∷ []) ≡ just (save mine 1 8))
        × (stored-again (open-funded small 3 60 as-stored the-deep compressed (save mine 1 3)) (work 2 ∷ one ∷ []) ≡ nothing)
  again = refl , refl

  -- The text of the very beginning needs no credit.
  from-zero : ask 0 as-stored list (save mine 1 0) (one ∷ []) ≡ showed ((answered (2 ∷ []) 3 cut , 0) ∷ [])
  from-zero = refl
