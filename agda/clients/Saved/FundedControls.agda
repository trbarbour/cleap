{-# OPTIONS --safe --cubical-compatible #-}

-- Saved searches with a credit, as a client uses them: of the interface only Saved.Funded and
-- Saved.Header are imported. The search `the-deep` has the answers 2 and 1 after 3 and 8 of its 9
-- transitions. All that is seen is written by hand, with its charge, and then the text to store.
module Saved.FundedControls where

open import Kics.Base
open import Kics.Runtime using (exhausted; cut)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA23D.Controls using (All-pairs)
open import Saved.Controls using (small; the-deep; mine; twins)
open import Saved.Funded
open import Saved.Header using (Refusal; as-stored; save; other-query)

data Told : Set where
  text-refused : Refusal → Told
  saw          : List (Seen Nat × Nat) → Maybe (List Symbol) → Told

on : List Event → Funded small the-deep → Told
on-then : List Event → Seen Nat → Nat → Told → Told
on []       r = saw [] (text-of small r)
on (e ∷ es) r = by (handle small e r)
  where
  by : Handled small the-deep → Told
  by (o charging n and r) = on-then es o n (on es r)
on-then es o n (saw os t)       = saw ((o , n) ∷ os) t
on-then es o n (text-refused w) = text-refused w

ask : (credit : Nat) → Keeping → List Symbol → List Event → Told
ask C h text es = by (open-funded small C 60 as-stored the-deep h text)
  where
  by : Opened small the-deep → Told
  by (refused why) = text-refused why
  by (opened r)    = on es r

one : Event
one = page (1 answers-within 99)

opaque
  unfolding more-counted more-countedᶜ from-list

  -- The least credit: one replay, in two calls. The move isn't covered, and the page comes.
  least : All-pairs λ h h′ → ask 3 h (save mine 1 3) (work 2 ∷ work 9 ∷ move-to h′ ∷ one ∷ [])
        ≡ saw ((passed (suspended 1) , 2) ∷ (passed there , 1) ∷ (declined 3 0 , 0) ∷ (passed (answered (1 ∷ []) 8 cut) , 0) ∷ []) (just (save mine 1 8))
  least = (refl , refl) , (refl , refl)

  -- Twice the number: the move is made, and the text is stored after it.
  a-move : All-pairs λ h h′ → ask 6 h (save mine 1 3) (work 9 ∷ move-to h′ ∷ work 9 ∷ one ∷ one ∷ [])
         ≡ saw ((passed there , 3) ∷ (passed (suspended 3) , 0) ∷ (passed there , 3) ∷ (passed (answered (1 ∷ []) 8 cut) , 0) ∷ (passed (answered [] 9 exhausted) , 0) ∷ []) (just (save mine 1 9))
  a-move = (refl , refl) , (refl , refl)

  -- Too little credit, and a number past the end. There is no text, and only the second is a verdict.
  too-little : ask 2 list (save mine 1 3) (work 9 ∷ []) ≡ saw ((passed (out-of-credit 1) , 2) ∷ []) nothing
  too-little = refl
  overrun : ask 20 list (save mine 1 10) (work 99 ∷ []) ≡ saw ((passed no-such-number , 9) ∷ []) nothing
  overrun = refl

  -- A text for another query is refused as by Saved.Opening, with any credit.
  another : (C : Nat) → ask C list (save twins 1 3) (work 9 ∷ []) ≡ text-refused other-query
  another C = refl
