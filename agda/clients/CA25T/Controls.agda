{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25T, small texts, with everything seen written by hand. The query `the-deep` of
-- Saved.Controls has 9 transitions, with the answers 2 and 1 after 3 and 8 of them, if the
-- first limit is 1. Beside what is seen stands the charge, and at the end the text to store.
module CA25T.Controls where

open import Kics.Base
open import Kics.Runtime using (exhausted; cut)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA23D.Controls using (All-pairs; one)
open import CA23D.Limited hiding (refused)
open import CA24A.Declining using (Seen; passed; declined)
open import CA24O.Opening using (Funded; Opened; open-funded; refused; opened; text-of)
import CA24O.Right as F
open import Saved.Controls using (small; the-deep; mine; twins)
open import Saved.Header using (First; as-stored; exactly; Refusal; save; damaged; malformed; too-long; other-query; other-first)
open import CA25T.Opening
open import CA25T.Compared
open import CA25T.Right using (after)

Shows : Set
Shows = List (Seen Nat × Nat) × Maybe (List Symbol)

data Told : Set where
  text-refused : Refusal → Told
  saw          : Shows → Told

told-by : (Funded small the-deep → Shows) → Opened small the-deep → Told
told-by f (refused why) = text-refused why
told-by f (opened r)    = saw (f r)

ask : (credit : Nat) → First → Keeping → (number : Nat) → List Event → Told
ask C w h T es = told-by (λ r → see small es r , text-of small (after small es r)) (open-funded small C 60 w the-deep h (save mine 1 T))

stored : Nat → Maybe (List Symbol)
stored T = just (save mine 1 T)

-- Both policies for the first limit.
Both : (First → Set) → Set
Both P = P as-stored × P (exactly 1)

opaque
  unfolding more-counted more-countedᶜ from-list

  -- The credit covers one replay of the text's number 3, and not the next move. That move is
  -- declined, the page comes, and the search can still be stored, from the number of then.
  One-replay : First → Keeping → Keeping → Set
  One-replay w h h′ = ask 5 w h 3 (work 9 ∷ move-to h′ ∷ one ∷ move-to h′ ∷ one ∷ [])
    ≡ saw ((passed there , 3) ∷ (declined 3 2 , 0) ∷ (passed (answered (1 ∷ []) 8 cut) , 0) ∷ (declined 8 2 , 0) ∷ (passed (answered [] 9 exhausted) , 0) ∷ [] , stored 9)
  one-replay : Both λ w → All-pairs (One-replay w)
  one-replay = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- CA24O on the same text and events: the first move loses the search, and nothing can be stored.
  unguarded : List Event → (C T : Nat) → List (Shown Nat × Nat) × Maybe (List Symbol)
  unguarded es C T = by (open-funded small C 60 as-stored the-deep list (save mine 1 T))
    where
    by : Opened small the-deep → List (Shown Nat × Nat) × Maybe (List Symbol)
    by (refused _) = [] , nothing
    by (opened r)  = F.shows small es r , text-of small (F.after small es r)
  lost : unguarded (work 9 ∷ move-to list ∷ work 9 ∷ one ∷ []) 5 3 ≡ ((there , 3) ∷ (suspended 3 , 0) ∷ (out-of-credit 1 , 2) ∷ (out-of-credit 1 , 0) ∷ [] , nothing)
  lost = refl

  -- Just enough for the move too: it is made, and comes back.
  exact : All-pairs λ h h′ → ask 6 as-stored h 3 (work 9 ∷ move-to h′ ∷ work 9 ∷ move-to h ∷ one ∷ [])
    ≡ saw ((passed there , 3) ∷ (passed (suspended 3) , 0) ∷ (passed there , 3) ∷ (declined 3 0 , 0) ∷ (passed (answered (1 ∷ []) 8 cut) , 0) ∷ [] , stored 8)
  exact = (refl , refl) , (refl , refl)

  -- A second move during the replay, the case for the rule `while-able`. After 3 and 2 of 7
  -- there are 2 left. They cover the 1 that is missing, and not another 3.
  during : ask 7 as-stored list 3 (work 9 ∷ move-to compressed ∷ work 2 ∷ move-to list ∷ work 9 ∷ one ∷ [])
    ≡ saw ((passed there , 3) ∷ (passed (suspended 3) , 0) ∷ (passed (suspended 1) , 2) ∷ (declined 3 2 , 0) ∷ (passed there , 1) ∷ (passed (answered (1 ∷ []) 8 cut) , 0) ∷ [] , stored 8)
  during = refl

  -- The number 10, one past the end, with CA23D's credit of 12. The move is declined, and one
  -- more transition refuses the number. `declined` wasn't that refusal. Nothing is stored.
  overrun : All-pairs λ h h′ → ask 12 as-stored h 10 (work 8 ∷ move-to h′ ∷ work 1 ∷ move-to h′ ∷ [])
    ≡ saw ((passed (suspended 2) , 8) ∷ (declined 10 4 , 0) ∷ (passed no-such-number , 1) ∷ (passed no-such-number , 0) ∷ [] , nothing)
  overrun = (refl , refl) , (refl , refl)

  -- Refusals of the text come first, with Saved's reasons, whatever the credit.
  by-the-text : (C : Nat) → let judged = λ limit w text → told-by (λ r → see small (move-to list ∷ []) r , nothing) (open-funded small C limit w the-deep list text) in
    (judged 60 as-stored [] ≡ text-refused malformed) × ((judged 60 as-stored (save twins 1 3) ≡ text-refused other-query)
    × ((judged 60 (exactly 2) (save mine 1 3) ≡ text-refused other-first) × (judged 9 as-stored (save mine 1 3) ≡ text-refused too-long)))
  by-the-text C = refl , (refl , (refl , refl))

  -- The guard is about what a move could cost. If nothing is asked after it, CA24O makes the
  -- move for nothing, and this one declines it all the same.
  careful : (ask 3 as-stored list 3 (work 9 ∷ move-to list ∷ []) ≡ saw ((passed there , 3) ∷ (declined 3 0 , 0) ∷ [] , stored 3))
          × (unguarded (work 9 ∷ move-to list ∷ []) 3 3 ≡ ((there , 3) ∷ (out-of-credit 3 , 0) ∷ [] , nothing))
  careful = refl , refl

  -- Wrong on purpose: compared with the number in the text, after a page. 5 cover 3, not 8.
  a-page : List Event
  a-page = work 9 ∷ one ∷ move-to compressed ∷ work 9 ∷ []
  stale-number : told-by (λ r → see-stale small 3 a-page r , nothing) (open-funded small 8 60 as-stored the-deep list (save mine 1 3))
    ≡ saw ((passed there , 3) ∷ (passed (answered (1 ∷ []) 8 cut) , 0) ∷ (passed (suspended 8) , 0) ∷ (passed (out-of-credit 3) , 5) ∷ [] , nothing)
  stale-number = refl
  right-number : ask 8 as-stored list 3 a-page
    ≡ saw ((passed there , 3) ∷ (passed (answered (1 ∷ []) 8 cut) , 0) ∷ (declined 8 5 , 0) ∷ (passed there , 0) ∷ [] , stored 8)
  right-number = refl
