{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA30L, small cases with everything that is said, and all sums, written by hand. The search,
-- the callers and the lines are those of CA29K.Controls.
--
-- The sums stand as they are after each command. When the commands or the room run out, they go on:
-- once after the first word, and once after each last frame.
module CA30L.Controls where

open import Kics.Base
open import CA11F.Machine using (length)
open import CA11J.RoundsStores using (list; compressed) renaming (Keeping to Store)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol; write)
open import Kics.Runtime using (cut; exhausted)
open import CA23D.Controls using (All-pairs)
open import CA23D.Limited using (work; move-to; answered; there; suspended)
open import CA24A.Declining as G using ()
open import CA25I.Desk using (Command; open-text; tell; text-of; close)
open import CA26Q.Desk using (told; closed)
open import CA27I.Controls using (wide; size; one; all-within)
open import CA27Q.Shared as S using ()
open import Saved.Controls using (the-deep)
open import Saved.Header using (as-stored)
open import CA29K.Controls using (frame; last-size; Result; counted; opens; ok; free; remade; makes; in-place; no-more; last)
open import CA29K.Frames using (notice; full)
open import CA29K.Room using (Line; passed; withheld; out-of-room; says)
open import CA30L.Kept
open import CA30L.Compared

open Keeping wide frame notice full public
open Wrong wide frame notice full public

desk : (credit allowance room slots : Nat) → Desk wide
desk C P R S = S.opening-desk wide C P 1000 S with-room R owing 3 and 0

run : (commands credit allowance room slots : Nat) → List (Command wide) → Result
run m C P R S cs = counted (all-lines m (says wide cs) (start C P R 1000 S))

run-by : (Command wide → Desk wide → Served) → (commands credit allowance room slots : Nat) → List (Command wide) → Result
run-by f m C P R S cs = counted (serve-by f m (says wide cs) (desk C P R S))

sums : (commands credit allowance room slots : Nat) → List (Command wide) → List Sums
sums m C P R S cs = books m (says wide cs) (desk C P R S)

-- Three texts that aren't opened, beside two that are: one that is no text, one for more than is free,
-- and one for which there is no slot.
Refused : Store → List (Command wide)
Refused h = opens h 8 ∷ open-text 60 as-stored the-deep h (write (7 ∷ [])) ∷ opens h 15 ∷ opens h 0 ∷ opens h 0 ∷ close 0 ∷ close 0 ∷ text-of 0 ∷ []

-- From 8 to 12 the text grows by one symbol, from 40 with its frame to 41.
Grows : List (Command wide)
Grows = opens list 8 ∷ tell 0 (work 9) ∷ tell 0 (all-within 4) ∷ text-of 0 ∷ []

-- Two searches in turn. The first moves, and a page of the second isn't sent.
Turns : Store → Store → List (Command wide)
Turns h h′ = opens h 8 ∷ opens h′ 6 ∷ tell 1 (work 9) ∷ tell 0 (work 9) ∷ tell 1 (all-within 99) ∷ tell 0 (move-to h′) ∷ tell 1 one ∷ text-of 0 ∷ []

-- There is a slot for the second, but no room. When the first is closed there are both.
Again : List (Command wide)
Again = opens list 8 ∷ opens list 8 ∷ close 0 ∷ opens list 8 ∷ close 1 ∷ []

opaque
  unfolding more-counted more-countedᶜ from-list

  -- With all of the old sum and one more left, the page is
  -- sent. Then all of the room is used.
  grows : (run 3 8 4 (21 + last-size 0 12) 1 Grows ≡ ((in-place 0 8 ∷ remade 8 (ok there) ∷ makes 4 (ok (answered [] 12 cut)) ∷ no-more ∷ last 0 0 12 ∷ []) , 21 + last-size 0 12))
    × (sums 3 8 4 (21 + last-size 0 12) 1 Grows ≡ owing (3 + last-size 0 8) 8 ∷ owing (3 + last-size 0 8) 0 ∷ owing (4 + last-size 0 8) 0 ∷ owing (last-size 0 12) 0 ∷ owing 0 0 ∷ [])
  grows = refl , refl

  -- With just the old sum left beside the reply, it isn't sent, and the sums are the old ones.
  grows-short : (run 3 8 4 (20 + last-size 0 12) 1 Grows ≡ ((in-place 0 8 ∷ remade 8 (ok there) ∷ makes 4 withheld ∷ no-more ∷ last 0 0 8 ∷ []) , 14 + last-size 0 8))
    × (sums 3 8 4 (20 + last-size 0 12) 1 Grows ≡ owing (3 + last-size 0 8) 8 ∷ owing (3 + last-size 0 8) 0 ∷ owing (3 + last-size 0 8) 0 ∷ owing (last-size 0 8) 0 ∷ owing 0 0 ∷ [])
  grows-short = refl , refl

  -- What isn't opened changes nothing. Then the first search is closed, and nobody has its name.
  refused-texts : All-pairs λ h _ → sums 7 12 0 999 2 (Refused h)
    ≡ owing (3 + last-size 0 8) 8 ∷ owing (3 + last-size 0 8) 8 ∷ owing (3 + last-size 0 8) 8 ∷ owing (3 + (last-size 0 8 + last-size 1 0)) 8 ∷ owing (3 + (last-size 0 8 + last-size 1 0)) 8
      ∷ owing (3 + last-size 1 0) 0 ∷ owing (3 + last-size 1 0) 0 ∷ owing (last-size 1 0) 0 ∷ owing 0 0 ∷ []
  refused-texts = (refl , refl) , (refl , refl)

  -- The second opening is withheld, and both sums are those from before it.
  withheld-opening : sums 4 99 0 (22 + last-size 0 8) 2 Again
    ≡ owing (3 + last-size 0 8) 8 ∷ owing (3 + last-size 0 8) 8 ∷ owing 3 0 ∷ owing (3 + last-size 1 8) 8 ∷ owing (last-size 1 8) 8 ∷ owing 0 0 ∷ []
  withheld-opening = refl

  -- Two searches in turn, with a page that is withheld and a move, until the commands end. The 8 that
  -- the first still needs are paid by its last replay.
  turns : All-pairs λ h h′ → sums 7 22 99 (38 + (last-size 0 8 + last-size 1 6)) 2 (Turns h h′)
    ≡ owing (3 + last-size 0 8) 8 ∷ owing (3 + (last-size 0 8 + last-size 1 6)) 14 ∷ owing (3 + (last-size 0 8 + last-size 1 6)) 8 ∷ owing (3 + (last-size 0 8 + last-size 1 6)) 0
      ∷ owing (3 + (last-size 0 8 + last-size 1 6)) 0 ∷ owing (3 + (last-size 0 8 + last-size 1 6)) 8 ∷ owing (3 + (last-size 0 8 + last-size 1 8)) 8
      ∷ owing (last-size 0 8 + last-size 1 8) 8 ∷ owing (last-size 0 8) 8 ∷ owing 0 0 ∷ []
  turns = (refl , refl) , (refl , refl)

  -- The room ends before the commands, and the last frames come at once.
  room-ends : All-pairs λ h _ → sums 9 8 9 (11 + last-size 0 8) 1 (opens h 8 ∷ tell 0 (work 9) ∷ tell 0 one ∷ []) ≡ owing (3 + last-size 0 8) 8 ∷ owing (last-size 0 8) 8 ∷ owing 0 0 ∷ []
  room-ends = (refl , refl) , (refl , refl)

  -- A desk that doesn't notice the growth sends one symbol more than there is room for.
  growth-unnoticed : run-by unnoticed 3 8 4 (20 + last-size 0 12) 1 Grows ≡ ((in-place 0 8 ∷ remade 8 (ok there) ∷ makes 4 (ok (answered [] 12 cut)) ∷ no-more ∷ last 0 0 12 ∷ []) , 21 + last-size 0 12)
  growth-unnoticed = refl

  -- A desk that doesn't come back to the old sums still keeps room for the search that wasn't opened.
  -- Then it thinks that no command can be answered. The right one opens another when there is a slot.
  not-returned : run-by unreturned 4 99 0 (22 + last-size 0 8) 2 Again ≡ ((in-place 0 8 ∷ (withheld , (0 , (0 , size 8))) ∷ free out-of-room ∷ last 0 8 8 ∷ []) , 12 + last-size 0 8)
  not-returned = refl
  returned : run 4 99 0 (22 + last-size 0 8) 2 Again
    ≡ ((in-place 0 8 ∷ (withheld , (0 , (0 , size 8))) ∷ free (passed (S.passed closed)) ∷ in-place 1 8 ∷ no-more ∷ last 1 8 8 ∷ []) , 22 + last-size 1 8)
  returned = refl
