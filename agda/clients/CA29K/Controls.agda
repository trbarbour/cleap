{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29K, small cases with everything that is said written by hand. The search is CA27I's
-- `wide`: 18 transitions, with the answers 2, 12, 1 and 11 after 6, 8, 15 and 17 of them. A room is
-- given as what is written there and what the last frames need (`last-size`, and 3 for the word
-- before them). Beside what is shown stand the transitions made again, the new ones that were
-- tried, and the symbols read, and after all lines the number of symbols sent.
module CA29K.Controls where

open import Kics.Base
open import Kics.Runtime using (cut)
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol; read)
open import CA23D.Controls using (All-pairs)
open import CA23D.Limited using (work; page; move-to; answered; there; suspended)
open import CA24A.Declining using () renaming (passed to by-guard)
open import CA25I.Desk using (Command; open-text; tell; text-of; close)
open import CA26Q.Desk using (told; opened; out-of-commands)
open import CA27I.Controls using (wide; text; size; one; all-within)
open import CA27Q.Shared as S using (its-text; wrong-number; out-of-pages; at-the-end)
open import Saved.Controls using (the-deep; Small)
open import Saved.Header using (as-stored)
open import CA29K.Room
open import CA29K.Frames as W using (notice; full)
open import CA29K.Compared

frame : S.Seen wide → List Symbol
frame = W.frame wide λ n → n ∷ []

open Sending wide frame notice full
open Wrong wide frame notice full

last-size : (name number : Nat) → Nat
last-size n T = length (frame (at-the-end n (its-text (text T))))

-- What is shown, and how many symbols it takes.
Result : Set
Result = List (Line wide) × Nat

counted : List (Line wide) → Result
counted ls = ls , length (sent ls)

run : (commands credit allowance room slots : Nat) → List (Command wide) → Result
run m C P R S cs = counted (all-lines m (says wide cs) (start C P R 1000 S))

run-by : (Command wide → Desk wide → Served) → (commands allowance room : Nat) → List (Command wide) → Result
run-by f m P R cs = counted (serve-by f m (says wide cs) (S.opening-desk wide 99 P 1000 9 with-room R))

opens : Keeping → Nat → Command wide
opens h T = open-text 60 as-stored the-deep h (text T)

ok : _ → Shows wide
ok o = passed (S.passed (told (by-guard o)))

free : Shows wide → Line wide
free o = o , (0 , (0 , 0))

remade makes : Nat → Shows wide → Line wide
remade n o = o , (n , (0 , 0))
makes n o = o , (0 , (n , 0))

in-place : (name number : Nat) → Line wide
in-place n T = passed (S.passed (opened n T)) , (0 , (0 , size T))

no-more : Line wide
no-more = free (passed (S.passed out-of-commands))

last : (name replayed number : Nat) → Line wide
last n m T = remade m (passed (at-the-end n (its-text (text T))))

-- What the callers ask for. The last command of each is one too many.
Moves : Keeping → Keeping → List (Command wide)
Moves h h′ = opens h 8 ∷ tell 0 (work 9) ∷ tell 0 one ∷ tell 0 (move-to h′) ∷ tell 0 (work 99) ∷ []

Two : Keeping → Keeping → List (Command wide)
Two h h′ = opens h 0 ∷ opens h′ 0 ∷ tell 0 one ∷ tell 0 one ∷ tell 1 one ∷ text-of 1 ∷ []

Grows : List (Command wide)
Grows = opens list 8 ∷ tell 0 (work 9) ∷ tell 0 (all-within 2) ∷ text-of 0 ∷ []

Tries : List (Command wide)
Tries = opens list 8 ∷ tell 0 (work 9) ∷ tell 0 (all-within 99) ∷ tell 0 (all-within 99) ∷ tell 0 (all-within 99) ∷ text-of 0 ∷ []

opaque
  unfolding more-counted more-countedᶜ from-list

  -- Two searches at 0. The first makes two pages, and then the page of the second is one symbol
  -- too long. Its 6 transitions stay charged, and it has its text at 0 all the same. The room is
  -- used up to the last symbol when all fits.
  competing : All-pairs λ h h′ → run 5 0 99 (48 + (last-size 0 8 + last-size 1 6)) 2 (Two h h′)
    ≡ ((in-place 0 0 ∷ in-place 1 0 ∷ makes 6 (ok (answered (2 ∷ []) 6 cut)) ∷ makes 2 (ok (answered (12 ∷ []) 8 cut)) ∷ makes 6 (ok (answered (2 ∷ []) 6 cut))
         ∷ no-more ∷ last 1 0 6 ∷ last 0 0 8 ∷ [])
      , 48 + (last-size 0 8 + last-size 1 6))
  competing = (refl , refl) , (refl , refl)

  -- With one less the page of the second search doesn't come. Its 6 transitions stay charged, and
  -- its text is for 0. The pages of the first have used the room, but none of that text.
  competing-short : All-pairs λ h h′ → run 5 0 99 (47 + (last-size 0 8 + last-size 1 6)) 2 (Two h h′)
    ≡ ((in-place 0 0 ∷ in-place 1 0 ∷ makes 6 (ok (answered (2 ∷ []) 6 cut)) ∷ makes 2 (ok (answered (12 ∷ []) 8 cut)) ∷ makes 6 withheld
         ∷ no-more ∷ last 1 0 0 ∷ last 0 0 8 ∷ [])
      , 40 + (last-size 0 8 + last-size 1 0))
  competing-short = (refl , refl) , (refl , refl)

  -- The last command is a move. Its replay of 15 is made at the end, from its reservation.
  final-move : All-pairs λ h h′ → run 4 23 99 (28 + last-size 0 15) 1 (Moves h h′)
    ≡ ((in-place 0 8 ∷ remade 8 (ok there) ∷ makes 7 (ok (answered (1 ∷ []) 15 cut)) ∷ free (ok (suspended 15)) ∷ no-more ∷ last 0 15 15 ∷ []) , 28 + last-size 0 15)
  final-move = (refl , refl) , (refl , refl)

  -- With one less the word for it is a notice, but the move is made: only pages and openings are
  -- undone.
  final-move-short : All-pairs λ h h′ → run 4 23 99 (27 + last-size 0 15) 1 (Moves h h′)
    ≡ ((in-place 0 8 ∷ remade 8 (ok there) ∷ makes 7 (ok (answered (1 ∷ []) 15 cut)) ∷ free withheld ∷ no-more ∷ last 0 15 15 ∷ []) , 25 + last-size 0 15)
  final-move-short = (refl , refl) , (refl , refl)

  -- The number 19 is past the end. This is found by the last replay, after 18, and the other
  -- search has its text.
  overrun : All-pairs λ h h′ → run 2 27 0 (18 + (last-size 0 8 + last-size 1 19)) 2 (opens h 8 ∷ opens h′ 19 ∷ text-of 0 ∷ [])
    ≡ ((in-place 0 8 ∷ in-place 1 19 ∷ no-more ∷ remade 18 (passed (at-the-end 1 wrong-number)) ∷ last 0 8 8 ∷ []) , 23 + last-size 0 8)
  overrun = (refl , refl) , (refl , refl)

  -- From 8 to 10 the text grows. An empty page of 2 fits with that, and one symbol less is too few.
  grows : run 3 8 5 (21 + last-size 0 10) 1 Grows ≡ ((in-place 0 8 ∷ remade 8 (ok there) ∷ makes 2 (ok (answered [] 10 cut)) ∷ no-more ∷ last 0 0 10 ∷ []) , 21 + last-size 0 10)
  grows = refl
  grows-short : run 3 8 5 (20 + last-size 0 10) 1 Grows ≡ ((in-place 0 8 ∷ remade 8 (ok there) ∷ makes 2 withheld ∷ no-more ∷ last 0 0 8 ∷ []) , 14 + last-size 0 8)
  grows-short = refl

  -- Tries again and again: 17 pay for a page of 10 and for 7 of the next one, and none fits.
  tries : run 5 8 17 (24 + last-size 0 8) 1 Tries
    ≡ ((in-place 0 8 ∷ remade 8 (ok there) ∷ makes 10 withheld ∷ makes 7 withheld ∷ free (passed (out-of-pages [] 8)) ∷ no-more ∷ last 0 0 8 ∷ []) , 24 + last-size 0 8)
  tries = refl

  -- A second opening, whose last frame doesn't fit beside that of the first. No name is given, and
  -- its text is paid for. When the first is closed there is room, and the next name is 1.
  no-room-for-two : run 4 99 0 (22 + last-size 0 8) 2 (opens list 8 ∷ opens list 8 ∷ close 0 ∷ opens list 8 ∷ close 1 ∷ [])
    ≡ ((in-place 0 8 ∷ (withheld , (0 , (0 , size 8))) ∷ free (passed (S.passed CA26Q.Desk.closed)) ∷ in-place 1 8 ∷ no-more ∷ last 1 8 8 ∷ []) , 22 + last-size 1 8)
  no-room-for-two = refl

  -- A text that was asked for doesn't fit beside the last frame. It comes there.
  asked-text : run 2 8 0 (12 + last-size 0 8) 1 (opens list 8 ∷ tell 0 (work 9) ∷ text-of 0 ∷ []) ≡ ((in-place 0 8 ∷ remade 8 (ok there) ∷ no-more ∷ last 0 0 8 ∷ []) , 12 + last-size 0 8)
  asked-text = refl
  asked-short : run 3 8 0 (14 + last-size 0 8) 1 (opens list 8 ∷ tell 0 (work 9) ∷ text-of 0 ∷ text-of 0 ∷ [])
    ≡ ((in-place 0 8 ∷ remade 8 (ok there) ∷ free withheld ∷ no-more ∷ last 0 0 8 ∷ []) , 14 + last-size 0 8)
  asked-short = refl

  -- No notice fits any more. The command isn't taken, and the last frames come at once.
  room-ends : All-pairs λ h _ → run 9 8 9 (11 + last-size 0 8) 1 (opens h 8 ∷ tell 0 (work 9) ∷ tell 0 one ∷ [])
    ≡ ((in-place 0 8 ∷ free out-of-room ∷ last 0 8 8 ∷ []) , 10 + last-size 0 8)
  room-ends = (refl , refl) , (refl , refl)

  -- Desks with next to no room. With 3 there is only the word that ends all. With 2 no desk is
  -- opened, and a notice says so. With less there is silence.
  small-rooms : (run 9 9 9 3 9 (opens list 8 ∷ []) ≡ (free out-of-room ∷ [] , 3)) × ((run 0 9 9 3 9 (opens list 8 ∷ []) ≡ (no-more ∷ [] , 3))
    × ((run 9 9 9 2 9 (opens list 8 ∷ []) ≡ (free withheld ∷ [] , 2)) × (run 9 9 9 1 9 (opens list 8 ∷ []) ≡ ([] , 0))))
  small-rooms = refl , (refl , (refl , refl))

  -- The desks that are wrong on purpose. The first gives the room of the last frames to whoever comes
  -- first: with 25 it sends both texts, which nobody has room for. The right one opens nothing.
  nothing-kept : (run-by first-come 2 0 25 (opens list 0 ∷ opens list 0 ∷ close 0 ∷ []) ≡ ((in-place 0 0 ∷ in-place 1 0 ∷ no-more ∷ last 1 0 0 ∷ last 0 0 0 ∷ []) , 17 + (last-size 1 0 + last-size 0 0)))
    × (run-by serve-one 2 0 25 (opens list 0 ∷ opens list 0 ∷ close 0 ∷ []) ≡ (((withheld , (0 , (0 , size 0))) ∷ (withheld , (0 , (0 , size 0))) ∷ no-more ∷ []) , 7))
  nothing-kept = refl , refl

  -- The second forgets that a text grows, and sends one symbol more than there is room for.
  growth-forgotten : run-by as-it-was 3 5 (20 + last-size 0 10) Grows ≡ ((in-place 0 8 ∷ remade 8 (ok there) ∷ makes 2 (ok (answered [] 10 cut)) ∷ no-more ∷ last 0 0 10 ∷ []) , 21 + last-size 0 10)
  growth-forgotten = refl

  -- The third pays back what wasn't sent. An allowance of 17 pays for 30.
  paid-back : run-by refunding 5 17 (24 + last-size 0 8) Tries
    ≡ ((in-place 0 8 ∷ remade 8 (ok there) ∷ makes 10 withheld ∷ makes 10 withheld ∷ makes 10 withheld ∷ no-more ∷ last 0 0 8 ∷ []) , 18 + last-size 0 8)
  paid-back = refl
