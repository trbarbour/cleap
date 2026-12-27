{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28R, small cases with everything that is said written by hand. The search is CA27I's
-- `wide`: 18 transitions, with the answers 2, 12, 1 and 11 after 6, 8, 15 and 17 of them. Rooms are
-- given as what is written there and the text that has to follow. A line shows a reply, the
-- transitions made again, and the new ones that were tried.
module CA28R.Controls where

open import Kics.Base
open import Kics.Runtime using (cut)
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol; read; d1)
open import CA23D.Controls using (All-pairs)
open import CA26H.Paged as P using (out-of-pages)
open import CA27I.Controls using (wide; text; size; one; all-within)
open import Saved.Controls using (the-deep; Small)
open import Saved.Funded using (Event; work; page; move-to; answered; there; out-of-credit)
open import Saved.Header using (as-stored)
open import CA28R.Session
open import CA28R.Frames as W using (notice)
open import CA28R.Compared
open import CA28R.Right using (after; allowance-in)

frame : Shows Nat → List Symbol
frame = W.frame λ n → n ∷ []

open Sending wide frame notice
open Whole wide frame notice (W.closing wide)

-- What is told; how many symbols are sent, the text with them; that text; the allowance left.
data Told : Set where
  not-opened : Closed wide → Told
  saw : List Line → (sent : Nat) → (last : List Symbol) → (left : Nat) → Told

told-by : List Event → Opened wide the-deep → Told
told-by es (closed why) = not-opened why
told-by es (opened s)   = let s′ = after wide frame notice es s in saw (see es s) (length (output es s)) (last-text s′) (allowance-in wide s′)

ask : (credit allowance room : Nat) → Keeping → (number : Nat) → List Event → Told
ask C P R h T es = told-by es (open-session wide C P R 60 as-stored the-deep h (text T))

ok : _ → Reply wide
ok o = given (shown (P.passed o))

more : Nat → _ → Reply wide
more n vs = given (shown (out-of-pages vs n))

-- A client by its lines and its text, as numbers.
lines-by : ({q : Small} → Event → Session wide q → Sent q) → (allowance room : Nat) → List Event → List Line × List Nat
lines-by f P R es = by (open-session wide 99 P R 60 as-stored the-deep list (text 8))
  where
  by : Opened wide the-deep → List Line × List Nat
  by (closed _) = [] , []
  by (opened s) = see-by wide frame notice f es s , read (output-by wide frame notice f es s)

sent-for : (room : Nat) → List Symbol → List Nat
sent-for R s = read (all-output R (one ∷ []) (open-session wide 99 99 R 60 as-stored the-deep list s))

opaque
  unfolding more-counted more-countedᶜ from-list

  -- Ready at 8, and a page with the answer 1, at 15. All fits by one symbol, and then it doesn't.
  -- The text is for 8 again, and the 7 transitions are gone from the allowance all the same.
  fits : All-pairs λ h _ → ask 8 20 (13 + size 15) h 8 (work 9 ∷ one ∷ [])
       ≡ saw ((ok there , (8 , 0)) ∷ (ok (answered (1 ∷ []) 15 cut) , (0 , 7)) ∷ []) (13 + size 15) (text 15) 13
  fits = (refl , refl) , (refl , refl)
  doesn't-fit : All-pairs λ h _ → ask 8 20 (12 + size 15) h 8 (work 9 ∷ one ∷ [])
              ≡ saw ((ok there , (8 , 0)) ∷ (withheld , (0 , 7)) ∷ []) (4 + size 8) (text 8) 13
  doesn't-fit = (refl , refl) , (refl , refl)

  -- Tries again and again. 17 pay for a page of 10 and for 7 of the next, and neither fits. The third
  -- makes nothing, so it is short enough, and it says that the allowance ended it. With one
  -- symbol less this reply is withheld too.
  tries : List Event
  tries = work 9 ∷ all-within 99 ∷ all-within 99 ∷ all-within 99 ∷ []
  repeated : All-pairs λ h _ → ask 8 17 (14 + size 8) h 8 tries
           ≡ saw ((ok there , (8 , 0)) ∷ (withheld , (0 , 10)) ∷ (withheld , (0 , 7)) ∷ (more 8 [] , (0 , 0)) ∷ []) (14 + size 8) (text 8) 0
  repeated = (refl , refl) , (refl , refl)
  repeated-short : ask 8 17 (13 + size 8) list 8 tries ≡ saw ((ok there , (8 , 0)) ∷ (withheld , (0 , 10)) ∷ (withheld , (0 , 7)) ∷ (withheld , (0 , 0)) ∷ []) (8 + size 8) (text 8) 0
  repeated-short = refl

  -- A smaller page instead, after one that was withheld. Its answers come, and none is lost.
  smaller-page : All-pairs λ h _ → ask 8 99 (15 + size 18) h 8 (work 9 ∷ all-within 99 ∷ one ∷ [])
               ≡ saw ((ok there , (8 , 0)) ∷ (withheld , (0 , 10)) ∷ (ok (answered (1 ∷ []) 15 cut) , (0 , 7)) ∷ []) (15 + size 15) (text 15) 82
  smaller-page = (refl , refl) , (refl , refl)

  -- The text grows by two symbols from 8 to 10 (CA27I), and an empty page of 2 doesn't fit by that.
  digit : ask 8 5 (11 + size 10) list 8 (work 9 ∷ all-within 2 ∷ []) ≡ saw ((ok there , (8 , 0)) ∷ (ok (answered [] 10 cut) , (0 , 2)) ∷ []) (11 + size 10) (text 10) 3
  digit = refl
  digit-short : ask 8 5 (10 + size 10) list 8 (work 9 ∷ all-within 2 ∷ []) ≡ saw ((ok there , (8 , 0)) ∷ (withheld , (0 , 2)) ∷ []) (4 + size 8) (text 8) 3
  digit-short = refl

  -- A move that the credit doesn't cover, at 8 with 0 left. It is told in 6 symbols, 7.8.0., or if
  -- they don't fit it is told by a notice. Either way it isn't made, and the page comes.
  declined-move : All-pairs λ h h′ → ask 8 20 99 h 8 (work 9 ∷ move-to h′ ∷ one ∷ [])
                ≡ saw ((ok there , (8 , 0)) ∷ (given (declined 8 0) , (0 , 0)) ∷ (ok (answered (1 ∷ []) 15 cut) , (0 , 7)) ∷ []) (19 + size 15) (text 15) 13
  declined-move = (refl , refl) , (refl , refl)
  declined-short : All-pairs λ h h′ → ask 8 20 (7 + size 8) h 8 (work 9 ∷ move-to h′ ∷ [])
                 ≡ saw ((ok there , (8 , 0)) ∷ (withheld , (0 , 0)) ∷ []) (4 + size 8) (text 8) 20
  declined-short = (refl , refl) , (refl , refl)

  -- No allowance: a page makes nothing, and says why. No credit: nothing is there to be shown.
  no-allowance : ask 8 0 99 list 8 (work 9 ∷ one ∷ []) ≡ saw ((ok there , (8 , 0)) ∷ (more 8 [] , (0 , 0)) ∷ []) (10 + size 8) (text 8) 0
  no-allowance = refl
  no-credit : ask 0 20 99 list 8 (work 9 ∷ one ∷ []) ≡ saw ((ok (out-of-credit 8) , (0 , 0)) ∷ (ok (out-of-credit 8) , (0 , 0)) ∷ []) 8 [] 20
  no-credit = refl

  -- The allowance ends a page that has an answer. It is of one length with a page that it covers.
  ended : ask 8 8 (13 + size 16) list 8 (work 9 ∷ all-within 99 ∷ []) ≡ saw ((ok there , (8 , 0)) ∷ (more 16 (1 ∷ []) , (0 , 8)) ∷ []) (13 + size 16) (text 16) 0
  ended = refl

  -- A refused text is told in 4 symbols and one that is too long for the room in 5 or more. With
  -- less room nothing is sent.
  refusals : (sent-for 4 (d1 ∷ []) ≡ 9 ∷ 1 ∷ []) × ((sent-for 3 (d1 ∷ []) ≡ []) × ((sent-for (size 8 - 1) (text 8) ≡ 10 ∷ size 8 ∷ []) × (sent-for 5 (text 8) ≡ [])))
  refusals = refl , (refl , (refl , refl))

  -- Three tries with an allowance of 10. The first wrong client pays each back, and makes 30.
  right : lines-by handle 10 (14 + size 8) tries ≡ ((ok there , (8 , 0)) ∷ (withheld , (0 , 10)) ∷ (more 8 [] , (0 , 0)) ∷ (withheld , (0 , 0)) ∷ [] , 3 ∷ 8 ∷ 2 ∷ 8 ∷ 2 ∷ 0 ∷ 8 ∷ read (text 8))
  right = refl
  paid-back : lines-by (refunding wide frame notice) 10 (14 + size 8) tries ≡ ((ok there , (8 , 0)) ∷ (withheld , (0 , 10)) ∷ (withheld , (0 , 10)) ∷ (withheld , (0 , 10)) ∷ [] , 3 ∷ 8 ∷ 8 ∷ 8 ∷ read (text 8))
  paid-back = refl

  -- The second goes on at 15, and then at 17. The answers 1 and 11 were never sent, and the text
  -- is for a place behind both.
  gone-by : lines-by (passing wide frame notice) 20 (12 + size 15) (work 9 ∷ one ∷ one ∷ []) ≡ ((ok there , (8 , 0)) ∷ (withheld , (0 , 7)) ∷ (withheld , (0 , 2)) ∷ [] , 3 ∷ 8 ∷ 8 ∷ read (text 17))
  gone-by = refl
