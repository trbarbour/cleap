{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29L, small cases with everything that is said written by hand. The search is CA27I's
-- `wide`: 18 transitions, with the answers 2, 12, 1 and 11 after 6, 8, 15 and 17 of them. It is opened
-- at 8. A line shows a reply, the transitions made again, and the new ones.
module CA29L.Controls where

open import Kics.Base
open import Kics.Runtime using (cut)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA23D.Controls using (All-pairs)
open import CA27I.Controls using (wide; text; size; one; all-within)
open import Saved.Controls using (the-deep; Small)
open import Saved.Funded as F using (Event; work; page; answered; there; suspended)
open import Saved.Header using (as-stored)
open import CA28R.Session
open import CA28R.Frames using (notice)
open import CA28R.Compared using (see-by; output-by)
open import CA28R.Controls using (frame; ok; more)
open import CA29L.Page
open import CA29L.Compared

open Sending wide frame notice

Client : Set
Client = {q : Small} → Event → Session wide q → Sent q

-- What is told; how many symbols are sent, the text with them.
data Told : Set where
  not-opened : Told
  saw : List Line → (sent : Nat) → Told

ask : Client → (credit allowance room : Nat) → Keeping → List Event → Told
ask f C P R h es = by (open-session wide C P R 60 as-stored the-deep h (text 8))
  where
  by : Opened wide the-deep → Told
  by (closed _) = not-opened
  by (opened s) = saw (see-by wide frame notice f es s) (length (output-by wide frame notice f es s))

-- Chunks are of 2 transitions here.
chunked returned′ returned-chunked twice′ : Client
chunked          = keeping wide frame notice (in-chunks wide 1)
returned′        = returning wide frame notice (F.handle wide)
returned-chunked = returning wide frame notice (in-chunks wide 1)
twice′           = measuring wide frame notice

ready-first : Line
ready-first = ok there , (8 , 0)

-- A page whose last answer is long, and then one of one answer.
last-is-long : List Event
last-is-long = work 9 ∷ all-within 99 ∷ one ∷ []
its-lines : List Line
its-lines = ready-first ∷ (withheld , (0 , 10)) ∷ (ok (answered (1 ∷ []) 15 cut) , (0 , 7)) ∷ []

-- An empty page to 11.
shorter-later : List Line
shorter-later = ready-first ∷ (ok (answered [] 11 cut) , (0 , 3)) ∷ []

two-pages : List Event
two-pages = work 9 ∷ one ∷ one ∷ []

-- Pages of all kinds.
kinds : List Event
kinds = all-within 0 ∷ all-within 1 ∷ page (0 answers-within 9) ∷ all-within 6 ∷ one ∷ all-within 99 ∷ one ∷ []
by-chunks-of : (chunk room : Nat) → Told
by-chunks-of c R = ask (keeping wide frame notice (in-chunks wide c)) 8 99 R list (work 9 ∷ kinds)

opaque
  unfolding more-counted more-countedᶜ from-list

  -- The last answer is the one that doesn't fit. At 15 the reply would, with room to spare. The page
  -- of 1 that is asked next gives the first of the answers again: none was sent.
  long-by-whole : All-pairs λ h _ → ask handle 8 99 (14 + size 18) h last-is-long ≡ saw its-lines (15 + size 15)
  long-by-whole = (refl , refl) , (refl , refl)
  long-by-chunks : All-pairs λ h _ → ask chunked 8 99 (14 + size 18) h last-is-long ≡ saw its-lines (15 + size 15)
  long-by-chunks = (refl , refl) , (refl , refl)

  -- Without the old search the next page has to wait for a replay. Until then only its number is
  -- known, and saying so takes room too: 4 symbols for `suspended`, and 2 for `there`.
  long-returned : All-pairs λ h _ → ask returned′ 16 99 (14 + size 18) h (work 9 ∷ all-within 99 ∷ work 9 ∷ all-within 1 ∷ [])
                ≡ saw (ready-first ∷ (withheld , (0 , 10)) ∷ (ok there , (8 , 0)) ∷ (ok (answered [] 9 cut) , (0 , 1)) ∷ []) (14 + size 9)
  long-returned = (refl , refl) , (refl , refl)
  not-yet : All-pairs λ h _ → ask returned-chunked 16 99 (14 + size 18) h last-is-long ≡ saw (ready-first ∷ (withheld , (0 , 10)) ∷ (ok (suspended 8) , (0 , 0)) ∷ []) (8 + size 8)
  not-yet = (refl , refl) , (refl , refl)
  -- One less than is needed to come back: then the search is kept, and all is as at CA28R.
  short-of-credit : All-pairs λ h _ → ask returned-chunked 15 99 (14 + size 18) h last-is-long ≡ saw its-lines (15 + size 15)
  short-of-credit = (refl , refl) , (refl , refl)

  -- The text at 11 is shorter by two symbols than that at 10. A page of 3 fits, though the first two
  -- of its transitions alone wouldn't. So it can't be given up after them.
  shrinks : size 10 ≡ 2 + size 11
  shrinks = refl
  shorter-by-whole : All-pairs λ h _ → ask handle 8 99 (11 + size 11) h (work 9 ∷ all-within 3 ∷ []) ≡ saw shorter-later (11 + size 11)
  shorter-by-whole = (refl , refl) , (refl , refl)
  shorter-by-chunks : All-pairs λ h _ → ask chunked 8 99 (11 + size 11) h (work 9 ∷ all-within 3 ∷ []) ≡ saw shorter-later (11 + size 11)
  shorter-by-chunks = (refl , refl) , (refl , refl)
  too-hasty : ask (hasty wide frame notice 1) 8 99 (11 + size 11) list (work 9 ∷ all-within 3 ∷ []) ≡ saw (ready-first ∷ (withheld , (0 , 2)) ∷ []) (4 + size 8)
  too-hasty = refl
  shorter-twice : All-pairs λ h _ → ask twice′ 16 6 (11 + size 11) h (work 9 ∷ all-within 3 ∷ []) ≡ saw (ready-first ∷ (ok (answered [] 11 cut) , (8 , 6)) ∷ []) (11 + size 11)
  shorter-twice = (refl , refl) , (refl , refl)

  -- An exact fit, and one symbol less. The page has 7 transitions, so `measuring` needs 14.
  fits-twice : All-pairs λ h _ → ask twice′ 16 14 (13 + size 15) h (work 9 ∷ one ∷ []) ≡ saw (ready-first ∷ (ok (answered (1 ∷ []) 15 cut) , (8 , 14)) ∷ []) (13 + size 15)
  fits-twice = (refl , refl) , (refl , refl)
  doesn't-fit-twice : All-pairs λ h _ → ask twice′ 16 14 (12 + size 15) h (work 9 ∷ one ∷ []) ≡ saw (ready-first ∷ (withheld , (8 , 7)) ∷ []) (4 + size 8)
  doesn't-fit-twice = (refl , refl) , (refl , refl)
  fits-returned : All-pairs λ h _ → ask returned-chunked 16 14 (13 + size 15) h (work 9 ∷ one ∷ []) ≡ saw (ready-first ∷ (ok (answered (1 ∷ []) 15 cut) , (0 , 7)) ∷ []) (13 + size 15)
  fits-returned = (refl , refl) , (refl , refl)
  doesn't-fit-returned : All-pairs λ h _ → ask returned-chunked 16 14 (12 + size 15) h (work 9 ∷ one ∷ []) ≡ saw (ready-first ∷ (withheld , (0 , 7)) ∷ []) (4 + size 8)
  doesn't-fit-returned = (refl , refl) , (refl , refl)

  -- With 13 only 6 are made each time, and the answer isn't reached. CA28R's session has it for 7. With 1
  -- nothing is ever made.
  half-only : ask twice′ 16 13 99 list (work 9 ∷ one ∷ []) ≡ saw (ready-first ∷ (more 14 [] , (8 , 12)) ∷ []) (11 + size 14)
  half-only = refl
  no-half : ask twice′ 16 1 99 list (work 9 ∷ one ∷ []) ≡ saw (ready-first ∷ (more 8 [] , (8 , 0)) ∷ []) (10 + size 8)
  no-half = refl

  -- Each page needs the whole number as credit. With one less it is declined, and nothing changes.
  no-replay : ask twice′ 15 99 99 list (work 9 ∷ one ∷ []) ≡ saw (ready-first ∷ (given (declined 8 7) , (0 , 0)) ∷ []) (8 + size 8)
  no-replay = refl

  -- What is made for the second time is charged too: 7 and 7 of 14, and nothing is left for the next
  -- page. The client that charges it once goes on to 17.
  charged-twice : ask twice′ 31 14 99 list two-pages ≡ saw (ready-first ∷ (ok (answered (1 ∷ []) 15 cut) , (8 , 14)) ∷ (more 15 [] , (15 , 0)) ∷ []) (22 + size 15)
  charged-twice = refl
  charged-once : ask (once wide frame notice) 31 14 99 list two-pages ≡ saw (ready-first ∷ (ok (answered (1 ∷ []) 15 cut) , (8 , 7)) ∷ (ok (answered (11 ∷ []) 17 cut) , (15 , 2)) ∷ []) (25 + size 17)
  charged-once = refl

  -- Pages by chunks of 1, 2 and 5: every reply, number and charge is that of the whole page.
  one-by-one : (by-chunks-of 0 99 ≡ ask handle 8 99 99 list (work 9 ∷ kinds)) × (by-chunks-of 0 (30 + size 8) ≡ ask handle 8 99 (30 + size 8) list (work 9 ∷ kinds))
  one-by-one = refl , refl
  two-by-two : (by-chunks-of 1 99 ≡ ask handle 8 99 99 list (work 9 ∷ kinds)) × (by-chunks-of 1 (30 + size 8) ≡ ask handle 8 99 (30 + size 8) list (work 9 ∷ kinds))
  two-by-two = refl , refl
  by-fives : (by-chunks-of 4 99 ≡ ask handle 8 99 99 list (work 9 ∷ kinds)) × (by-chunks-of 4 (30 + size 8) ≡ ask handle 8 99 (30 + size 8) list (work 9 ∷ kinds))
  by-fives = refl , refl
