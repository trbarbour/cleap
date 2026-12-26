{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22B, closed cases with results written by hand. `payment 4 2 1` pays 4 with at
-- most 2 ones and 1 two. It has the one answer (2 , 1), after 6 of its 19 transitions.
-- With the bounds swapped it has the one answer (0 , 2), after 16 of 23.
--
-- Two faulty variants are here as well: a decoder that ignores what follows the last
-- number, and a mark that doesn't name its query.
module CA22B.Controls where

open import Kics.Base
open import Kics.Runtime
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA19J.Runs using (spent)
open import CA20J.Checkpoint
open import CA22B.Text
open import CA22B.Header
open import CA22B.Reopen

coins swapped : Query
coins   = payment 4 2 1
swapped = payment 4 1 2

-- Much more than any text here has.
limit : Nat
limit = 100

everything : List Request
everything = 100 answers-within 1000 ∷ []

-- The answers so far, the status, and what comes later.
seen : {A : Set} → Opened A → Maybe ((List A × Status) × List A)
seen (going-on (vs , y)) = just ((vs , state-of y) , fst (serve everything y))
seen _                   = nothing

whole : (q : Query) → List (Answer q)
whole q = fst (serve everything (by-rounds 9 (tree q)))

is-out-of-range : {A : Set} → Opened A → Bool
is-out-of-range out-of-range = true
is-out-of-range _            = false

------------------------------------------------------------------------
-- The text

by-hand : save coins 9 16 ≡ d1 ∷ end ∷ d1 ∷ end ∷ d2 ∷ end ∷ d4 ∷ end ∷ d2 ∷ end ∷ d1 ∷ end ∷ d9 ∷ end ∷ d1 ∷ d6 ∷ end ∷ []
by-hand = refl

zero-is-a-digit : write (0 ∷ 10 ∷ 907 ∷ []) ≡ d0 ∷ end ∷ d1 ∷ d0 ∷ end ∷ d9 ∷ d0 ∷ d7 ∷ end ∷ []
zero-is-a-digit = refl

-- Numbers of any size: the machine divides.
large : read (write (123456789012345678901234567890 ∷ [])) ≡ 123456789012345678901234567890 ∷ []
large = refl

malformed-texts : (admit limit (up-to 3) [] ≡ refused malformed)
                × ((admit limit (up-to 3) (d1 ∷ end ∷ d1 ∷ end ∷ d1 ∷ end ∷ d3 ∷ end ∷ d9 ∷ end ∷ d7 ∷ []) ≡ refused malformed)               -- the last end is missing
                × ((admit limit (up-to 3) (d1 ∷ end ∷ d1 ∷ end ∷ d1 ∷ end ∷ d3 ∷ end ∷ d9 ∷ end ∷ []) ≡ refused malformed)                    -- a number is missing
                × ((admit limit (up-to 3) (d1 ∷ end ∷ d1 ∷ end ∷ d1 ∷ end ∷ d3 ∷ end ∷ d9 ∷ end ∷ d0 ∷ d7 ∷ end ∷ []) ≡ refused malformed)     -- 07
                × ((admit limit (up-to 3) (d1 ∷ end ∷ d1 ∷ end ∷ d1 ∷ end ∷ d3 ∷ end ∷ d9 ∷ end ∷ end ∷ []) ≡ refused malformed)               -- no digit
                × ((admit limit (up-to 3) (save (up-to 3) 9 7 ++ (d0 ∷ [])) ≡ refused malformed)
                × ((admit limit (up-to 3) (d1 ∷ end ∷ d1 ∷ end ∷ d4 ∷ end ∷ d3 ∷ end ∷ d9 ∷ end ∷ d7 ∷ end ∷ []) ≡ refused malformed)          -- an unknown query
                × (admit limit (up-to 3) (d1 ∷ end ∷ d1 ∷ end ∷ d1 ∷ end ∷ d3 ∷ end ∷ d9 ∷ end ∷ d7 ∷ end ∷ []) ≡ admitted 9 7)))))))
malformed-texts = refl , (refl , (refl , (refl , (refl , (refl , (refl , refl))))))

-- The text of `up-to 3` has 12 symbols.
length-limit : (admit 11 (up-to 3) (save (up-to 3) 9 7) ≡ refused too-long) × (admit 12 (up-to 3) (save (up-to 3) 9 7) ≡ admitted 9 7)
length-limit = refl , refl

other-marks : (admit limit coins (encode (mark 2 1 coins 9 16)) ≡ refused other-order)
            × ((admit limit coins (encode (mark 1 2 coins 9 16)) ≡ refused other-version)
            × ((admit limit coins (encode (mark 1 0 coins 9 16)) ≡ refused other-version)
            × ((admit limit coins (encode (mark 1 1 (redrawn 4 2 1) 9 16)) ≡ refused other-query)
            × (admit limit coins (encode (mark 1 1 coins 9 16)) ≡ admitted 9 16))))
other-marks = refl , (refl , (refl , (refl , refl)))

-- FAULTY: whatever follows the last number is ignored, and so is the spelling.
lenient : List Symbol → Maybe Mark
lenient text = first-of (take (read text))
  where
  first-of : Maybe (Mark × List Nat) → Maybe Mark
  first-of (just (m , _)) = just m
  first-of nothing        = nothing

lenient-takes-more : (lenient (save (up-to 3) 9 7 ++ save (up-to 4) 9 2) ≡ just (mark 1 1 (up-to 3) 9 7))
                   × (decode (save (up-to 3) 9 7 ++ save (up-to 4) 9 2) ≡ nothing)
lenient-takes-more = refl , refl

------------------------------------------------------------------------
-- FAULTY: a mark that doesn't name its query. The caller's query is put in its place.

nameless : (q : Query) → List Symbol → Opened (Answer q)
nameless q text = by (decode text)
  where
  by : Maybe Mark → Opened (Answer q)
  by nothing  = refused malformed
  by (just m) = from q (admitted (first m) (number m))

opaque
  unfolding more-is

  totals : (all-of-it 9 (tree coins) ≡ 19) × ((all-of-it 9 (tree swapped) ≡ 23) × (all-of-it 9 (tree (up-to 3)) ≡ 7))
  totals = refl , (refl , refl)

  ----------------------------------------------------------------------
  -- Swapped bounds: one answer each, but another one.

  one-each : (whole coins ≡ (2 , 1) ∷ []) × (whole swapped ≡ (0 , 2) ∷ [])
  one-each = refl , refl

  -- `swapped` was read up to its answer, and stored. Without the name `coins` goes on
  -- from there, and its caller never gets (2 , 1).
  swap-is-seen : (reopen limit coins (save swapped 9 16) ≡ refused other-query)
               × (seen (reopen limit swapped (save swapped 9 16)) ≡ just (((0 , 2) ∷ [] , cut) , []))
  swap-is-seen = refl , refl
  swap-is-missed : seen (nameless coins (save swapped 9 16)) ≡ just (((2 , 1) ∷ [] , cut) , [])
  swap-is-missed = refl

  ----------------------------------------------------------------------
  -- Three queries without an answer and with 11 transitions each. No run tells them apart,
  -- and the text does.

  all-empty : (whole (payment 6 1 1) ≡ []) × ((whole (payment 5 1 1) ≡ []) × (whole (redrawn 6 1 1) ≡ []))
  all-empty = refl , (refl , refl)
  all-eleven : (all-of-it 9 (tree (payment 6 1 1)) ≡ 11) × ((all-of-it 9 (tree (payment 5 1 1)) ≡ 11) × (all-of-it 9 (tree (redrawn 6 1 1)) ≡ 11))
  all-eleven = refl , (refl , refl)
  still-refused : (reopen limit (payment 6 1 1) (save (payment 5 1 1) 9 4) ≡ refused other-query)
                × ((reopen limit (payment 6 1 1) (save (redrawn 6 1 1) 9 4) ≡ refused other-query)
                × (seen (reopen limit (payment 6 1 1) (save (payment 6 1 1) 9 4)) ≡ just (([] , cut) , [])))
  still-refused = refl , (refl , refl)

  ----------------------------------------------------------------------
  -- Range: 0, the last number, and one past it.

  at-zero : seen (reopen limit coins (save coins 9 0)) ≡ just (([] , cut) , (2 , 1) ∷ [])
  at-zero = refl
  at-the-last : seen (reopen limit coins (save coins 9 19)) ≡ just (((2 , 1) ∷ [] , exhausted) , [])
  at-the-last = refl
  one-past : is-out-of-range (reopen limit coins (save coins 9 20)) ≡ true
  one-past = refl
  -- The range belongs to the query: 20 is one of `swapped`.
  in-the-other : seen (reopen limit swapped (save swapped 9 20)) ≡ just (((0 , 2) ∷ [] , cut) , [])
  in-the-other = refl

  ----------------------------------------------------------------------
  -- Provenance. The caller read as far as the answer, 6 transitions. A text with another
  -- number of the same query is accepted as well: with 5 the answer comes again, and
  -- whoever had stored 5 and goes on with 6 never gets it. Another first limit
  -- is also accepted.

  after-6 : (spent (1 answers-within 100 ∷ []) (by-rounds 9 (tree coins)) ≡ 6) × (seen (reopen limit coins (save coins 9 6)) ≡ just (((2 , 1) ∷ [] , cut) , []))
  after-6 = refl , refl
  changed-to-5 : seen (reopen limit coins (save coins 9 5)) ≡ just (([] , cut) , (2 , 1) ∷ [])
  changed-to-5 = refl
  other-first : seen (reopen limit coins (save coins 0 6)) ≡ just (([] , cut) , (2 , 1) ∷ [])
  other-first = refl
