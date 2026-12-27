{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25I, small cases with everything seen written by hand. `deep` (CA12A) has 9
-- transitions, with the answers 2 and 1 after 3 and 8 of them. The first limit is 1. Beside what is
-- seen stand the transitions and the symbols charged.
module CA25I.Controls where

open import Kics.Base
open import Kics.Runtime using (exhausted; cut)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol)
open import CA23D.Limited using (Event; work; page; move-to; answered; there; suspended; out-of-credit; no-such-number; begun)
open import CA23D.Within using (standing-of)
open import Saved.Controls using (Small; the-deep; the-twin; small; mine; twins; small-tree)
open import Saved.Header using (Refusal; as-stored; save; malformed; other-query; too-long)
open import CA25I.Desk hiding (too-long)
open import CA25I.Compared

at-number : Nat → List Symbol
at-number = save mine 1

long : Nat → Nat
long T = count small (at-number T)

opens : Keeping → List Symbol → Command small
opens h s = open-text 60 as-stored the-deep h s

one : Event
one = page (1 answers-within 99)

charge : Served small → Nat
charge (seen _ replaying n reading _ leaving _) = n

from : (C I : Nat) → List (Command small) → List (Line small)
from C I cs = serve small (says small cs) (opening-desk small C I)

opaque
  unfolding more-counted more-countedᶜ from-list

  -- A number past the end, opened three times, with a credit of 12. The first opening makes
  -- the 9 transitions of the search and is refused, the second makes the 3 that are left, the
  -- third none. Without a common credit it would be 27.
  overruns : List (Command small)
  overruns = opens list (at-number 10) ∷ tell 0 (work 99) ∷ opens compressed (at-number 10) ∷ tell 1 (work 99) ∷ opens list (at-number 10) ∷ tell 2 (work 99) ∷ []

  repeated-overrun : from 12 1000 overruns
    ≡ (opened 0 10 , (0 , long 10)) ∷ (told no-such-number , (9 , 0)) ∷ (opened 1 10 , (0 , long 10)) ∷ (told (out-of-credit 7) , (3 , 0)) ∷ (opened 2 10 , (0 , long 10)) ∷ (told (out-of-credit 10) , (0 , 0)) ∷ []
  repeated-overrun = refl

  -- Texts that are refused cost their symbols and no credit, and take no place. The number 3
  -- afterwards is in range, and gets the page that it has without them.
  refusals-first : from 3 1000 (opens list [] ∷ opens list (Symbol.d0 ∷ at-number 3) ∷ opens list (save twins 1 3) ∷ opens list (at-number 3) ∷ tell 0 (work 99) ∷ tell 0 one ∷ text-of 0 ∷ [])
    ≡ (refused malformed , (0 , 0)) ∷ (refused malformed , (0 , suc (long 3))) ∷ (refused other-query , (0 , count small (save twins 1 3)))
    ∷ (opened 0 3 , (0 , long 3)) ∷ (told there , (3 , 0)) ∷ (told (answered (1 ∷ []) 8 cut) , (0 , 0)) ∷ (its-text (at-number 8) , (0 , 0)) ∷ []
  refusals-first = refl

  -- A search that is left open while another one is opened, used, abandoned and closed. The
  -- first keeps its place and its page. Both are paid from 11 = 3 + 8.
  side-by-side : from 11 1000 (opens list (at-number 3) ∷ tell 0 (work 2) ∷ opens compressed (at-number 8) ∷ tell 1 (work 5) ∷ tell 0 (work 99) ∷ tell 1 (work 99) ∷ close 1 ∷ tell 1 one ∷ tell 0 one ∷ tell 0 (move-to compressed) ∷ tell 0 (work 1) ∷ [])
    ≡ (opened 0 3 , (0 , long 3)) ∷ (told (suspended 1) , (2 , 0)) ∷ (opened 1 8 , (0 , long 8)) ∷ (told (suspended 3) , (5 , 0)) ∷ (told there , (1 , 0)) ∷ (told there , (3 , 0))
    ∷ (closed , (0 , 0)) ∷ (nobody , (0 , 0)) ∷ (told (answered (1 ∷ []) 8 cut) , (0 , 0)) ∷ (told (out-of-credit 8) , (0 , 0)) ∷ (told (out-of-credit 8) , (0 , 0)) ∷ []
  side-by-side = refl

  -- The limit of a text and the input of all texts. A limit of 5 refuses this one and costs
  -- 5. The input covers one text and one symbol. The second text is no longer than the first, and
  -- isn't read to its end. A text that isn't judged for want of input isn't called too long.
  two-limits : from 9 (6 + long 3) (open-text 5 as-stored the-deep list (at-number 3) ∷ opens list (at-number 3) ∷ opens list (at-number 3) ∷ opens list (at-number 3) ∷ tell 0 (work 99) ∷ [])
    ≡ (refused too-long , (0 , 5)) ∷ (opened 0 3 , (0 , long 3)) ∷ (out-of-input , (0 , 1)) ∷ (out-of-input , (0 , 0)) ∷ (told there , (3 , 0)) ∷ []
  two-limits = refl

  -- Wrong on purpose: with the credit anew for each opening, the three make 27 out of 12.
  anew-by : (C : Nat) → List (Command small) → List (Line small)
  anew-by C cs = serve-anew small C (says small cs) (opening-desk small C 1000)

  credit-copied : anew-by 12 overruns
    ≡ (opened 0 10 , (0 , long 10)) ∷ (told no-such-number , (9 , 0)) ∷ (opened 1 10 , (0 , long 10)) ∷ (told no-such-number , (9 , 0)) ∷ (opened 2 10 , (0 , long 10)) ∷ (told no-such-number , (9 , 0)) ∷ []
  credit-copied = refl

  -- And the reason for `Caller`: a desk is a value, and nothing stops a program that has one
  -- from serving two commands with the same. Each time there are 4 of 9 to spend, so 8 are made with 4.
  -- The theorems hold for a desk that is handed on from command to command.
  after-opening : Desk small
  after-opening = desk 4 0 (just (held the-deep 1 9 (standing-of (begun small-tree 1 the-deep list 9 4))) ∷ [])

  spent-twice : (charge (serve-one small (tell 0 (work 99)) after-opening) ≡ 4) × (charge (serve-one small (tell 0 (work 50)) after-opening) ≡ 4)
  spent-twice = refl , refl
