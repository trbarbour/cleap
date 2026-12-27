{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27I, small cases with everything that is sent written by hand. The search `wide` has 18
-- transitions, with the answers 2, 12, 1 and 11 after 6, 8, 15 and 17 of them, if the first limit is
-- 1. So its number can go from one digit to two. Rooms are given as what is written there and the
-- text that has to follow.
module CA27I.Controls where

open import Kics.Base
open import Kics.Runtime using (Tree; choice; exhausted; cut)
open import Agda.Builtin.Nat using (_-_)
open import CA11F.Machine using (length)
open import CA11J.Rounds using (_answers-within_)
open import CA11J.RoundsStores using (Keeping; list; compressed)
open import CA20I.Counting using (more-counted)
open import CA21A.Counting using (more-countedᶜ; from-list)
open import CA22B.Text using (Symbol; read)
open import CA23D.Controls using (All-pairs)
open import CA23D.Limited using (Event; work; page; move-to; answered; there; suspended; out-of-credit; no-such-number)
open import CA24A.Declining using (Seen; passed; declined)
open import Saved.Controls using (the-deep; small; small-tree; small-numbers; small-of; small-back; plus-ten; Small)
open import Saved.Header using (as-stored; save; Refusal)
open import Saved.Opening using (Queries; owner-of)
open import Saved.Print using (print-it)
open import CA27I.Bounded
open import CA27I.Compared
open import CA27I.Right using (after)
import CA27I.Wire as W

wide : Queries
wide = record { Query = Small ; Answer = Nat ; numbers = small-numbers ; query = small-of ; back = small-back
              ; tree = λ q → choice (false ∷ false ∷ []) (small-tree q) (plus-ten (small-tree q)) ; print = print-it }

wire : Seen Nat → List Symbol
wire = W.wire λ n → n ∷ []

open Sending wide wire W.notice

text : Nat → List Symbol
text = save (owner-of wide the-deep) 1

-- What is replied, with the charges; how many symbols are printed, and the text among them.
data Told : Set where
  not-opened : (needed : Nat) → Told
  saw : List (Reply wide × Nat) → (printed : Nat) → (last : List Symbol) → Told

told-by : List Event → Opened wide the-deep → Told
told-by es (refused _) = not-opened 0
told-by es (no-room n) = not-opened n
told-by es (opened b)  = saw (see es b) (length (output es b)) (last-text (after wide wire W.notice es b))

ask : (credit room : Nat) → Keeping → (number : Nat) → List Event → Told
ask C R h T es = told-by es (open-bounded wide C R 60 as-stored the-deep h (text T))

all-within : Nat → Event
all-within n = page (99 answers-within n)
one : Event
one = page (1 answers-within 99)

ok : _ → Reply wide
ok o = given (passed o)

size : Nat → Nat
size T = length (text T)

-- The output of the clients that are wrong on purpose, as numbers.
numbers-by : ({q : Small} → List Event → Bounded wide q → List Symbol) → (room : Nat) → List Event → List Nat
numbers-by f R es = by (open-bounded wide 99 R 60 as-stored the-deep list (text 8))
  where
  by : Opened wide the-deep → List Nat
  by (opened b) = read (f es b)
  by _          = []

-- Ready at 8, and the next page has the answer 1, at 15. Its reply is 2.15.0.1.1.
first-page : List Event
first-page = work 9 ∷ one ∷ []

opaque
  unfolding more-counted more-countedᶜ from-list

  -- An exact fit: `there` has 2 symbols and the page 11, and then comes the text at 15.
  exact : All-pairs λ h _ → ask 8 (13 + size 15) h 8 first-page ≡ saw ((ok there , 8) ∷ (ok (answered (1 ∷ []) 15 cut) , 0) ∷ []) (13 + size 15) (text 15)
  exact = (refl , refl) , (refl , refl)

  -- One symbol less, and the notice is sent. The text is for 8, and the answer isn't behind it.
  one-short : All-pairs λ h _ → ask 8 (12 + size 15) h 8 first-page ≡ saw ((ok there , 8) ∷ (withheld , 0) ∷ []) (4 + size 8) (text 8)
  one-short = (refl , refl) , (refl , refl)

  -- From 8 to 10. The number has a digit more, and the text two symbols, because the check
  -- number has one more too. The page itself is empty, 2.10.0.0.
  gains : size 10 ≡ 2 + size 8
  gains = refl
  digit : All-pairs λ h _ → ask 8 (11 + size 10) h 8 (work 9 ∷ all-within 2 ∷ []) ≡ saw ((ok there , 8) ∷ (ok (answered [] 10 cut) , 0) ∷ []) (11 + size 10) (text 10)
  digit = (refl , refl) , (refl , refl)
  digit-short : All-pairs λ h _ → ask 8 (10 + size 10) h 8 (work 9 ∷ all-within 2 ∷ []) ≡ saw ((ok there , 8) ∷ (withheld , 0) ∷ []) (4 + size 8) (text 8)
  digit-short = (refl , refl) , (refl , refl)

  -- A page of no transitions, 2.8.0.0., fits exactly; and with one symbol less it doesn't.
  empty : ask 8 (10 + size 8) list 8 (work 9 ∷ all-within 0 ∷ []) ≡ saw ((ok there , 8) ∷ (ok (answered [] 8 cut) , 0) ∷ []) (10 + size 8) (text 8)
  empty = refl
  empty-short : ask 8 (9 + size 8) list 8 (work 9 ∷ all-within 0 ∷ []) ≡ saw ((ok there , 8) ∷ (withheld , 0) ∷ []) (4 + size 8) (text 8)
  empty-short = refl

  -- A page that doesn't fit can be asked for again, and in parts. The first part has the
  -- answer 1, and the other, 11, is behind the text for 15.
  in-parts : All-pairs λ h h′ → (ask 8 (15 + size 18) h 8 (work 9 ∷ all-within 99 ∷ one ∷ []) ≡ saw ((ok there , 8) ∷ (withheld , 0) ∷ (ok (answered (1 ∷ []) 15 cut) , 0) ∷ []) (15 + size 15) (text 15))
                              × (ask 15 99 h′ 15 (work 99 ∷ one ∷ []) ≡ saw ((ok there , 15) ∷ (ok (answered (11 ∷ []) 17 cut) , 0) ∷ []) (14 + size 17) (text 17))
  in-parts = ((refl , refl) , (refl , refl)) , ((refl , refl) , (refl , refl))

  -- A notice for a move. The replay begins, and isn't finished, and the text can be sent all the same.
  moved : All-pairs λ h h′ → ask 16 (5 + size 8) h 8 (work 9 ∷ move-to h′ ∷ work 9 ∷ one ∷ []) ≡ saw ((ok there , 8) ∷ (withheld , 0) ∷ []) (4 + size 8) (text 8)
  moved = (refl , refl) , (refl , refl)

  -- A notice for a replay. Its transition stays charged, and the replay goes on after it.
  charged : ask 12 (4 + size 12) list 12 (work 1 ∷ work 99 ∷ one ∷ []) ≡ saw ((withheld , 1) ∷ (ok there , 11) ∷ []) (4 + size 12) (text 12)
  charged = refl

  -- Room for the text only. Nothing is taken, and no transition made. A text that was opened, and
  -- never came to its number, isn't sent back. At 0 there is nothing to replay.
  only-text : ask 99 (size 8) list 8 first-page ≡ saw [] 0 []
  only-text = refl
  from-0 : ask 99 (size 0) list 0 first-page ≡ saw [] (size 0) (text 0)
  from-0 = refl
  too-small : ask 99 (size 8 - 1) list 8 first-page ≡ not-opened (size 8)
  too-small = refl

  -- With a number past the end the search never was ready, and there is no text.
  past-the-end : ask 99 99 list 19 (work 99 ∷ one ∷ []) ≡ saw ((ok no-such-number , 18) ∷ (ok no-such-number , 0) ∷ []) 4 []
  past-the-end = refl

  -- One symbol less than the page and its text need, once more. The first wrong client goes on at 15
  -- and says so, and the answer is lost. The second has sent the page, and its text is lost.
  three : (numbers-by output (12 + size 15) first-page ≡ 3 ∷ 8 ∷ read (text 8))
        × ((numbers-by (skipping wide wire W.notice) (12 + size 15) first-page ≡ 3 ∷ 8 ∷ read (text 15))
        × (numbers-by (greedy wide wire W.notice) (12 + size 15) first-page ≡ 3 ∷ 2 ∷ 15 ∷ 0 ∷ 1 ∷ 1 ∷ []))
  three = refl , (refl , refl)
