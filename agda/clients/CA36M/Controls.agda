{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36M, small cases with all numbers written by hand. The first ones are about CA35M.Controls.known, the
-- trace of a real search from 8 to its end at 18: no no no no no no yes no yes no.
module CA36M.Controls where

open import Kics.Base
open import Kics.Bag using (sym ; trans)
open import Kics.Runtime using (Tree ; ret ; choice ; fail ; decided ; exhausted)
open import CA11J.Rounds using (_answers-within_ ; state-of ; resumed ; by-rounds)
open import CA14G.Machine using (item ; module Keep)
open import CA20J.Remaining using (Ends ; status-of)
open import CA34M.Schedules using (replay)
open import CA35M.Traces using (Trace ; replay-for)
open import CA35M.Controls using (yes ; no ; one-each) renaming (known to all-ten)
open import CA36M.Partial
open import CA36M.Real using (from ; shown)
open import CA36M.Same using (record-one)
open Keep using (search′ ; advanceC)

-- The first six and the first seven entries
six seven : Trace
six   = no ∷ no ∷ no ∷ no ∷ no ∷ no ∷ []
seven = no ∷ no ∷ no ∷ no ∷ no ∷ no ∷ yes ∷ []

------------------------------------------------------------------------
-- From nothing known to all

-- Without an entry it is the bound by the caps. The end helps if the caps go beyond it.
nothing-known : (reserve 8 [] nothing (one-each 3) ≡ just 24) × ((reserve 8 [] (just 10) (one-each 3) ≡ just 24) × (reserve 8 [] (just 5) (one-each 3) ≡ just 21))
nothing-known = refl , (refl , refl)

-- Six entries without an answer save nothing. The seventh is an answer, and saves one.
one-more-entry : (planned (known six nothing) (one-each 3) ≡ 4 ∷ 4 ∷ 4 ∷ []) × ((reserve 8 six nothing (one-each 3) ≡ just 24)
               × ((planned (known seven nothing) (one-each 3) ≡ 4 ∷ 3 ∷ 4 ∷ []) × (reserve 8 seven nothing (one-each 3) ≡ just 23)))
one-more-entry = refl , (refl , (refl , refl))

-- All ten and the end: what CA35M's rule for a whole trace says. Five pages come to the end.
all-known : (reserve 8 all-ten (just 10) (one-each 3) ≡ just (replay-for 8 all-ten (one-each 3))) × ((reserve 8 all-ten (just 10) (one-each 5) ≡ just 26) × (reserve 8 seven (just 10) (one-each 5) ≡ just 26))
all-known = refl , (refl , refl)
-- All ten entries without being told that it is the end
end-not-told : reserve 8 all-ten nothing (one-each 5) ≡ just 29
end-not-told = refl

-- No pages, and pages that make nothing
no-pages : (reserve 8 seven nothing [] ≡ just 8) × (reserve 8 seven (just 7) [] ≡ just 8)
no-pages = refl , refl
quota-zero : (planned (known seven nothing) ((1 answers-within 0) ∷ (0 answers-within 4) ∷ (1 answers-within 9) ∷ (1 answers-within 0) ∷ []) ≡ 0 ∷ 0 ∷ 7 ∷ 0 ∷ [])
           × (reserve 8 seven nothing ((1 answers-within 0) ∷ (0 answers-within 4) ∷ (1 answers-within 9) ∷ (1 answers-within 0) ∷ []) ≡ just 23)
quota-zero = refl , refl

-- An end before the seventh entry is impossible, and there is no plan. An end just behind it is possible.
impossible : (reserve 8 seven (just 6) (one-each 3) ≡ nothing) × ((reserve 8 seven (just 0) [] ≡ nothing) × (reserve 8 seven (just 7) (one-each 4) ≡ just 23))
impossible = refl , (refl , refl)

------------------------------------------------------------------------
-- As many answers in other places

-- One answer among the first five entries, at the third or at the fifth. The totals and the lengths are the same,
-- and the credits aren't, with the end or without.
third fifth : Trace
third = no ∷ no ∷ yes ∷ no ∷ no ∷ []
fifth = no ∷ no ∷ no ∷ no ∷ yes ∷ []
same-totals : ((planned (known third nothing) (one-each 3) ≡ 3 ∷ 4 ∷ 4 ∷ []) × (reserve 8 third nothing (one-each 3) ≡ just 23))
            × ((planned (known fifth nothing) (one-each 3) ≡ 4 ∷ 1 ∷ 4 ∷ []) × (reserve 8 fifth nothing (one-each 3) ≡ just 21))
same-totals = (refl , refl) , (refl , refl)
with-end : (reserve 8 third (just 5) (one-each 3) ≡ just 21) × (reserve 8 fifth (just 5) (one-each 3) ≡ just 21)
with-end = refl , refl

------------------------------------------------------------------------
-- What the known entries cost

-- Seven entries save one unit here. To get them takes the replay to 8 and 7 transitions.
not-worth-it : (replay 8 (planned (known [] nothing) (one-each 3)) ≡ 24) × ((replay 8 (planned (known seven nothing) (one-each 3)) ≡ 23) × (to-record 8 seven ≡ 15))
not-worth-it = refl , (refl , refl)
-- With a cap far above the first answer they save more than they cost: 1000 - 7 for the same 15.
worth-it : let rs = (1 answers-within 1000) ∷ (1 answers-within 1000) ∷ [] in (replay-known 8 (known [] nothing) rs ≡ 1016) × (replay-known 8 (known seven nothing) rs ≡ 23)
worth-it = refl , refl

------------------------------------------------------------------------
-- Beginnings and ends that no search has

-- A search that begins with an answer is over with it. So with that entry its end is known, and the credit for
-- an unknown end is more than any search needs.
private
  no-yes : no ∷ [] ≡ yes ∷ [] → ⊥
  no-yes ()
answer-first : {A : Set} (first : Nat) (t : Tree A) → shown first 0 1 t ≡ yes ∷ [] → state-of (from first 1 t) ≡ exhausted
answer-first first       (ret v)                    e = refl
answer-first first       fail                       e = refl
answer-first zero    t@(choice i l r)       e = ⊥-elim (no-yes (trans (sym (record-one 0 (by-rounds zero t) refl)) e))
answer-first (suc n) t@(choice i l r)       e = ⊥-elim (no-yes (trans (sym (record-one 0 (by-rounds (suc n) t) refl)) e))
told-too-little : (reserve 0 (yes ∷ []) nothing (one-each 3) ≡ just 5) × (reserve 0 (yes ∷ []) (just 1) (one-each 3) ≡ just 1)
told-too-little = refl , refl

-- And none is over after just two transitions, whatever the first limit is.
not-two : {A : Set} (first : Nat) (t : Tree A) → Ends 2 (resumed (by-rounds first t)) → ⊥
not-two first   (ret v) (_ , (() , _))
not-two first   fail    (_ , (() , _))
not-two zero    (choice i l r) (_ , (_ , ()))
not-two (suc n) (choice i (ret v) r)      (_ , (_ , ()))
not-two (suc n) (choice i fail r)         (_ , (_ , ()))
not-two (suc n) (choice i (choice k a b) r) (_ , (_ , e)) = by (decided k ((i , false) ∷ [])) n e
  where
  -- The right side is still there.
  by : (d : Maybe Bool) (n : Nat) → status-of (search′ 0 (advanceC d [] [] n ((i , false) ∷ []) k a b (item n ((i , true) ∷ []) r ∷ []))) ≡ exhausted → ⊥
  by (just false) n       ()
  by (just true)  n       ()
  by nothing      zero    ()
  by nothing      (suc n) ()
