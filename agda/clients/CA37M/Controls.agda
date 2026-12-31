{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37M, small cases with all numbers written by hand. No other module of the step imports this one.
module CA37M.Controls where

open import Kics.Base
open import Kics.Runtime using (Tree ; ret ; choice ; fail)
import CA11J.Rounds
import CA20I.Counting
open import CA20J.Checkpoint using (all-of-it)
open import CA35M.Controls using (yes ; no ; one-each)
open import CA36M.Partial using (reserve)
open import CA36M.Real using (shown ; needs)
open import CA37M.Fits
open import CA37M.Places

------------------------------------------------------------------------
-- Before anything was seen

-- One transition is enough for a failure or for an answer. No search is over after two, whatever the first limit
-- is: the first one opens a choice, and there are two sides then.
not-two : (first : Nat) → can-end first [] 2 ≡ false
not-two zero    = refl
not-two (suc n) = refl
one-or-three : (first : Nat) → (can-end first [] 0 ≡ false) × ((can-end first [] 1 ≡ true) × (can-end (suc first) [] 3 ≡ true))
one-or-three zero    = refl , (refl , refl)
one-or-three (suc n) = refl , (refl , refl)
-- With the first limit 0 the choice has to wait for a new round, and that is a transition, too.
nor-three : (can-end 0 [] 3 ≡ false) × (can-end 0 [] 4 ≡ true)
nor-three = refl , refl

------------------------------------------------------------------------
-- After the first transition

-- It gave an answer: the search is over. It gave none: it is over, or two sides are left, or three transitions.
answer-first : (first : Nat) → possible first yes [] ≡ ends true nothing
answer-first zero    = refl
answer-first (suc n) = refl
silent-first : (first : Nat) → (possible (suc first) no [] ≡ ends true (just 2)) × (possible 0 no [] ≡ ends true (just 3))
silent-first n = refl , refl

------------------------------------------------------------------------
-- More

-- Two answers right behind the first transition are both sides, and the search is over.
both-sides : possible 1 no (yes ∷ yes ∷ []) ≡ ends true nothing
both-sides = refl
-- With one entry more in between it depends on the first limit. With 1 no third subtree can be opened in time.
the-limit-matters : (possible 1 no (no ∷ yes ∷ yes ∷ []) ≡ ends true nothing) × (possible 2 no (no ∷ yes ∷ yes ∷ []) ≡ ends true (just 1))
the-limit-matters = refl , refl
-- No search gives these replies.
no-search : (possible 1 no (yes ∷ yes ∷ yes ∷ []) ≡ ends false nothing) × (possible 0 no (yes ∷ []) ≡ ends false nothing)
no-search = refl , refl
-- The search can't be over here, and it can one transition later.
not-here : (possible 0 no (no ∷ no ∷ []) ≡ ends false (just 1)) × (possible 1 no (yes ∷ []) ≡ ends false (just 1))
not-here = refl , refl

-- After seven transitions there is still a gap: over now, or not before the tenth. Without the last answer there is
-- none. Three answers need that the second round began with four subtrees, or with none.
gap : (possible 2 no (no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ []) ≡ ends true (just 3)) × (possible 2 no (no ∷ no ∷ yes ∷ no ∷ yes ∷ no ∷ []) ≡ ends true (just 1))
gap = refl , refl
gap-by-number : let seen = no ∷ no ∷ no ∷ yes ∷ no ∷ yes ∷ yes ∷ [] in
  (can-end-at 2 seen 6 ≡ false) × ((can-end-at 2 seen 7 ≡ true) × ((can-end-at 2 seen 8 ≡ false) × ((can-end-at 2 seen 9 ≡ false) × (can-end-at 2 seen 10 ≡ true))))
gap-by-number = refl , (refl , (refl , (refl , refl)))

-- An answer that wasn't seen: the replies no yes yes are one end, and with the last one not looked at there are more.
not-looked-at : (can-end 1 (no ∷ yes ∷ yes ∷ []) 1 ≡ false) × (can-end 1 (no ∷ yes ∷ no ∷ []) 1 ≡ true)
not-looked-at = refl , refl

------------------------------------------------------------------------
-- Trees for them

-- `sound` makes them. One failure, a choice with two failures, and the same with a choice that was made before.
the-trees : (fst (sound 3 7 [] 1 refl) ≡ fail) × ((fst (sound 3 7 [] 3 refl) ≡ choice [] fail fail) × (fst (sound 3 7 [] 4 refl) ≡ choice [] (choice [] fail fail) fail))
the-trees = refl , (refl , refl)
-- The replies no yes yes, and the end there
two-answers : fst (sound 1 7 (no ∷ yes ∷ yes ∷ []) 0 refl) ≡ choice [] (ret 7) (ret 7)
two-answers = refl

------------------------------------------------------------------------
-- The credit

-- An answer at once, and three pages of one answer within 4 each. Without the end CA36M plans for 5. The search is
-- over, whether someone says so or not, and 1 is enough.
over-at-once : (reserve 0 (yes ∷ []) nothing (one-each 3) ≡ just 5) × (credit 3 0 [] (yes ∷ []) (one-each 3) ≡ just 1)
over-at-once = refl , refl
-- In the middle: T is 1, two answers were seen from there. With the first limit 1 it is over, with 5 it can go on
-- if a silent entry came before.
over-later : (credit 1 1 (no ∷ []) (yes ∷ yes ∷ []) (one-each 3) ≡ just 4) × ((reserve 1 (yes ∷ yes ∷ []) nothing (one-each 3) ≡ just 4)
           × ((credit 1 1 (no ∷ []) (yes ∷ yes ∷ []) (one-each 4) ≡ just 4) × (reserve 1 (yes ∷ yes ∷ []) nothing (one-each 4) ≡ just 8)))
over-later = refl , (refl , (refl , refl))
goes-on-there : credit 2 2 (no ∷ no ∷ []) (yes ∷ yes ∷ []) (one-each 4) ≡ reserve 2 (yes ∷ yes ∷ []) nothing (one-each 4)
goes-on-there = refl

-- A stated end that no search has gets a credit from CA36M, and none here: after one silent transition the end can't
-- be the next one.
no-such-end : (reserve 0 (no ∷ []) (just 2) (one-each 3) ≡ just 2) × ((credit-to 3 0 [] (no ∷ []) 1 (one-each 3) ≡ nothing) × (credit-to 3 0 [] (no ∷ []) 2 (one-each 3) ≡ just 3))
no-such-end = refl , (refl , refl)
-- Replies that no search gives have none, either.
no-replies : credit 0 0 [] (no ∷ yes ∷ []) (one-each 3) ≡ nothing
no-replies = refl

-- A guess that is possible and wrong. After no the search may be over after 3. This one goes on, and needs more.
longer : Tree Nat
longer = choice [] fail (choice (true ∷ []) (choice (true ∷ true ∷ []) fail fail) fail)
wrong-guess : (credit-to 3 0 [] (no ∷ []) 2 (one-each 3) ≡ just 3) × ((shown 3 0 1 longer ≡ no ∷ []) × ((all-of-it 3 longer ≡ 7) × ((needs 3 0 (one-each 3) longer ≡ 7) × (credit 3 0 [] (no ∷ []) (one-each 3) ≡ just 8))))
wrong-guess = refl , (shown-one , (refl , (needs-all , refl)))
  where
  opaque
    unfolding CA20I.Counting.more-counted CA11J.Rounds.more
    shown-one : shown 3 0 1 longer ≡ no ∷ []
    shown-one = refl
    needs-all : needs 3 0 (one-each 3) longer ≡ 7
    needs-all = refl
