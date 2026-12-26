{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA19J, small sessions with marks, checkpoints and logs. The number of transitions is
-- written by hand everywhere.
module CA19J.Controls where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Runtime
open import CA11F.Machine using (length)
open import CA11E.Controls using (a)
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA12A.Controls using (deep; failing)
open import CA17A.Controls using (split; pairs)
open import CA17A.Order using (Success)
open import CA17A.Sorting using (map)
open import CA17A.Words using (Word; word)
open import CA18A.Controls using (plenty; short; long; next-words)
open import CA19J.Marks
open import CA19J.Runs

-- With 0 as the quota nothing happens, at any session.
nothing-done : {A : Set} (k : Nat) (s : Session A) → more (k answers-within 0) s ≡ ([] , s)
nothing-done zero    s rewrite more-is zero 0 s    = refl
nothing-done (suc k) s rewrite more-is (suc k) 0 s = refl

-- What a mark says of the answers to come.
values : {t : Tree Nat} → Mark t → List Nat
values m = map fst (suffix m)
words-of : {t : Tree Nat} → Mark t → List Word
words-of {t} m = map (word [] t) (suffix m)

------------------------------------------------------------------------
-- One mark, two next replies

-- `deep` has the answers 2 and 1, at prices 1 and 3. Both clients got the 2. The second one
-- then spent three transitions more, and found nothing.
patient hasty small : List Request
hasty   = 1 answers-within plenty ∷ []
patient = 1 answers-within plenty ∷ 1 answers-within 3 ∷ []
small   = 1 answers-within 2 ∷ []

next-reply : List Request → List Nat
next-reply rs = fst (serve small (snd (serve rs (by-rounds 1 deep))))

opaque
  unfolding more-is

  one-mark : (marked-at 1 deep hasty ≡ from-limit 1 after 1) × (marked-at 1 deep patient ≡ from-limit 1 after 1)
  one-mark = refl , refl

  two-replies : (next-reply hasty ≡ []) × (next-reply patient ≡ 1 ∷ [])
  two-replies = refl , refl

------------------------------------------------------------------------
-- A checkpoint brings back the second session, and the mark only the first

opaque
  unfolding more-is

  spent-here : (spent hasty (by-rounds 1 deep) ≡ 3) × (spent patient (by-rounds 1 deep) ≡ 6) × (quotas patient ≡ 103)
  spent-here = refl , (refl , refl)

  as-numbers : checkpoint 1 deep patient ≡ from-limit 1 after 1 having-spent 6
  as-numbers = refl

  goes-on-here : fst (serve small (snd (replay-all {t = deep} (from-limit 1 after 1 having-spent 6)))) ≡ 1 ∷ []
  goes-on-here = refl

  -- Going back to the mark ends at the last answer. The three transitions after it are to be done again.
  by-the-mark : locate (marked-at 1 deep patient) 6 ≡ at (snd (serve hasty (by-rounds 1 deep)))
  by-the-mark = refl

  all-again : repeated 1 deep patient ≡ 6
  all-again = refl

------------------------------------------------------------------------
-- Failures before an answer

-- All within the first limit: seven transitions that find nothing on the left, and then the answer.
hidden : Tree Nat
hidden = choice a (failing 2 (right a)) (ret 7)

opaque
  unfolding more-is

  nothing-yet : (marked-at 3 hidden (1 answers-within 5 ∷ []) ≡ marked-at 3 hidden []) × (spent (1 answers-within 5 ∷ []) (by-rounds 3 hidden) ≡ 5)
  nothing-yet = refl , refl

  -- The checkpoint has what was spent, though no answer was delivered.
  then-found : (fst (serve (1 answers-within 4 ∷ []) (snd (replay-all (checkpoint 3 hidden (1 answers-within 5 ∷ []))))) ≡ 7 ∷ [])
    × (fst (serve (1 answers-within 4 ∷ []) (by-rounds 3 hidden)) ≡ [])
  then-found = refl , refl

  -- Quota 0: the beginning is found at once, any other place isn't.
  no-quota : (locate {t = deep} (from-limit 1 after 0) 0 ≡ at (by-rounds 1 deep)) × (locate {t = deep} (from-limit 1 after 1) 0 ≡ unfinished)
  no-quota = refl , refl

------------------------------------------------------------------------
-- Equal answers. The mark counts occurrences, so it knows which 7 is next. The value 7 doesn't.

which-seven : (words-of {pairs} (from-limit 1 after 0) ≡ (false ∷ false ∷ []) ∷ (true ∷ false ∷ []) ∷ [])
  × (words-of {pairs} (from-limit 1 after 1) ≡ (true ∷ false ∷ []) ∷ []) × (values {pairs} (from-limit 1 after 1) ≡ 7 ∷ [])
which-seven = refl , (refl , refl)

------------------------------------------------------------------------
-- The same numbers, read for something else

-- For another tree they are a mark too, and nothing in them says that it is the wrong one.
-- Even the values to come may agree, and the derivations differ.
other-tree : (values {deep} (from-limit 1 after 1) ≡ 1 ∷ []) × (values {split} (from-limit 1 after 1) ≡ 1 ∷ 2 ∷ [])
other-tree = refl , refl
same-values : (values {short} (from-limit 1 after 0) ≡ values {long} (from-limit 1 after 0))
  × (words-of {short} (from-limit 1 after 0) ≡ (true ∷ []) ∷ []) × (words-of {long} (from-limit 1 after 0) ≡ (true ∷ true ∷ []) ∷ [])
same-values = refl , (refl , refl)

-- With another first limit, a client that got 3 gets it once more, and never gets 1.
other-limit : (values {split} (from-limit 1 after 0) ≡ 3 ∷ 1 ∷ 2 ∷ []) × (values {split} (from-limit 2 after 1) ≡ 2 ∷ 3 ∷ [])
other-limit = refl , refl

------------------------------------------------------------------------
-- Out of range. `pairs` has two answers.

opaque
  unfolding more-is

  the-end : (locate {t = pairs} (from-limit 1 after 2) plenty ≡ at (snd (serve (2 answers-within plenty ∷ []) (by-rounds 1 pairs)))) × (suffix {t = pairs} (from-limit 1 after 2) ≡ [])
  the-end = refl , refl
  past-it : (locate {t = pairs} (from-limit 1 after 3) plenty ≡ beyond) × (suffix {t = pairs} (from-limit 1 after 3) ≡ [])
  past-it = refl , refl
  not-known : locate {t = pairs} (from-limit 1 after 3) 7 ≡ unfinished
  not-known = refl

------------------------------------------------------------------------
-- What replay costs a client that reads one answer at a time and keeps only checkpoints

-- Before the second page it repeats 3 transitions, and 5 before the third.
one-by-one : Nat → List Request
one-by-one zero    = []
one-by-one (suc n) = 1 answers-within plenty ∷ one-by-one n

opaque
  unfolding more-is

  each-page : (repeated 1 split (one-by-one 1) ≡ 3) × (repeated 1 split (one-by-one 2) ≡ 5) × (spent (one-by-one 3) (by-rounds 1 split) ≡ 6)
  each-page = refl , (refl , refl)
