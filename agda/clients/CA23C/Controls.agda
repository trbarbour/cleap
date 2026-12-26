{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23C, small cases with results written by hand. `deep` (CA12A) has the answers 2
-- and 1, after 3 and 8 of its 9 transitions. The last one is a failure.
--
-- Two faulty kinds of notes are here: the answers of the next q transitions without their
-- times, and notes that don't say whether the search is over.
module CA23C.Controls where

open import Kics.Base
open import Kics.Bag using (Discrete; Dec; yes; no; cong)
open import Kics.Runtime
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA12A.Controls using (deep)
open import CA13D.Arithmetic using (_-_)
open import CA19J.Runs using (stepped; used-by)
open import CA23C.Trace
open import CA23C.Exact
open import CA23C.Origins

-- The place after T transitions.
from : Nat → Session Nat
from T = snd (stepped T (by-rounds 1 deep))

numbers : Discrete Nat
numbers zero    zero    = yes refl
numbers zero    (suc n) = no λ ()
numbers (suc m) zero    = no λ ()
numbers (suc m) (suc n) = by (numbers m n)
  where
  by : Dec (m ≡ n) → Dec (suc m ≡ suc n)
  by (yes e) = yes (cong suc e)
  by (no d)  = no λ e → d (cong (_- 1) e)

-- The least budget that shows a difference.
least-budget : (q : Nat) (x y : Session Nat) → Maybe Nat
least-budget q x y = by (search-difference numbers q x y)
  where
  by : (trace q x ≡ trace q y) ⊎ First-difference q x y → Maybe Nat
  by (inl _)       = nothing
  by (inr (j , _)) = just j

------------------------------------------------------------------------
-- The two faulty kinds

untimed : Trace Nat → List Nat
untimed (silent t)   = untimed t
untimed (yields v t) = v ∷ untimed t
untimed _            = []

endless : Trace Nat → List (Maybe Nat)
endless (silent t)   = nothing ∷ endless t
endless (yields v t) = just v ∷ endless t
endless _            = []

------------------------------------------------------------------------
-- The notes

whole : trace 9 (from 0) ≡ silent (silent (yields 2 (silent (silent (silent (silent (yields 1 (silent ended))))))))
whole = refl

no-further : (trace 2 (from 0) ≡ silent (silent going)) × ((trace 0 (from 0) ≡ going) × (trace 0 (from 9) ≡ ended))
no-further = refl , (refl , refl)

------------------------------------------------------------------------
-- As much left, and another answer. Two transitions show it. Statuses alone never do.

one-answer : Nat → Session Nat
one-answer v = by-rounds 1 (choice [] (ret v) fail)

other-answer : (trace 1 (one-answer 5) ≡ trace 1 (one-answer 6)) × (least-budget 9 (one-answer 5) (one-answer 6) ≡ just 2)
other-answer = refl , refl

opaque
  unfolding more-is

  shown-by : (replies (steps 2) (one-answer 5) ≡ ([] , cut) ∷ ([] , cut) ∷ (5 ∷ [] , cut) ∷ []) × (replies (steps 2) (one-answer 6) ≡ ([] , cut) ∷ ([] , cut) ∷ (6 ∷ [] , cut) ∷ [])
  shown-by = refl , refl

  ----------------------------------------------------------------------
  -- A failure after the last answer. A look shows it, with no transition at all.

  last-failure : (replies (steps 0) (from 8) ≡ ([] , cut) ∷ []) × ((replies (steps 0) (from 9) ≡ ([] , exhausted) ∷ []) × (least-budget 9 (from 8) (from 9) ≡ just 0))
  last-failure = refl , (refl , refl)

  ----------------------------------------------------------------------
  -- Nothing wanted costs nothing, whatever the quota is. One answer wanted stops at it.

  nothing-wanted : (replies ((0 answers-within 5) ∷ []) (from 0) ≡ ([] , cut) ∷ []) × (used-by (0 answers-within 5) (from 0) ≡ 0)
  nothing-wanted = refl , refl
  satisfied-early : (replies ((1 answers-within 7) ∷ []) (from 2) ≡ (2 ∷ [] , cut) ∷ []) × ((used-by (1 answers-within 7) (from 2) ≡ 1) × (read 1 7 (trace 7 (from 2)) ≡ reading (2 ∷ []) 1 (trace 6 (from 3))))
  satisfied-early = refl , (refl , refl)

  ----------------------------------------------------------------------
  -- FAULTY: only the answers of the next q transitions, without their times. From 0 and
  -- from 1 the next 3 have the answer 2, and a caller with 3 tells them apart.

  without-times : (untimed (trace 3 (from 0)) ≡ untimed (trace 3 (from 1))) × (least-budget 3 (from 0) (from 1) ≡ just 2)
  without-times = refl , refl

  -- FAULTY: without the end. 8 and 9 have the same notes for q = 0, and the look differs.
  without-end : (endless (trace 0 (from 8)) ≡ endless (trace 0 (from 9))) × (least-budget 0 (from 8) (from 9) ≡ just 0)
  without-end = refl , refl

------------------------------------------------------------------------
-- Repeated values. The tree has 7 three times, after 2, 4 and 5 transitions. After 1 and
-- after 3 the next transition gives a 7 and there is more. For the values these places are
-- alike with one transition. A reader who learns the paths sees two different answers.

sevens : Tree Nat
sevens = choice [] (ret 7) (choice (true ∷ []) (ret 7) (ret 7))

place : {A : Set} → Tree A → Nat → Session A
place t T = snd (stepped T (by-rounds 2 t))

same-value : trace 1 (place sevens 1) ≡ trace 1 (place sevens 3)
same-value = refl
other-origin : (trace 1 (place (labelled [] sevens) 1) ≡ yields (false ∷ [] , 7) going) × (trace 1 (place (labelled [] sevens) 3) ≡ yields (false ∷ true ∷ [] , 7) going)
other-origin = refl , refl
-- With one transition more the values differ as well: a choice, or a third 7.
two-steps : least-budget 9 (place sevens 1) (place sevens 3) ≡ just 2
two-steps = refl
