{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27K, closed cases with results written by hand, and faulty rules. The query is
-- 4 = x + 2 y with at most four ones and two coins: (4,0) at fuel 3, (2,1) and (0,2) at 5, and
-- the end of the search at 6.
module CA27K.Controls where

open import Kics.Base
open import Kics.Runtime using (Status; cut; exhausted)
open import CA27K.Accept
open import CA27K.Paid
open import CA27K.Client

four : Query
four = paying 0 4 4 2

verdicts : List (Step (Nat × Nat)) → List Verdict
verdicts []                = []
verdicts (step _ d _ ∷ ws) = d ∷ verdicts ws

private
  a b c : Nat × Nat
  a = 4 , 0
  b = 2 , 1
  c = 0 , 2

  begin : List Event → List (Step (Nat × Nat))
  begin = play strict four nothing-yet

  begin′ : List Event → List (Step (Nat × Nat))
  begin′ = play trimming four nothing-yet

-- All arrives, in order.
in-order : begin (here 3 ∷ here 5 ∷ here 6 ∷ []) ≡ step (mark 1 4 cut) taken (a ∷ []) ∷ step (mark 3 6 cut) taken (b ∷ c ∷ []) ∷ step (mark 3 7 exhausted) taken [] ∷ []
in-order = refl

-- The first reply is lost. The next one starts after a row that isn't here. One retry fills it.
lost : begin (told 1 5 ∷ here 5 ∷ []) ≡ step nothing-yet gap [] ∷ step (mark 3 6 cut) taken (a ∷ b ∷ c ∷ []) ∷ []
lost = refl

-- Every reply arrives twice.
repeated : (verdicts (begin (told 0 3 ∷ told 0 3 ∷ told 1 5 ∷ told 1 5 ∷ [])) ≡ taken ∷ stale ∷ taken ∷ stale ∷ [])
         × (handed (begin (told 0 3 ∷ told 0 3 ∷ told 1 5 ∷ told 1 5 ∷ [])) ≡ a ∷ b ∷ c ∷ [])
repeated = refl , refl

-- An early and a late reply to the same start, exchanged
reordered : begin (told 0 5 ∷ told 0 3 ∷ []) ≡ step (mark 3 6 cut) taken (a ∷ b ∷ c ∷ []) ∷ step (mark 3 6 cut) stale [] ∷ []
reordered = refl

-- Not exchanged: the later reply begins with a row that is here. The two rules differ.
partly-here : (begin (told 0 3 ∷ told 0 5 ∷ []) ≡ step (mark 1 4 cut) taken (a ∷ []) ∷ step (mark 1 4 cut) partly [] ∷ [])
            × (begin′ (told 0 3 ∷ told 0 5 ∷ []) ≡ step (mark 1 4 cut) taken (a ∷ []) ∷ step (mark 3 6 cut) taken (b ∷ c ∷ []) ∷ [])
partly-here = refl , refl

-- Limits 5 and 6 have the same three answers, and only the second one ends the search.
same-count : (begin (told 0 5 ∷ told 3 6 ∷ []) ≡ step (mark 3 6 cut) taken (a ∷ b ∷ c ∷ []) ∷ step (mark 3 7 exhausted) taken [] ∷ [])
           × (begin (told 0 6 ∷ told 3 5 ∷ []) ≡ step (mark 3 7 exhausted) taken (a ∷ b ∷ c ∷ []) ∷ step (mark 3 7 exhausted) stale [] ∷ [])
same-count = refl , refl

-- A reply of 5 = x + 2 y that would fit by its number
other-query : begin (told 0 3 ∷ foreign 1 6 ∷ here 6 ∷ []) ≡ step (mark 1 4 cut) taken (a ∷ []) ∷ step (mark 1 4 cut) other [] ∷ step (mark 3 7 exhausted) taken (b ∷ c ∷ []) ∷ []
other-query = refl

-- No fuel, no solution
edges : (begin (here 0 ∷ here 6 ∷ []) ≡ step (mark 0 1 cut) taken [] ∷ step (mark 3 7 exhausted) taken (a ∷ b ∷ c ∷ []) ∷ [])
      × (play strict (paying 0 3 0 1) nothing-yet (here 0 ∷ here 1 ∷ []) ≡ step (mark 0 1 cut) taken [] ∷ step (mark 0 2 exhausted) taken [] ∷ [])
edges = refl , refl

------------------------------------------------------------------------
-- Faulty rules

rows : Message Query (Nat × Nat) → List (Nat × Nat)
rows (message _ _ _ vs _) = vs

ends : Message Query (Nat × Nat) → Status
ends (message _ _ _ _ s) = s

-- 1. Appending what arrives: a repeated reply gives a row twice.
append-all : List (Message Query (Nat × Nat)) → List (Nat × Nat)
append-all []       = []
append-all (r ∷ rs) = rows r ++ append-all rs

append-twice : (append-all (serve four 0 3 ∷ serve four 0 3 ∷ []) ≡ a ∷ a ∷ []) × (append-all (serve four 0 3 ∷ serve four 1 5 ∷ []) ≡ a ∷ b ∷ c ∷ [])
append-twice = refl , refl

-- 2. "The status that arrives last holds." The replies of `same-count`, in both orders
last-status : Status → List (Message Query (Nat × Nat)) → Status
last-status s []       = s
last-status _ (r ∷ rs) = last-status (ends r) rs

falls-back : (last-status cut (serve four 3 6 ∷ serve four 3 5 ∷ []) ≡ cut) × (last-status cut (serve four 3 5 ∷ serve four 3 6 ∷ []) ≡ exhausted)
falls-back = refl , refl

-- 3. "A reply without rows tells nothing." This one ends the search.
empty-tells : (rows (serve four 3 6) ≡ []) × (accept same strict four (mark 3 6 cut) (serve four 3 6) ≡ step (mark 3 7 exhausted) taken [])
empty-tells = refl , refl

-- 4. The label doesn't show that the rows are right. A reply with a wrong row is taken.
wrong : Nat × Nat
wrong = 9 , 9

wrong-row : accept same strict four nothing-yet (message four 0 3 (wrong ∷ []) cut) ≡ step (mark 1 4 cut) taken (wrong ∷ [])
wrong-row = refl

-- 5. With the strict rule a request can be overtaken: made at 0, it arrives after a row has.
-- `trimming` still uses it.
overtaken : (last nothing-yet (begin (told 0 3 ∷ told 0 6 ∷ [])) ≡ mark 1 4 cut) × (last nothing-yet (begin′ (told 0 3 ∷ told 0 6 ∷ [])) ≡ mark 3 7 exhausted)
overtaken = refl , refl
