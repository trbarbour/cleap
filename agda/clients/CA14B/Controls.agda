{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14B, policies on small trees. The results are written by hand. The end of
-- the file uses the machine directly, to show what goes wrong outside the loop.
module CA14B.Controls where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11F.Machine
open import CA11F.Work using (work)
open import CA14B.Policy
open import CA14B.Loop
open import CA14B.Correct

a b c : ID
a = []
b = left []
c = right []

------------------------------------------------------------------------
-- Policies

-- q + 1 transitions each time.
steady : {A : Set} → Nat → Policy A ⊤
steady q = policy tt λ _ _ _ → tt , more q

-- One transition each time, and a stop at the first answer.
first : {A : Set} → Policy A ⊤
first = policy tt λ { _ [] _ → tt , more 0 ; _ (_ ∷ _) _ → tt , stop }

-- An empty chunk makes the next quota larger, an answer makes it small again.
adaptive : {A : Set} → Policy A Nat
adaptive = policy 0 λ { q [] _ → suc (q + q) , more q ; _ (_ ∷ _) _ → 0 , more 0 }

-- A number of requests of one transition, then a stop.
patience : {A : Set} → Nat → Policy A Nat
patience k = policy k λ { zero _ _ → zero , stop ; (suc k) _ _ → k , more 0 }

-- It keeps all that it is shown.
record-all : {A : Set} → Policy A (List (List A × Phase))
record-all = policy [] λ log vs p → log ++ ((vs , p) ∷ []) , more 1

------------------------------------------------------------------------
-- Equal answers: one choice and two leaves, so three transitions

twins : Tree Nat
twins = choice a (ret 4) (ret 4)

each-alone : consume (steady 0) 1 [] twins ≡ ([] ,, [] ,, (4 ∷ []) ,, last (4 ∷ []) (completed exhausted) tt)
each-alone = refl

-- The first of two equal answers, and a stop before the other.
one-of-two : consume first 1 [] twins ≡ ([] ,, [] ,, last (4 ∷ []) stopped tt)
one-of-two = refl

-- The run ends on its last transition, whether the quota was right or too large. The
-- last chunk is there, and a policy that asks for more after it gets nothing.
exactly beyond : Run Nat ⊤
exactly = consume (steady 2) 1 [] twins
beyond  = consume (steady 1000000) 1 [] twins
on-the-last : (exactly ≡ ([] ,, last (4 ∷ 4 ∷ []) (completed exhausted) tt)) × (beyond ≡ exactly)
on-the-last = refl , refl

-- One transition less: a second request is needed for the last leaf.
one-short : consume (steady 1) 1 [] twins ≡ ([] ,, (4 ∷ []) ,, last (4 ∷ []) (completed exhausted) tt)
one-short = refl

-- A stop at the moment of completion is a completion. After three requests nothing
-- is pending; after two something is.
too-late : consume (patience 3) 1 [] twins ≡ ([] ,, [] ,, (4 ∷ []) ,, last (4 ∷ []) (completed exhausted) 0)
too-late = refl
in-time : consume (patience 2) 1 [] twins ≡ ([] ,, [] ,, last (4 ∷ []) stopped 0)
in-time = refl

-- What a policy is shown: the chunks of the run, and pauses until the end.
shown : final (consume record-all 1 [] twins) ≡ ([] , paused) ∷ (4 ∷ [] , paused) ∷ (4 ∷ [] , finished exhausted) ∷ []
shown = refl

------------------------------------------------------------------------
-- What isn't looked at

-- Up to the stop, the run is the same for any right child: these hold by computation,
-- with `t` a variable.
rest-unseen : (t : Tree Nat) → consume first 1 [] (choice a (ret 4) t) ≡ ([] ,, [] ,, last (4 ∷ []) stopped tt)
rest-unseen t = refl

-- And without a stop, the chunks so far are there before the rest.
begins : {P : Set} → Nat → Run Nat P → List (List Nat)
begins zero    _            = []
begins (suc k) (last vs _ _) = vs ∷ []
begins (suc k) (vs ,, r)    = vs ∷ begins k r
rest-unseen-yet : (t : Tree Nat) → begins 3 (consume (steady 0) 1 [] (choice a (ret 4) t)) ≡ [] ∷ [] ∷ (4 ∷ []) ∷ []
rest-unseen-yet t = refl

------------------------------------------------------------------------
-- A failing prefix: five transitions without an answer, then two answers

late : Tree Nat
late = choice a fail (choice b fail (choice c (ret 5) (ret 6)))

-- Quotas of 1, 2 and 4 transitions.
grows : consume adaptive 3 [] late ≡ ([] ,, [] ,, [] ,, last (5 ∷ 6 ∷ []) (completed exhausted) 0)
grows = refl

-- With an answer between failures: 1, 2 and 4 transitions, and 1 again after the 5.
mixed : Tree Nat
mixed = choice a fail (choice b (ret 5) (choice c fail (choice (left b) fail (ret 6))))
small-again : consume adaptive 4 [] mixed ≡ ([] ,, [] ,, [] ,, (5 ∷ []) ,, [] ,, last (6 ∷ []) (completed exhausted) 0)
small-again = refl

-- The least quota takes a request for each transition: the bound is reached.
all-asked : (asked (consume (steady 0) 3 [] late) ≡ 7) × (work (start 3 [] late) ≡ 7)
all-asked = refl , refl

-- An empty result at a stop says nothing about the answers.
gave-up : (consume (patience 5) 3 [] late ≡ ([] ,, [] ,, [] ,, [] ,, [] ,, last [] stopped 0)) × (answers (search 3 [] late) ≡ 5 ∷ 6 ∷ [])
gave-up = refl , refl

------------------------------------------------------------------------
-- A cut with work pending: the left child lies too deep, the right one doesn't

deep : Tree Nat
deep = choice a (choice b (ret 1) (ret 2)) (ret 3)

-- After two transitions the machine has met the cut. The policy is told of a pause,
-- since the status can't be final yet, and a stopped run doesn't have it.
cut-passed : resume 2 (start 1 [] deep) ≡ state [] cut (item 0 ((a , true) ∷ []) (ret 3) ∷ [])
cut-passed = refl
stopped-there : consume (patience 2) 1 [] deep ≡ ([] ,, [] ,, last [] stopped 0)
stopped-there = refl
cut-at-the-end : consume (steady 1) 1 [] deep ≡ ([] ,, [] ,, last (3 ∷ []) (completed cut) tt)
cut-at-the-end = refl

------------------------------------------------------------------------
-- Outside the loop

-- A quota of zero does nothing, however often it is given. A loop with this quota
-- wouldn't end, and no request stands for it.
idle : {A : Set} → Nat → State A → State A
idle zero    σ = σ
idle (suc k) σ = idle k (resume 0 σ)
idle-stays : {A : Set} (k : Nat) (σ : State A) → idle k σ ≡ σ
idle-stays zero    σ = refl
idle-stays (suc k) σ = idle-stays k σ

-- With the states in hand, a client can go on twice from the same one. Then one leaf
-- is given out twice, although every step was right.
apart : Tree Nat
apart = choice a (ret 1) (ret 2)
held : State Nat
held = snd (collect (resume 2 (start 1 [] apart)))
replayed : fst (collect (resume 1 held)) ++ fst (collect (resume 1 held)) ≡ 2 ∷ 2 ∷ []
replayed = refl
not-from-a-run : {P : Set} (π : Policy Nat P) (s : Status) → ending (consume π 1 [] apart) ≡ completed s → given (consume π 1 [] apart) ≡ 1 ∷ 2 ∷ []
not-from-a-run π s e = cong answers (at-completion π 1 [] apart e)

-- Two runs are two lists. Whoever sends both on has sent each answer twice, and the
-- theorems speak of one run.
twice : given (consume (steady 0) 1 [] apart) ++ given (consume (steady 5) 1 [] apart) ≡ 1 ∷ 2 ∷ 1 ∷ 2 ∷ []
twice = refl
