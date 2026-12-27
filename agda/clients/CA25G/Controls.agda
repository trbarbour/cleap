{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25G, closed cases with the marks written by hand, and refuted stronger claims.
-- The blocks of a plan are 0, 1, 2 and so on from the left.
module CA25G.Controls where

open import Kics.Base
open import Kics.Runtime using (Status ; exhausted ; cut ; _≤_)
open import CA13D.General using (size)
open import CA14C.Program hiding (program)
open import CA19B.Plan
open import CA19B.Controls using (a ; b ; c ; contrary ; refuse ; sevens)
open import CA24I.Session
open import CA25G.Marked
open import CA25G.Right

-- For each request, what is priced and what is replied
told : {A : Set} {f : Nat} {δ : _} → Run {Nat} {A} f δ → List (List Nat × Reply A)
told (end S)      = []
told (did is a r) = (is , a) ∷ told r

on-plan : {A : Set} → Nat → Plan A → List Request → List (List Nat × Reply A)
on-plan f p rs = told (run f [] rs (open-marked p))

------------------------------------------------------------------------
-- 1. Cases

-- The status prices what the page has left, and then nothing is priced again.
in-turns : on-plan 2 (sevens a b) (a-page 0 ∷ a-page 1 ∷ the-status ∷ the-status ∷ a-page 5 ∷ the-status ∷ [])
         ≡ ([] , these []) ∷ (0 ∷ [] , these (7 ∷ [])) ∷ (1 ∷ [] , it-is exhausted) ∷ ([] , it-is exhausted) ∷ ([] , these (7 ∷ 7 ∷ [])) ∷ ([] , it-is exhausted) ∷ []
in-turns = refl

-- The same block at three places, without a draw of its own: it is priced at each place.
seven : Plan Nat
seven = block 0 tt [] λ _ → 7

three-places : Plan Nat
three-places = split a seven (split b seven seven)

same-blocks : on-plan 2 three-places (a-page 1 ∷ a-page 1 ∷ a-page 1 ∷ the-status ∷ [])
            ≡ (0 ∷ [] , these (7 ∷ [])) ∷ (1 ∷ [] , these (7 ∷ [])) ∷ (2 ∷ [] , these (7 ∷ [])) ∷ ([] , it-is exhausted) ∷ []
same-blocks = refl

-- An early cut. The status stops at block 0, and block 1 stays open. No later question for
-- the status goes on with it. A page does, and finds an answer there.
early-cut : on-plan 1 (split a (block 1 (b , tt) [] λ _ → 7) (split c (block 1 (b , tt) [] λ _ → 8) seven)) (the-status ∷ the-status ∷ a-page 1 ∷ the-status ∷ [])
          ≡ (0 ∷ [] , it-is cut) ∷ ([] , it-is cut) ∷ (1 ∷ 2 ∷ [] , these []) ∷ ([] , it-is cut) ∷ []
early-cut = refl

cut-then-paid : on-plan 1 (split a (block 1 (b , tt) [] λ _ → 7) (block 0 tt [] λ _ → 8)) (the-status ∷ the-status ∷ a-page 1 ∷ the-status ∷ [])
              ≡ (0 ∷ [] , it-is cut) ∷ ([] , it-is cut) ∷ (1 ∷ [] , these (8 ∷ [])) ∷ ([] , it-is cut) ∷ []
cut-then-paid = refl

-- Blocks without an answer are priced by the page that passes them, once.
no-answer : on-plan 2 (split a (block 0 tt refuse λ _ → 7) (block 1 (b , tt) contrary λ _ → 8)) (a-page 1 ∷ a-page 1 ∷ the-status ∷ [])
          ≡ (0 ∷ 1 ∷ [] , these []) ∷ ([] , these []) ∷ ([] , it-is exhausted) ∷ []
no-answer = refl

-- A block behind a decision that was made otherwise has no price. It is looked at and noted.
other-side : told (run 1 ((a , true) ∷ []) (a-page 1 ∷ the-status ∷ []) (open-marked (sevens a b))) ≡ (0 ∷ 1 ∷ [] , these (7 ∷ [])) ∷ ([] , it-is exhausted) ∷ []
other-side = refl

------------------------------------------------------------------------
-- 2. "Once" holds for one line of sessions and not for all uses of a value.

start : Marked {Nat} {Nat}
start = open-marked (sevens a b)

-- The status is asked twice, the second time of the old session.
twice-asked : List Nat
twice-asked = all-notes (run 2 [] (the-status ∷ []) start) ++ all-notes (run 2 [] (the-status ∷ []) start)

old-session : (occurs 0 twice-asked ≡ 2) × (occurs 1 twice-asked ≡ 2)
old-session = refl , refl

one-line : (occurs 0 (all-notes (run 2 [] (the-status ∷ the-status ∷ []) start)) ≡ 1) × (occurs 1 (all-notes (run 2 [] (the-status ∷ the-status ∷ []) start)) ≡ 1)
one-line = refl , refl

fork-not-once : ((S : Marked {Nat} {Nat}) (rs qs : List Request) (i : Nat) → occurs i (all-notes (run 2 [] rs S) ++ all-notes (run 2 [] qs S)) ≤ 1) → ⊥
fork-not-once h = h start (the-status ∷ []) (the-status ∷ []) 0

-- A page and a status from one session: the page's part is done twice.
fork : (all-notes (run 2 [] (a-page 1 ∷ []) start) ≡ 0 ∷ []) × (all-notes (run 2 [] (the-status ∷ []) start) ≡ 0 ∷ 1 ∷ [])
fork = refl , refl

------------------------------------------------------------------------
-- 3. "The status prices all blocks." It stops at the first one that isn't paid.

status-all : ((p : Plan Nat) (f : Nat) → size (all-notes (run f [] (the-status ∷ []) (open-marked p))) ≡ size (branches p)) → ⊥
status-all h = differ (h (sevens a b) 0)
  where
  differ : 1 ≡ 2 → ⊥
  differ ()

status-paid : size (all-notes (run 2 [] (the-status ∷ []) start)) ≡ size (branches (sevens a b))
status-paid = refl
