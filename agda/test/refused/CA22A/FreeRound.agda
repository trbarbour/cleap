{-# OPTIONS --safe --cubical-compatible #-}

-- A way back that opens a round without counting it. For the number 4 it is a transition
-- too far. The tree waits after 1 transition, a round opens with the 2nd, and the failure
-- on the left is the 3rd.
-- expect: UnequalTerms
-- because: [] != item 0 ((a , true) ∷ []) (ret 1) ∷ []
module CA22A.FreeRound where

open import Kics.Base
open import Kics.Runtime
open import CA11E.Controls using (a)
open import CA14G.Machine using (Item; item; Waiting; module Keep)
open import CA11J.Rounds
open import CA22A.Replay

free : {A : Set} → Nat → List (Item A) → List (Waiting A) → Session A
free zero    ps               ws         = session ps ws
free (suc T) []               []         = session [] []
free (suc T) []               ws@(_ ∷ _) = free-one T (Keep.opened zero ws [])
  where
  -- The first transition of the new round is made at once.
  free-one : {A : Set} → Nat → List (Item A) → Session A
  free-one T []               = session [] []
  free-one T (item n δ t ∷ p) = on (Keep.advance [] [] n δ t p)
    where
    on : Keep.State _ → Session _
    on (Keep.state _ ps ws) = skip T ps ws
free (suc T) (item n δ t ∷ p) ws         = on (Keep.advance [] ws n δ t p)
  where
  on : Keep.State _ → Session _
  on (Keep.state _ ps ws) = free T ps ws

one-side : Tree Nat
one-side = choice a fail (ret 1)

accepted : skip 3 (item 0 [] one-side ∷ []) [] ≡ session (item 0 ((a , true) ∷ []) (ret 1) ∷ []) []
accepted = refl

refused : free 3 (item 0 [] one-side ∷ []) [] ≡ session (item 0 ((a , true) ∷ []) (ret 1) ∷ []) []
refused = refl
