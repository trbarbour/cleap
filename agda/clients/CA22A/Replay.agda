{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA22A, the part that runs: the way back to a saved place in the search by rounds,
-- with nothing of the old pages. It makes the transitions of CA14G's `ask`, but an answer
-- that it comes to is dropped at once, and it doesn't count answers. So it isn't a request,
-- and gives a session alone. No proof is here; CA22A.Exact has them.
--
-- The number has to be one that this search spent, as CA20J's checkpoint of a history is.
-- A larger one isn't noticed: the end is all there is. A number from outside belongs in
-- CA20J's `resume`, which refuses such a one.
module CA22A.Replay where

open import Kics.Base
open import Kics.Runtime using (Tree)
open import CA14G.Machine using (Item; item; Waiting; module Keep)
open import CA11J.Rounds

skip    : {A : Set} → Nat → List (Item A) → List (Waiting A) → Session A
skip-on : {A : Set} → Nat → Keep.State A → Session A
skip zero    ps               ws         = session ps ws
skip (suc T) []               []         = session [] []
skip (suc T) []               ws@(_ ∷ _) = skip T (Keep.opened zero ws []) []
skip (suc T) (item n δ t ∷ p) ws         = skip-on T (Keep.advance [] ws n δ t p)
skip-on T (Keep.state _ ps ws) = skip T ps ws

-- Opaque for the reason given at CA11J.Rounds.more.
opaque
  after-transitions : {A : Set} → Nat → Session A → Session A
  after-transitions T (session ps ws) = skip T ps ws

-- From the beginning, as CA20J's `replay-all`, but without the answers.
back-to : {A : Set} (first : Nat) → Tree A → Nat → Session A
back-to first t T = after-transitions T (by-rounds first t)
