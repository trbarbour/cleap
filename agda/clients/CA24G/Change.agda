{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24G, the generated query without a fee: CA11H's `change`, x + 2 y = t with the ones
-- drawn first. With every fuel it returns the front of the line of solutions. The link to the
-- program is CA13D.Tied, and is used here only.
module CA24G.Change where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong)
open import Kics.Runtime using (Outcome; outcome; answers; status)
open import CA11H.Workload using (tied; result)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA13D.Draws using (request; ended)
open import CA13D.General using (general)
open import CA13D.Tied using (change-interval; change-ends)
open import CA24G.Runs
open import CA24G.Price

affords : (b c fuel : Nat) → Nat × Nat → Bool
affords b c = within (price b c)

is-request : (t b c fuel : Nat) → result tied t b c fuel ≡ request 1 t b c fuel
is-request t b c fuel = trans (change-interval t b c fuel) (sym (general 0 t b c fuel))

change-answers : (t b c fuel : Nat) → answers (result tied t b c fuel) ≡ front (affords b c fuel) (line 1 t b c)
change-answers t b c fuel = trans (cong answers (is-request t b c fuel)) (request-front 0 t b c fuel)

-- Answers in order, each as often as the search returns it, and the status
change-front : (t b c fuel : Nat) → result tied t b c fuel ≡ outcome (front (affords b c fuel) (line 1 t b c)) (ended ((b + c) ≤ᵇ fuel))
change-front t b c fuel = trans (cong (λ vs → outcome vs (status (result tied t b c fuel))) (change-answers t b c fuel))
  (cong (outcome (front (affords b c fuel) (line 1 t b c))) (change-ends t b c fuel))

-- What a cut has lost is one piece at the end of the line. There is no hole.
lost : (t b c fuel : Nat) → List (Nat × Nat)
lost t b c fuel = beyond (affords b c fuel) (line 1 t b c)

no-hole : (t b c fuel : Nat) → answers (result tied t b c fuel) ++ lost t b c fuel ≡ line 1 t b c
no-hole t b c fuel = trans (cong (_++ lost t b c fuel) (change-answers t b c fuel)) (front-beyond (affords b c fuel) (line 1 t b c))
