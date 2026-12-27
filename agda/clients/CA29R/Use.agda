{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29R, what runs: CA28B's request for the first solver budget that loses the status,
-- answered by the search that starts at the small budgets. The keys for the solver, the
-- evidence and the two limits are CA28B's.
module CA29R.Use where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import CA19F.Program using (Point)
open import CA19F.Package using (Route; hints-for; plain)
open import CA20F.Judge using (Priced)
open import CA20F.Use using (Evidence; priced)
open import CA28B.Limit using (longest-announced; quick-limit)
open import CA28B.Use public using (Loss; never; from; Keys; draws; the-sum; with-first; keys; knows-with)
open import CA29R.Search using (double; tried)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

-- Which of the two limits stops the search
data Bound : Set where
  heights announced : Bound

bound : Bound → (m t : Nat) (P : Point) (ks : List ID) → Nat
bound heights   m t P ks = quick-limit P
bound announced m t P ks = longest-announced ks m t P

private
  seek : Bound → (m t : Nat) (P : Point) (js : Priced) (ks : List ID) → Loss
  seek b m t P js ks = double (knows-with m t P js ks) (bound b m t P ks)

-- Without a package there is no solver, and the status is always known.
doubled : Bound → Keys → Evidence → (m : Nat) → Route → Loss
doubled b c v m (hints-for t P) = once (λ js → once (seek b m t P js) (keys c P)) (priced v P)
doubled b c v m plain           = never

-- The budgets that are tried for it
budgets : Bound → Keys → Evidence → (m : Nat) → Route → List Nat
budgets b c v m (hints-for t P) = tried (knows-with m t P (priced v P) (keys c P)) (bound b m t P (keys c P))
budgets b c v m plain           = []
