{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27O, what runs: CA26O's client with a choice of the way to the first key of all
-- draws. The two modes are kinds of evidence: all draws for the exact reply, and the sum's
-- keys for the improved one.
module CA27O.Use where

open import Kics.Base
open import Kics.Runtime hiding (run; Verdict)
open import CA19F.Program using (Point; keys-of)
open import CA19F.Package using (Route; hints-for; plain)
open import CA20F.Judge using (Verdict)
open import CA20F.Use using (Evidence)
open import CA22O.Use using (Indexes; gathering; solver; sum-keys; counted; made-on; from-outcome)
open import CA23Q.Use using (told-late; settled-late)
open import CA25A.Use using (led-by)
open import CA26O.Use using (leader)

private
  -- Only application in a proof. The compiled program makes the argument once (CA20H).
  once : {A B : Set} → (A → B) → A → B
  once f x = f x

-- The first key of CA19F's whole list, or alone by a walk, or from the list that an index makes
data Recovery : Set where
  from-list by-walk by-index : Recovery

first-of : Recovery → Point → List ID
first-of from-list P = keys-of P
first-of by-walk   P = leader false P
first-of by-index  P = leader true P

module _ (k m : Nat) (r : Recovery) (x : Indexes) (v : Evidence) where

  private
    quick-with : Nat → Point → List ID → List (Nat × Nat) × Verdict
    quick-with t P ks = once (told-late m (counted (gathering x) v P ks)) (made-on k m (solver x) (led-by (first-of r P) ks) t P)

    whole-with : Nat → Point → List ID → Outcome (Nat × Nat)
    whole-with t P ks = once (settled-late m (counted (gathering x) v P ks)) (made-on k m (solver x) (led-by (first-of r P) ks) t P)

  quick-from : Route → Tree (Nat × Nat) → List (Nat × Nat) × Verdict
  quick-from (hints-for t P) T = once (quick-with t P) (sum-keys (gathering x) P)
  quick-from plain           T = once from-outcome (search m [] T)

  whole-from : Route → Tree (Nat × Nat) → Outcome (Nat × Nat)
  whole-from (hints-for t P) T = once (whole-with t P) (sum-keys (gathering x) P)
  whole-from plain           T = search m [] T
