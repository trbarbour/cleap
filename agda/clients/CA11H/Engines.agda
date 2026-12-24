{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA11H: the same four searches that are compiled, each with CA10A's small client
-- interface, which names neither a tree nor a search; and what a user of the query may
-- conclude from that interface alone.
module CA11H.Engines where

open import Kics.Base
open import Kics.Bag using (to; from; sym; trans; subst)
open import Kics.Runtime
open import Meaning.Demand using (nat; _⊗_)
open import CA10A.Answers using (Answers; founded; absent)
open import CA10A.FromSearch using (from-certificate)
open import CA10J.Searches
open import CA10J.Agreement using (one-outcome)
open import CA11H.Workload
open import CA11H.Linked
open import CA11H.Closed using (expected; closed)
open import CA11H.Exact using (Pays; change-yields)

served : (s : Store) (j : Join) (q : Query) (t b c fuel : Nat) → Answers {nat ⊗ nat} (source-of q t b c) (searchBy s j fuel (tree q t b c))
served s j q t b c fuel = subst (Answers {nat ⊗ nat} (source-of q t b c)) (sym (one-outcome s j fuel (tree q t b c)))
  (from-certificate {e = source-of q t b c} (certified q t b c fuel))

closed-by : (s : Store) (j : Join) (q : Query) (t b c fuel : Nat) → searchBy s j fuel (tree q t b c) ≡ expected q t b c fuel
closed-by s j q t b c fuel = trans (one-outcome s j fuel (tree q t b c)) (closed q t b c fuel)

module _ (t b c : Nat) {r : Outcome (Nat × Nat)} (a : Answers {nat ⊗ nat} (source-of tied t b c) r) where

  -- Whatever is returned pays, after a cut too.
  returned-pays : (x y : Nat) → (x , y) ∈ answers r → Pays t b c x y
  returned-pays x y m = to (change-yields t b c x y) (founded a m)

  -- "none" from a search that ended is a proof that nothing pays.
  none-pays : Exhausted (status r) → ((v : Nat × Nat) → v ∈ answers r → ⊥) → (x y : Nat) → Pays t b c x y → ⊥
  none-pays e h x y p = absent a e (x , y) (h (x , y)) (from (change-yields t b c x y) p)
