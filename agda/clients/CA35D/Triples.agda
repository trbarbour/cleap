{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35D, what computes: CA34H's test with a weaker condition. CA34H stops at four members of which no two are apart. But
-- no tuple is in four members either if three of them share nothing. So four members only stop this test if the ledger
-- knows that each three of them share something. Then
--
--   the union  =  (all single members + all triples) - all pairs
--
-- holds just as before. The triples of neighbours are read for the sum anyway, so the weaker condition asks for no
-- question of its own. A triple without an exact answer is evidence for nothing: it is lacking. Nothing is solved here.

module CA35D.Triples where

open import Kics.Base
open import CA13D.Arithmetic using (choose)
open import CA13H.Language using (Var)
open import CA29D.Forest using (Family)
open import CA30R.Ledger using (Ledger)
open import CA30R.Spend using (Question ; triple)
open import CA31E.Resume using (unasked)
open import CA32P.Escape using (known)
open import CA33D.Classes using (is-zero ; read ; all-singles)
open import CA34H.Cliques public using (Four ; four ; Groups ; below ; pairs-in ; triples-in ; all-groups ; decided ; closed-by)
-- The verdict is CA34H's. Four that are named have more against them here: see `uncovered-in`.
open import CA34H.Cliques public using (Verdict ; number-is ; lacking) renaming (crowded to uncovered)

private variable
  A B : Set
  n : Nat

-- Is this answered, and not with 0?
some-in : Family Nat n → Ledger n → Question n → Bool
some-in ns t q = choose (unasked ns t q) false (choose (is-zero (known ns t q)) false true)

-- Of the last members of a group, those with this property
those : (A → Bool) → (A → B) → Groups 1 A → List B
those p f []             = []
those p f ((a , _) ∷ gs) = choose (p a) (f a ∷ those p f gs) (those p f gs)

module _ (ns : Family Nat n) (t : Ledger n) where

  -- The three triples of these four that have this first member
  with-first : (k j i m : Var n) → Bool
  with-first k j i m = choose (some-in ns t (triple m j i)) (choose (some-in ns t (triple m k i)) (some-in ns t (triple m k j)) false) false

  -- Four neighbours of which each three share something, by the ledger. If three share nothing, or if that isn't known yet, there
  -- is no need to look at a fourth one.
  uncovered-in : Groups 4 (Var n) → List (Four n)
  uncovered-in = below λ i → below λ j → below λ k ms → choose (some-in ns t (triple k j i)) (those (with-first k j i) (λ m → four m k j i) ms) []

verdict : Family Nat n → Ledger n → Verdict n
verdict ns t = from (all-groups t)
  where
  from : Groups 4 (Var _) → Verdict _
  from g = decided (all-singles ns) (uncovered-in ns t g) (read ns t (pairs-in g)) (read ns t (triples-in g))
